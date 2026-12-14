import Mathlib

/-
SPDX-License-Identifier: MIT
MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/density_hypothesis/DensityFromRH.lean
-/

open Complex Filter Topology Metric Set

noncomputable section



 

namespace Complex



 
noncomputable def zeroCountOn (f : ℂ → ℂ) (S : Set ℂ) : ℕ :=
  ∑ᶠ s ∈ S, analyticOrderNatAt f s

theorem analyticOrderNatAt_eq_zero_of_ne_zero {f : ℂ → ℂ} {s : ℂ} (h : f s ≠ 0) :
    analyticOrderNatAt f s = 0 := by
  simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr h)]

theorem zeroCountOn_eq_zero_of_forall_ne_zero {f : ℂ → ℂ} {S : Set ℂ}
    (h : ∀ s ∈ S, f s ≠ 0) : zeroCountOn f S = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun _ hs =>
    analyticOrderNatAt_eq_zero_of_ne_zero (h _ hs)

theorem zeroCountOn_sep_eq_zero (f : ℂ → ℂ) (S : Set ℂ) :
    zeroCountOn f {s ∈ S | f s = 0} = zeroCountOn f S := by
  refine finsum_mem_inter_support_eq' _ _ _ fun s hs => ⟨And.left, fun hsS => ⟨hsS, ?_⟩⟩
  by_contra hnz
  exact Function.mem_support.mp hs (analyticOrderNatAt_eq_zero_of_ne_zero hnz)

end Complex

namespace DensityHypothesis



 
noncomputable abbrev zetaZeroCount (σ T : ℝ) : ℕ :=
  Complex.zeroCountOn riemannZeta
    {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}

end DensityHypothesis

namespace DensityFromRH

 
def etaTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s)

 
def eta (s : ℂ) : ℂ := ∑' k : ℕ, etaTerm k s

lemma etaTerm_norm_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖etaTerm k s‖ ≤ ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  set a : ℝ := ((2 * k + 1 : ℕ) : ℝ) with ha
  have ha1 : (1 : ℝ) ≤ a := by rw [ha]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have ha0 : 0 < a := by linarith
  have hs0 : -s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  
  have hderiv : ∀ x ∈ Icc a (a + 1),
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s)) (-s * (x : ℂ) ^ (-s - 1)) (Icc a (a + 1)) x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (by linarith [hx.1]) hs0).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico a (a + 1), ‖-s * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hx0]
    gcongr
    have : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos ha0 hx.1 (by linarith)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (a + 1) ⟨by linarith, le_rfl⟩
  have e1 : ((2 * k + 2 : ℕ) : ℂ) = ((a + 1 : ℝ) : ℂ) := by rw [ha]; push_cast; ring
  have e2 : ((2 * k + 1 : ℕ) : ℂ) = ((a : ℝ) : ℂ) := by rw [ha]; push_cast; ring
  unfold etaTerm
  rw [e1, e2, norm_sub_rev]
  simpa using this


lemma summable_odd_rpow {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + δ))) := by
  have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h1
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  exact_mod_cast (by omega : k + 1 ≤ 2 * k + 1)

lemma etaTerm_differentiable (k : ℕ) : Differentiable ℂ (etaTerm k) := by
  intro s
  unfold etaTerm
  apply DifferentiableAt.sub
  · exact (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  · exact (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega)))

lemma etaTerm_norm_le' (k : ℕ) {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ s.re) :
    ‖etaTerm k s‖ ≤ ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
  refine (etaTerm_norm_le k (by linarith)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  · linarith

lemma eta_differentiableAt {s₀ : ℂ} (hs₀ : 0 < s₀.re) : DifferentiableAt ℂ eta s₀ := by
  set δ := s₀.re / 2 with hδ
  set B := ‖s₀‖ + 1 with hB
  let V : Set ℂ := {s | δ < s.re ∧ ‖s‖ < B}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hs₀V : s₀ ∈ V := ⟨by simp only [hδ]; linarith, by simp only [hB]; linarith⟩
  have hdiff : DifferentiableOn ℂ eta V := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ => B * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + δ)))
      ((summable_odd_rpow (by positivity)).mul_left B)
      (fun k => (etaTerm_differentiable k).differentiableOn) hV (fun k w hw => ?_)
    refine (etaTerm_norm_le' k (by positivity) hw.1.le).trans ?_
    gcongr
    exact hw.2.le
  exact hdiff.differentiableAt (hV.mem_nhds hs₀V)

lemma eta_analyticOnNhd : AnalyticOnNhd ℂ eta {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ eta {s : ℂ | 0 < s.re} :=
    fun s hs => (eta_differentiableAt hs).differentiableWithinAt
  exact hd.analyticOnNhd hU

 
def Kc : ℝ := ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + (1 / 10 : ℝ)))

lemma one_le_Kc : 1 ≤ Kc := by
  have h := (summable_odd_rpow (δ := 1 / 10) (by norm_num)).le_tsum 0 (fun j _ => by positivity)
  simpa [Kc] using h

lemma eta_norm_le {s : ℂ} (hs : 1 / 10 ≤ s.re) : ‖eta s‖ ≤ ‖s‖ * Kc := by
  have hsum := (summable_odd_rpow (δ := 1 / 10) (by norm_num)).mul_left ‖s‖
  have hterm : ∀ k, ‖etaTerm k s‖ ≤ ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + (1 / 10 : ℝ))) :=
    fun k => etaTerm_norm_le' k (by norm_num) hs
  have hn : Summable (fun k => ‖etaTerm k s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  calc ‖eta s‖ ≤ ∑' k, ‖etaTerm k s‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k, ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + (1 / 10 : ℝ))) := hn.tsum_le_tsum hterm hsum
    _ = ‖s‖ * Kc := by rw [tsum_mul_left]; rfl


 
lemma eta_eq_mul_zeta_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    eta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  set a : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ (-s) with ha
  have hsa : Summable a := by
    apply Summable.of_norm
    have hn : (fun n => ‖a n‖) = fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
      funext n
      simp only [ha]
      rw [norm_natCast_cpow_of_pos (by omega)]
      simp
    rw [hn]
    exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  have hz : riemannZeta s = ∑' n, a n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    congr 1
    funext n
    simp only [ha]
    rw [Complex.cpow_neg, one_div]
    push_cast
    ring_nf
  have he : Summable (fun k => a (2 * k)) :=
    hsa.comp_injective (i := fun k : ℕ => 2 * k) (fun x y h => by simpa using h)
  have ho : Summable (fun k => a (2 * k + 1)) :=
    hsa.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun x y h => by simpa using h)
  have hsplit : ∑' k, a (2 * k) + ∑' k, a (2 * k + 1) = ∑' k, a k := tsum_even_add_odd he ho
  have hO : ∑' k, a (2 * k + 1) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [hz, ← tsum_mul_left]
    congr 1
    funext k
    simp only [ha]
    rw [show ((2 * k + 1 + 1 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      natCast_mul_natCast_cpow]
    norm_num
  have heta : eta s = ∑' k, a (2 * k) - ∑' k, a (2 * k + 1) := by
    rw [← he.tsum_sub ho]
    unfold eta etaTerm
    rfl
  have h2 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [heta, h2]
  linear_combination hsplit - hz - 2 * hO

 
def Q : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im}

lemma isOpen_Q : IsOpen Q :=
  (isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (0 : ℝ)))
    Complex.continuous_re).inter
    (isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (0 : ℝ))) Complex.continuous_im)

lemma factor_differentiable : Differentiable ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) := by
  intro z
  exact (differentiableAt_const _).sub
    ((differentiableAt_const _).sub differentiableAt_id |>.const_cpow (Or.inl (by norm_num)))

lemma zeta_analyticAt {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
  exact differentiableAt_riemannZeta hz

 
lemma eta_eq_on_Q : EqOn eta (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) Q := by
  have hQc : IsPreconnected Q :=
    ((convex_halfSpace_re_gt (r := 0)).inter (convex_halfSpace_im_gt (r := 0))).isPreconnected
  have hf : AnalyticOnNhd ℂ eta Q := eta_analyticOnNhd.mono (fun z hz => hz.1)
  have hg : AnalyticOnNhd ℂ (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) Q := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h; have := hz.2; rw [h] at this; simp at this
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_compl_singleton.mem_nhds hz1] with w hw
    exact (factor_differentiable w).mul (differentiableAt_riemannZeta hw)
  have hz0 : (2 + Complex.I : ℂ) ∈ Q := ⟨by simp, by simp⟩
  have hev : eta =ᶠ[𝓝 (2 + Complex.I)] (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) := by
    have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 + Complex.I : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by norm_num
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact eta_eq_mul_zeta_of_one_lt hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hQc hz0 hev

lemma natOrder_zeta_le_eta {s : ℂ} (hre : 0 < s.re) (hre1 : s.re ≤ 1) (him : 0 < s.im) :
    analyticOrderNatAt riemannZeta s ≤ analyticOrderNatAt eta s := by
  rcases eq_or_lt_of_le hre1 with h1 | h1
  · have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [h1])
    have : analyticOrderNatAt riemannZeta s = 0 := by
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr hne)]
    rw [this]; exact Nat.zero_le _
  · have hs1 : s ≠ 1 := by intro h; rw [h] at h1; simp at h1
    have hev : eta =ᶠ[𝓝 s] (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) * riemannZeta := by
      filter_upwards [isOpen_Q.mem_nhds ⟨hre, him⟩] with z hz
      exact eta_eq_on_Q hz
    have hg : AnalyticAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) s := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      exact Filter.Eventually.of_forall fun z => factor_differentiable z
    have hgs : (1 - (2 : ℂ) ^ (1 - s)) ≠ 0 := by
      intro h
      have h' : (2 : ℂ) ^ (1 - s) = 1 := by linear_combination -h
      have hn : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num)]
        simp
      have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 - s.re) := Real.one_lt_rpow (by norm_num) (by linarith)
      rw [h', norm_one] at hn
      linarith
    have heq : analyticOrderAt eta s = analyticOrderAt riemannZeta s := by
      rw [analyticOrderAt_congr hev, analyticOrderAt_mul hg (zeta_analyticAt hs1),
        hg.analyticOrderAt_eq_zero.mpr hgs, zero_add]
    simp [analyticOrderNatAt, heq]


 

 
def ctr (j : ℕ) : ℂ := 2 + (j : ℂ) * Complex.I

lemma ctr_re (j : ℕ) : (ctr j).re = 2 := by simp [ctr]

lemma ctr_im (j : ℕ) : (ctr j).im = j := by simp [ctr]

lemma norm_ctr_le (j : ℕ) : ‖ctr j‖ ≤ 2 + j := by
  unfold ctr
  calc ‖(2 : ℂ) + (j : ℂ) * Complex.I‖ ≤ ‖(2 : ℂ)‖ + ‖(j : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = 2 + j := by simp

 
def m0 : ℝ := (2 - Real.pi ^ 2 / 6) / 2

lemma m0_pos : 0 < m0 := by
  have h1 := Real.pi_lt_d2
  have h2 := Real.pi_pos
  unfold m0
  nlinarith

lemma m0_le_one : m0 ≤ 1 := by
  have h2 := Real.pi_pos
  unfold m0
  nlinarith

lemma norm_zeta_ge {c : ℂ} (hc : c.re = 2) : 2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta c‖ := by
  have hs : 1 < c.re := by rw [hc]; norm_num
  
  have htail : HasSum (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    simpa [Finset.sum_range_succ] using this
  have hterm : ∀ n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c‖ = 1 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    intro n
    rw [show (((n + 1 : ℕ) : ℂ) + 1) = ((n + 2 : ℕ) : ℂ) by push_cast; ring, norm_div, norm_one,
      norm_natCast_cpow_of_pos (by omega), hc]
    norm_cast
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ c) := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hs)
    exact (summable_nat_add_iff 1).mpr h |>.congr (fun n => by push_cast; ring_nf)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum.tsum_eq_zero_add]
  set X := ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c with hX
  have hXle : ‖X‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    have hn : Summable (fun n : ℕ => ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c‖) := by
      simp_rw [hterm]; exact htail.summable
    calc ‖X‖ ≤ ∑' n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c‖ := norm_tsum_le_tsum_norm hn
      _ = Real.pi ^ 2 / 6 - 1 := by simp_rw [hterm]; exact htail.tsum_eq
  have h0 : (1 : ℂ) / ((0 : ℕ) + 1 : ℂ) ^ c = 1 := by simp
  have key := norm_add_le ((1 : ℂ) / ((0 : ℕ) + 1 : ℂ) ^ c + X) (-X)
  rw [add_neg_cancel_right, h0, norm_one, norm_neg] at key
  push_cast at h0 ⊢
  simp only [h0] at *
  linarith

lemma norm_eta_ctr_ge (j : ℕ) : m0 ≤ ‖eta (ctr j)‖ := by
  have hre : (ctr j).re = 2 := ctr_re j
  rw [eta_eq_mul_zeta_of_one_lt (by rw [hre]; norm_num), norm_mul]
  have h1 : (1 : ℝ) / 2 ≤ ‖1 - (2 : ℂ) ^ (1 - ctr j)‖ := by
    have hn : ‖(2 : ℂ) ^ (1 - ctr j)‖ = 1 / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      simp [hre]
      norm_num
    have := norm_sub_norm_le (1 : ℂ) ((2 : ℂ) ^ (1 - ctr j))
    rw [norm_one, hn] at this
    linarith
  have h2 := norm_zeta_ge hre
  have hm : 0 ≤ 2 - Real.pi ^ 2 / 6 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  unfold m0
  calc (2 - Real.pi ^ 2 / 6) / 2 = (1 / 2) * (2 - Real.pi ^ 2 / 6) := by ring
    _ ≤ ‖1 - (2 : ℂ) ^ (1 - ctr j)‖ * ‖riemannZeta (ctr j)‖ := mul_le_mul h1 h2 hm (norm_nonneg _)

lemma closedBall_ctr_subset (j : ℕ) : closedBall (ctr j) (19 / 10) ⊆ {s : ℂ | 1 / 10 ≤ s.re} := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 := Complex.abs_re_le_norm (z - ctr j)
  simp only [sub_re, ctr_re] at h1
  have := (abs_le.mp (h1.trans hz)).1
  show 1 / 10 ≤ z.re
  linarith

lemma eta_analyticOn_ball (j : ℕ) {ρ : ℝ} (hρ : ρ ≤ 19 / 10) : AnalyticOnNhd ℂ eta (closedBall (ctr j) ρ) :=
  eta_analyticOnNhd.mono fun z hz => by
    have := closedBall_ctr_subset j (closedBall_subset_closedBall hρ hz)
    show 0 < z.re
    have : 1 / 10 ≤ z.re := this
    linarith

lemma jensen_ctr (j : ℕ) :
    ((∑ᶠ u, MeromorphicOn.divisor eta (closedBall (ctr j) (8 / 5)) u : ℤ) : ℝ) ≤
      Real.log ((j + 4) * Kc / m0) / Real.log ((19 / 10) / (8 / 5)) := by
  have hR : |(19 / 10 : ℝ)| = 19 / 10 := abs_of_pos (by norm_num)
  have hr : |(8 / 5 : ℝ)| = 8 / 5 := abs_of_pos (by norm_num)
  have hKc := one_le_Kc
  have hM : (1 : ℝ) ≤ (j + 4) * Kc := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hbound : ∀ z ∈ sphere (ctr j) |(19 / 10 : ℝ)|, ‖eta z‖ ≤ (j + 4) * Kc := by
    intro z hz
    rw [hR] at hz
    have hre : 1 / 10 ≤ z.re := closedBall_ctr_subset j (sphere_subset_closedBall hz)
    rw [mem_sphere, dist_eq_norm] at hz
    have hz' : ‖z‖ ≤ j + 4 := by
      have := norm_sub_norm_le z (ctr j)
      have := norm_ctr_le j
      linarith
    calc ‖eta z‖ ≤ ‖z‖ * Kc := eta_norm_le hre
      _ ≤ (j + 4) * Kc := by gcongr
  have hne : eta (ctr j) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le m0_pos (norm_eta_ctr_ge j))
  have h := AnalyticOnNhd.sum_divisor_le (c := ctr j) (r := 8 / 5) (R := 19 / 10)
    (M := (j + 4) * Kc) (f := eta) (by rw [hr]; norm_num) (by rw [hr, hR]; norm_num) hM
    (by rw [hR]; exact eta_analyticOn_ball j le_rfl) hne hbound
  rw [hr] at h
  refine h.trans ?_
  have hpos : 0 < Real.log ((19 / 10) / (8 / 5) : ℝ) := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ hpos.le
  apply Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hne))
  exact div_le_div_of_nonneg_left (by linarith) m0_pos (norm_eta_ctr_ge j)


 

lemma divisor_eq_natOrder {U : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) {u : ℂ} (hu : u ∈ U) :
    MeromorphicOn.divisor f U u = (analyticOrderNatAt f u : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu, analyticOrderNatAt]
  generalize analyticOrderAt f u = o
  induction o using ENat.recTopCoe <;> simp

lemma sum_natOrder_le_divisor (j : ℕ) (F : Finset ℂ) (hF : ∀ s ∈ F, s ∈ closedBall (ctr j) (8 / 5)) :
    ((∑ s ∈ F, analyticOrderNatAt eta s : ℕ) : ℤ) ≤
      ∑ᶠ u, MeromorphicOn.divisor eta (closedBall (ctr j) (8 / 5)) u := by
  have hA : AnalyticOnNhd ℂ eta (closedBall (ctr j) (8 / 5)) := eta_analyticOn_ball j (by norm_num)
  set D := MeromorphicOn.divisor eta (closedBall (ctr j) (8 / 5)) with hD
  have hD0 : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA u
  push_cast
  calc ∑ s ∈ F, (analyticOrderNatAt eta s : ℤ) = ∑ s ∈ F, D s :=
        Finset.sum_congr rfl fun s hs => (divisor_eq_natOrder hA (hF s hs)).symm
    _ = ∑ᶠ u ∈ (F : Set ℂ), D u := (finsum_mem_coe_finset (fun u => D u) F).symm
    _ = ∑ᶠ u, (F : Set ℂ).indicator (fun u => D u) u := finsum_mem_def _ _
    _ ≤ ∑ᶠ u, D u :=
        finsum_le_finsum' (F.finite_toSet.subset Set.support_indicator_subset)
          (D.finiteSupport (isCompact_closedBall _ _))
          (Set.indicator_le_self' fun x _ => hD0 x)

lemma mem_ball_of_floor {s : ℂ} (hre : 1 / 2 ≤ s.re) (hre1 : s.re ≤ 1) (him : 0 < s.im) :
    s ∈ closedBall (ctr ⌊s.im + 1 / 2⌋₊) (8 / 5) := by
  set j := ⌊s.im + 1 / 2⌋₊
  have hj1 : (j : ℝ) ≤ s.im + 1 / 2 := Nat.floor_le (by linarith)
  have hj2 : s.im + 1 / 2 < j + 1 := Nat.lt_floor_add_one _
  rw [mem_closedBall, dist_eq_norm]
  set w := s - ctr j with hw
  have hwre : w.re = s.re - 2 := by simp [hw, ctr_re]
  have hwim : w.im = s.im - j := by simp [hw, ctr_im]
  have hsq : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hwre, hwim] at hsq
  by_contra h
  push Not at h
  have hn := norm_nonneg w
  nlinarith

 
lemma zeroCount_le (T : ℝ) (hT : 0 ≤ T) :
    (Complex.zeroCountOn riemannZeta {s : ℂ | 1 / 2 ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T} : ℝ) ≤
      ((⌊T + 1 / 2⌋₊ + 1 : ℕ) : ℝ) *
        (Real.log ((T + 5) * Kc / m0) / Real.log ((19 / 10) / (8 / 5))) := by
  set S := {s : ℂ | 1 / 2 ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T} with hS
  set Z := {s ∈ S | riemannZeta s = 0} with hZ
  have hZfin : Z.Finite := by
    apply ((isCompact_closedBall (0 : ℂ) (T + 1)).inter_riemannZetaZeros_finite).subset
    intro s hs
    refine ⟨?_, hs.2⟩
    rw [mem_closedBall, dist_zero_right]
    have := Complex.norm_le_abs_re_add_abs_im s
    have h1 : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1.1], hs.1.2.1⟩
    have h2 : |s.im| ≤ T := abs_le.mpr ⟨by linarith [hs.1.2.2.1], hs.1.2.2.2⟩
    linarith
  set F := hZfin.toFinset with hFdef
  have hFmem : ∀ s ∈ F, 1 / 2 ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T := by
    intro s hs
    rw [hFdef, Set.Finite.mem_toFinset] at hs
    exact hs.1
  rw [← Complex.zeroCountOn_sep_eq_zero, Complex.zeroCountOn, finsum_mem_eq_finite_toFinset_sum _ hZfin]
  set J := ⌊T + 1 / 2⌋₊ + 1 with hJ
  set B := Real.log ((T + 5) * Kc / m0) / Real.log ((19 / 10) / (8 / 5)) with hB
  
  have h1 : (∑ s ∈ F, analyticOrderNatAt riemannZeta s) ≤ ∑ s ∈ F, analyticOrderNatAt eta s :=
    Finset.sum_le_sum fun s hs => by
      obtain ⟨a, b, c, _⟩ := hFmem s hs
      exact natOrder_zeta_le_eta (by linarith) b c
  
  have hmaps : ∀ s ∈ F, ⌊s.im + 1 / 2⌋₊ ∈ Finset.range J := by
    intro s hs
    obtain ⟨_, _, _, d⟩ := hFmem s hs
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith)))
  have h2 := Finset.sum_fiberwise_of_maps_to hmaps (fun s => analyticOrderNatAt eta s)
  
  have h3 : ∀ j ∈ Finset.range J,
      ((∑ s ∈ F with ⌊s.im + 1 / 2⌋₊ = j, analyticOrderNatAt eta s : ℕ) : ℝ) ≤ B := by
    intro j hj
    have hball : ∀ s ∈ F.filter (fun s => ⌊s.im + 1 / 2⌋₊ = j), s ∈ closedBall (ctr j) (8 / 5) := by
      intro s hs
      rw [Finset.mem_filter] at hs
      obtain ⟨a, b, c, _⟩ := hFmem s hs.1
      rw [← hs.2]
      exact mem_ball_of_floor a b c
    have hz := sum_natOrder_le_divisor j _ hball
    have hjT : (j : ℝ) ≤ T + 1 / 2 := by
      have := Finset.mem_range.mp hj
      have h' : j ≤ ⌊T + 1 / 2⌋₊ := Nat.lt_succ_iff.mp this
      exact (Nat.cast_le.mpr h').trans (Nat.floor_le (by linarith))
    have hjen := jensen_ctr j
    have hmono : Real.log ((j + 4) * Kc / m0) / Real.log ((19 / 10) / (8 / 5)) ≤ B := by
      have hpos : 0 < Real.log ((19 / 10) / (8 / 5) : ℝ) := Real.log_pos (by norm_num)
      apply div_le_div_of_nonneg_right _ hpos.le
      have hK := one_le_Kc
      have hm := m0_pos
      apply Real.log_le_log (div_pos (by positivity) hm)
      apply div_le_div_of_nonneg_right _ hm.le
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    calc ((∑ s ∈ F with ⌊s.im + 1 / 2⌋₊ = j, analyticOrderNatAt eta s : ℕ) : ℝ)
        = (((∑ s ∈ F with ⌊s.im + 1 / 2⌋₊ = j, analyticOrderNatAt eta s : ℕ) : ℤ) : ℝ) := by
          push_cast; rfl
      _ ≤ ((∑ᶠ u, MeromorphicOn.divisor eta (closedBall (ctr j) (8 / 5)) u : ℤ) : ℝ) := by
          exact_mod_cast hz
      _ ≤ _ := hjen
      _ ≤ B := hmono
  calc ((∑ s ∈ F, analyticOrderNatAt riemannZeta s : ℕ) : ℝ)
      ≤ ((∑ s ∈ F, analyticOrderNatAt eta s : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∑ j ∈ Finset.range J, ((∑ s ∈ F with ⌊s.im + 1 / 2⌋₊ = j, analyticOrderNatAt eta s : ℕ) : ℝ) := by
        rw [← h2]; push_cast; rfl
    _ ≤ ∑ j ∈ Finset.range J, B := Finset.sum_le_sum h3
    _ = (J : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]


 
theorem zeroCount_half_le (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    (Complex.zeroCountOn riemannZeta {s : ℂ | 1 / 2 ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T} : ℝ) ≤
      C * T ^ (1 + ε) := by
  set L0 := Real.log ((19 / 10) / (8 / 5) : ℝ) with hL0
  have hL0pos : 0 < L0 := Real.log_pos (by norm_num)
  have hK := one_le_Kc
  have hm := m0_pos
  have hm1 := m0_le_one
  set A := Real.log (4 * Kc / m0) with hA
  have hA0 : 0 ≤ A := Real.log_nonneg ((one_le_div hm).mpr (by linarith))
  refine ⟨2 * (1 / ε + A) / L0, by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  refine (zeroCount_le T hT0.le).trans ?_
  have hJ : ((⌊T + 1 / 2⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * T := by
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ T + 1 / 2 by linarith)
    linarith
  have hTe : 1 ≤ T ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hlog : Real.log ((T + 5) * Kc / m0) ≤ T ^ ε * (1 / ε + A) := by
    have h1 : Real.log ((T + 5) * Kc / m0) ≤ Real.log (T * (4 * Kc / m0)) := by
      apply Real.log_le_log (by positivity)
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hm]
      nlinarith
    have h2 : Real.log (T * (4 * Kc / m0)) = Real.log T + A :=
      Real.log_mul (by positivity) (by positivity)
    have h3 : Real.log T ≤ T ^ ε / ε := Real.log_le_rpow_div hT0.le hε
    have h4 : A ≤ T ^ ε * A := by nlinarith
    calc Real.log ((T + 5) * Kc / m0) ≤ T ^ ε / ε + T ^ ε * A := by linarith
      _ = T ^ ε * (1 / ε + A) := by ring
  have hB0 : 0 ≤ Real.log ((T + 5) * Kc / m0) / L0 :=
    div_nonneg (Real.log_nonneg ((one_le_div hm).mpr (by nlinarith))) hL0pos.le
  calc ((⌊T + 1 / 2⌋₊ + 1 : ℕ) : ℝ) * (Real.log ((T + 5) * Kc / m0) / L0)
      ≤ (2 * T) * (T ^ ε * (1 / ε + A) / L0) :=
        mul_le_mul hJ (div_le_div_of_nonneg_right hlog hL0pos.le) hB0 (by positivity)
    _ = 2 * (1 / ε + A) / L0 * (T * T ^ ε) := by ring
    _ = 2 * (1 / ε + A) / L0 * T ^ (1 + ε) := by rw [Real.rpow_add hT0, Real.rpow_one]

 


 
theorem density_hypothesis_of_RH (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (DensityHypothesis.zetaZeroCount σ T : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε) := by
  obtain ⟨C, hC, hbound⟩ := zeroCount_half_le ε hε
  refine ⟨C, hC, fun σ T hσ hσ1 hT => ?_⟩
  rcases eq_or_lt_of_le hσ with h | h
  · subst h
    have he : 2 * (1 - 1 / 2 : ℝ) + ε = 1 + ε := by ring
    rw [he]
    exact hbound T hT
  · have h0 : DensityHypothesis.zetaZeroCount σ T = 0 := by
      apply Complex.zeroCountOn_eq_zero_of_forall_ne_zero
      intro s hs hz
      have him : 0 < s.im := hs.2.2.1
      have hnt : ¬∃ n : ℕ, s = -2 * (n + 1) := by
        rintro ⟨n, rfl⟩
        simp at him
      have hs1 : s ≠ 1 := by
        rintro rfl
        simp at him
      have := hRH s hz hnt hs1
      linarith [hs.1]
    rw [h0, Nat.cast_zero]
    positivity

end DensityFromRH
