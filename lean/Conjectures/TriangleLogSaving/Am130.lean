import Mathlib
open Filter Set
open scoped Topology Real
noncomputable section
private def ff (s : ℂ) (n : ℕ) : ℂ := (n:ℂ)^(-s)
private def dd (s : ℂ) (n : ℕ) : ℂ :=
  (s-1)*(∑ k ∈ Finset.Icc 1 n, ff s k) + (n:ℂ)*ff s n
private def inc (s : ℂ) (n : ℕ) : ℂ :=
  s * ff s (n+1) + (n:ℂ)*(ff s (n+1) - ff s n)
private def ell (n : ℕ) : ℝ := Real.log (((n:ℝ)+1)/n)
private def reg (δ : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ 2*π/(1+δ)}
private def kk (z : ℂ) : ℂ :=
  dslope (dslope Complex.exp 0) 0 z / dslope Complex.exp 0 z


private lemma d_step (s : ℂ) (n : ℕ) (_hn : 1 ≤ n) : dd s (n+1) - dd s n = inc s n := by
  unfold dd inc
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), Nat.cast_succ]
  ring

private lemma ell_bd (n : ℕ) (hn : 1 ≤ n) :
    0 < ell n ∧ ell n ≤ 1/(n:ℝ) ∧ 1/(n:ℝ) - ell n ≤ 1/(n:ℝ)^2 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold ell
  refine ⟨Real.log_pos (by rw [lt_div_iff₀ h]; linarith),
    (Real.log_le_sub_one_of_pos (by positivity)).trans ?_, ?_⟩
  · field_simp
    linarith
  · refine (sub_le_sub_left (Real.one_sub_inv_le_log_of_pos (by positivity)) _).trans ?_
    rw [inv_div]
    field_simp
    nlinarith

private lemma expo (s : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ff s n = Complex.exp (s * (ell n : ℂ)) * ff s (n+1) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc' : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
  unfold ff ell
  rw [Complex.cpow_def_of_ne_zero hc, Complex.cpow_def_of_ne_zero hc', ← Complex.exp_add,
    Real.log_div (by positivity) h.ne', Complex.ofReal_sub, Complex.ofReal_log (by positivity),
    Complex.ofReal_log h.le]
  push_cast
  congr 1
  ring

private lemma d_right (s : ℂ) (hs : 1 < s.re) :
    Tendsto (dd s) atTop (𝓝 (riemannZeta₁ s)) := by
  have hz : s ≠ 1 := fun e => by rw [e, Complex.one_re] at hs; exact lt_irrefl _ hs
  have ht : Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, ff s j) atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hu : Summable (fun n : ℕ => 1 / ((n:ℂ)+1)^s) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    refine hu.hasSum.tendsto_sum_nat.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), ih]
      simp [ff, Complex.cpow_neg]
  have hv : Tendsto (fun n : ℕ => (n:ℂ)*ff s n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((tendsto_rpow_neg_atTop (show 0 < s.re-1 by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    simp only [Function.comp_apply, ff, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < n), Complex.neg_re]
    rw [show -(s.re-1) = 1 + -s.re by ring, Real.rpow_add hn', Real.rpow_one]
  have hm : (s-1)*riemannZeta s + 0 = riemannZeta₁ s := by
    rw [riemannZeta_eq_inv_sub_mul hz, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz), add_zero]
  rw [← hm]
  exact (ht.const_mul (s-1)).add hv

private lemma incRemBound (B : ℝ) (hB : 0 < B) (s : ℂ) (hs : ‖s‖ < B)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖Complex.exp (s * (ell n : ℂ)) - (1 + s * (ell n : ℂ))‖ ≤
      (B / (n : ℝ))^2 * Real.exp B := by
  let z := s * (ell n : ℂ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hl,hu,_⟩ := ell_bd n hn
  have hz : ‖z‖ ≤ B / (n : ℝ) := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_of_nonneg hl.le]
    exact (mul_le_mul hs.le hu hl.le hB.le).trans_eq (by ring)
  have he := Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
  have ht : (∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ)) = 1 + z := by
    simp [Finset.sum_range_succ]
  rw [ht] at he
  exact he.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz 2)
    (Real.exp_le_exp.mpr (hz.trans (div_le_self hB.le hn1)))
    (Real.exp_pos _).le (sq_nonneg _))

private lemma incLinBound (B : ℝ) (hB : 0 < B) (s : ℂ) (hs : ‖s‖ < B)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖s - (n : ℂ) * (Complex.exp (s * (ell n : ℂ)) - 1)‖ ≤
      (B + B^2 * Real.exp B) / (n : ℝ) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let z := s * (ell n : ℂ)
  let t : ℝ := 1/(n : ℝ) - ell n
  have ht : ‖s * (t : ℂ)‖ ≤ B * (1/(n : ℝ)^2) := by
    obtain ⟨_,hu,he⟩ := ell_bd n hn
    have ht0 : 0 ≤ t := sub_nonneg.mpr hu
    rw [norm_mul, Complex.norm_of_nonneg ht0]
    exact mul_le_mul hs.le he ht0 hB.le
  have heq : s - (n : ℂ) * (Complex.exp z - 1) =
      (n : ℂ) * (s * (t : ℂ) - (Complex.exp z - (1 + z))) := by
    dsimp only [t, z]
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    field_simp
    ring
  change ‖s - (n : ℂ) * (Complex.exp z - 1)‖ ≤ _
  rw [heq, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (n : ℝ) * (B * (1/(n : ℝ)^2) + (B / (n : ℝ))^2 * Real.exp B) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add ht (incRemBound B hB s hs n hn))) hn0.le
    _ = _ := by field_simp

private lemma incBound (B : ℝ) (hb : 2 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ), 1/4 < s.re → ‖s‖ < B → ∀ (n : ℕ), 1 ≤ n →
      ‖inc s n‖ ≤ C * (1 / (n : ℝ)^(5/4 : ℝ)) := by
  have hB : 0 < B := by linarith
  refine ⟨B + B^2 * Real.exp B, by positivity, ?_⟩
  intro s hsr hs n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hff : ‖ff s (n+1)‖ ≤ (n : ℝ)^(-(1/4 : ℝ)) := by
    unfold ff
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.neg_re, Nat.cast_succ]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n : ℝ) + 1)
      (neg_le_neg hsr.le)).trans (Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by norm_num))
  have hinc : inc s n =
      (s - (n : ℂ) * (Complex.exp (s * (ell n : ℂ)) - 1)) * ff s (n+1) := by
    unfold inc
    rw [expo s n hn]
    ring
  rw [hinc, norm_mul]
  refine (mul_le_mul (incLinBound B hB s hs n hn) hff (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.rpow_neg hn0.le, show (5/4 : ℝ) = 1/4 + 1 by norm_num,
      Real.rpow_add_one hn0.ne']
  simp only [div_eq_mul_inv, mul_inv]
  ring



private lemma incDiffAC (n : ℕ) : Differentiable ℂ (fun z : ℂ => inc z (n+1)) := by
  have hff (j : ℕ) (hj : 1 ≤ j) : Differentiable ℂ (fun z : ℂ => ff z j) := by
    have hn : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact Differentiable.const_cpow (f := fun z : ℂ => -z) (c := (j:ℂ))
      (by fun_prop) (Or.inl hn)
  have h1 := hff (n+1) (by omega)
  have h2 := hff (n+1+1) (by omega)
  have hid : Differentiable ℂ (fun z : ℂ => z) := differentiable_id
  have hc : Differentiable ℂ (fun _ : ℂ => ((n+1:ℕ):ℂ)) := differentiable_const _
  exact (hid.mul h2).add (hc.mul (h2.sub h1))

private lemma d_telescopeAC (z : ℂ) (n : ℕ) :
    z + (∑ i ∈ Finset.range n, inc z (i+1)) = dd z (n+1) := by
  induction n with
  | zero => simp [dd, ff]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, ← d_step z (n+1) (by omega)]
    abel

private lemma d_lim (s : ℂ) (hs : 1/4 < s.re) :
    Tendsto (dd s) atTop (𝓝 (riemannZeta₁ s)) := by
  let B := ‖s‖ + 3
  have hB : 2 < B := by unfold B; linarith [norm_nonneg s]
  let U := {z : ℂ | 1/4 < z.re} ∩ Metric.ball (0 : ℂ) B
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hconn : IsPreconnected U :=
    ((convex_halfSpace_re_gt (1/4)).inter (convex_ball (0:ℂ) B)).isPreconnected
  have hsU : s ∈ U := by
    refine ⟨hs, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    unfold B
    linarith
  have htwo : (2:ℂ) ∈ U := by
    refine ⟨show (1:ℝ)/4 < (2:ℂ).re by norm_num, ?_⟩
    rwa [Metric.mem_ball, dist_zero_right, Complex.norm_two]
  obtain ⟨C, _, hC⟩ := incBound B hB
  let u : ℕ → ℝ := fun n => C * (1 / (((n+1:ℕ):ℝ)^(5/4:ℝ)))
  have hu : Summable u := by
    have hp := (Real.summable_one_div_nat_rpow (p := (5/4:ℝ))).mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr hp).mul_left C
  let F : ℕ → ℂ → ℂ := fun i z => inc z (i+1)
  have hle (i : ℕ) (z : ℂ) (hz : z ∈ U) : ‖F i z‖ ≤ u i := by
    have hnorm : ‖z‖ < B := by simpa only [Metric.mem_ball, dist_zero_right] using hz.2
    exact hC z hz.1 hnorm (i+1) (by omega)
  let G : ℂ → ℂ := fun z => z + ∑' i : ℕ, F i z
  have hsum : DifferentiableOn ℂ (fun z => ∑' i : ℕ, F i z) U :=
    Complex.differentiableOn_tsum_of_summable_norm (F := F) hu
      (fun i => (incDiffAC i).differentiableOn) hU hle
  have hG : DifferentiableOn ℂ G U := differentiableOn_id.add hsum
  have ht (z : ℂ) (hz : z ∈ U) : Tendsto (dd z) atTop (𝓝 (G z)) := by
    have him : Summable (fun i => F i z) :=
      Summable.of_norm_bounded hu (fun i => hle i z hz)
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact (him.hasSum.tendsto_sum_nat.const_add z).congr
      (fun n => d_telescopeAC z n)
  have hright : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1:ℝ) < (2:ℂ).re by norm_num)
  have hagree : G =ᶠ[𝓝 (2:ℂ)] riemannZeta₁ := by
    filter_upwards [hU.mem_nhds htwo, hright] with z hz hz1
    exact tendsto_nhds_unique (ht z hz) (d_right z hz1)
  have hzeta : AnalyticOnNhd ℂ riemannZeta₁ U :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU
  have heq := (hG.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    hzeta hconn htwo hagree hsU
  rw [← heq]
  exact ht s hsU


private lemma k_first (z : ℂ) :
    z * dslope Complex.exp 0 z = Complex.exp z - 1 := by
  simpa only [sub_zero, smul_eq_mul, Complex.exp_zero] using
    sub_smul_dslope Complex.exp 0 z

private lemma k_nonzero (δ : ℝ) (hδ : 0 < δ) (z : ℂ) (h : z ∈ reg δ) :
    dslope Complex.exp 0 z ≠ 0 := by
  by_cases hz : z = 0
  · rw [hz, dslope_same, Complex.deriv_exp, Complex.exp_zero]
    exact one_ne_zero
  intro he
  have h1 := k_first z
  rw [he, mul_zero] at h1
  obtain ⟨n, hn⟩ := (Complex.exp_eq_one_iff_of_im_nonneg h.2.2.1).mp
    (sub_eq_zero.mp h1.symm)
  have hn0 : n ≠ 0 := by
    intro h0
    apply hz
    simpa [h0] using hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hi : 2 * π ≤ z.im := by
    rw [hn]
    simpa using mul_le_mul_of_nonneg_right hn1 (show 0 ≤ 2 * π by positivity)
  have ht : 2 * π / (1 + δ) < 2 * π := by
    rw [div_lt_iff₀ (by positivity : 0 < 1 + δ)]
    nlinarith [mul_pos Real.pi_pos hδ]
  exact (not_lt_of_ge hi) (lt_of_le_of_lt h.2.2.2 ht)

private lemma k_bounds (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z ∈ reg δ, ∀ w ∈ reg δ, ‖kk z‖ ≤ K ∧
      ‖kk z - kk w‖ ≤ K * ‖z - w‖ ∧
      ‖Complex.exp z - Complex.exp w‖ ≤ K * ‖z - w‖ := by
  have hc : IsClosed (reg δ) := by
    exact (isClosed_le (continuous_const (y := (0 : ℝ))) Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re (continuous_const (y := (1 : ℝ)))).inter
        ((isClosed_le (continuous_const (y := (0 : ℝ))) Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im (continuous_const (y := 2 * π / (1 + δ))))))
  have hcomp : IsCompact (reg δ) := by
    refine (isCompact_closedBall (0 : ℂ) (1 + 2 * π / (1 + δ))).of_isClosed_subset hc ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    rw [abs_of_nonneg hz.1, abs_of_nonneg hz.2.2.1]
    exact add_le_add hz.2.1 hz.2.2.2
  have hconv : Convex ℝ (reg δ) :=
    (convex_halfSpace_re_ge 0).inter ((convex_halfSpace_re_le 1).inter
      ((convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le (2 * π / (1 + δ)))))
  have he : AnalyticOnNhd ℂ Complex.exp (reg δ) := analyticOnNhd_cexp
  have ha : AnalyticOnNhd ℂ kk (reg δ) :=
    ((he.dslope 0).dslope 0).div (he.dslope 0) (k_nonzero δ hδ)
  obtain ⟨A,hA⟩ := hcomp.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuousOn ha.deriv.continuousOn
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn he.deriv.continuousOn
  refine ⟨max (max 1 A) (max B C), (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro z hz w hw
  refine ⟨(hA z hz).trans ((le_max_right _ _).trans (le_max_left _ _)), ?_, ?_⟩
  · apply (hconv.norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (ha x hx).differentiableAt) hB hw hz).trans
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
  · apply (hconv.norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (he x hx).differentiableAt) hC hw hz).trans
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

private lemma k_id (δ : ℝ) (z : ℂ) (h : z ∈ reg δ) (hδ : 0 < δ) (hz : z ≠ 0) :
    (1 - z * kk z) * (Complex.exp z - 1) = z := by
  have hn := k_nonzero δ hδ z h
  have h2 : z * dslope (dslope Complex.exp 0) 0 z = dslope Complex.exp 0 z - 1 := by
    simpa only [sub_zero, smul_eq_mul, dslope_same, Complex.deriv_exp, Complex.exp_zero] using
      sub_smul_dslope (dslope Complex.exp 0) 0 z
  rw [← k_first z, kk, ← mul_div_assoc, h2]
  field_simp
  ring



private def ww (s : ℂ) (n : ℕ) : ℂ := s * ((1/(n:ℝ) : ℝ) : ℂ)
private def rr (s : ℂ) (n : ℕ) := dd s n - s*kk (ww s n)*ff s n
private def fr (n : ℕ) : ℝ := 1/Real.sqrt n

private lemma fsize (s : ℂ) (hs : s.re = 1/2) (n : ℕ) (hn : 1 ≤ n) :
    ‖ff s n‖ = fr n := by
  unfold ff fr
  rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < n), Complex.neg_re, hs,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]

private lemma fr_gap (n : ℕ) (hn : 1 ≤ n) :
    fr (n+1) / n ≤ 4 * (fr n - fr (n+1)) := by
  have hx : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : 0 < (n : ℝ) := by linarith
  let a : ℝ := Real.sqrt n
  let b : ℝ := Real.sqrt ((n:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ha2 : a^2 = n := Real.sq_sqrt hx0.le
  have hb2 : b^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have h : b ≤ 2*a := by nlinarith
  have hs : 1 / a - 1 / b = 1 / (a*b*(a+b)) := by
    field_simp
    nlinarith
  unfold fr
  rw [Nat.cast_add, Nat.cast_one]
  change 1/b/(n:ℝ) ≤ 4*(1/a - 1/b)
  rw [hs]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h ha.le]

private lemma on_ray (δ : ℝ) (hδ : 0 < δ) (s : ℂ) (hs : s.re = 1/2)
    (hi : 2 ≤ s.im) (n : ℕ) (hn : 1 ≤ n) (hy : (1+δ)*s.im ≤ 2*π*n)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/(n:ℝ)) : s * (t:ℂ) ∈ reg δ := by
  have hx : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : 0 < (n : ℝ) := by linarith
  have hi0 : 0 ≤ s.im := by linarith
  have ht1 : t ≤ 1 := ht'.trans (by rw [div_le_iff₀ hx0];linarith)
  simp only [reg, Set.mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add, hs]
  refine ⟨by positivity, by linarith, by positivity, ?_⟩
  refine (mul_le_mul_of_nonneg_left ht' hi0).trans ?_
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 1+δ)]
  field_simp
  nlinarith

private lemma w_gap (s : ℂ) (n : ℕ) (_hn : 1 ≤ n) (t : ℝ)
    (ht : t ≤ 1/(n:ℝ)) (ht' : 1/(n:ℝ)-t ≤ 1/(n:ℝ)^2) :
    ‖ww s n - s*(t:ℂ)‖ ≤ ‖s‖ / (n:ℝ)^2 := by
  unfold ww
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht)]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht' (norm_nonneg s)


private def hasK (δ K : ℝ) : Prop :=
  ∀ z ∈ reg δ, ∀ w ∈ reg δ, ‖kk z‖ ≤ K ∧
    ‖kk z - kk w‖ ≤ K * ‖z - w‖ ∧
    ‖Complex.exp z - Complex.exp w‖ ≤ K * ‖z - w‖

private lemma rr_step (δ : ℝ) (hδ : 0 < δ) (s : ℂ) (hs0 : s ≠ 0) (n : ℕ)
    (hn : 1 ≤ n) (hw : ww s n ∈ reg δ) :
    rr s (n+1) - rr s n =
      (((n:ℂ) - s*kk (ww s n))*(Complex.exp (ww s n) - Complex.exp (s*(ell n:ℂ)))
       + s*(kk (ww s n) - kk (ww s (n+1)))) * ff s (n+1) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc : (n:ℂ) * ww s n = s := by
    unfold ww
    push_cast
    field_simp
  have hw0 : ww s n ≠ 0 := by intro h; rw [h,mul_zero] at hc; exact hs0 hc.symm
  have hi : ((n:ℂ) - s*kk (ww s n))*(Complex.exp (ww s n)-1) = s := by
    rw [show (n:ℂ) - s*kk (ww s n) = (n:ℂ)*(1-ww s n*kk (ww s n)) by
      rw [mul_sub, mul_one, ← mul_assoc, hc], mul_assoc, k_id δ _ hw hδ hw0, hc]
  unfold rr
  rw [show dd s (n+1) = dd s n + inc s n by linear_combination d_step s n hn]
  unfold inc
  rw [expo s n hn]
  linear_combination -ff s (n+1) * hi

private lemma ray_norm (δ : ℝ) (hδ : 0 < δ) (s : ℂ) (hs : s.re = 1/2)
    (hi : 2 ≤ s.im) (n : ℕ) (hn : 1 ≤ n) (hy : (1+δ)*s.im ≤ 2*π*n) :
    ‖s‖ ≤ 9 * (n:ℝ) := by
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi0 : 0 < s.im := by linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hs,abs_of_pos (by norm_num : (0:ℝ) < 1/2), abs_of_pos hi0]
  nlinarith [mul_pos hδ hi0, mul_lt_mul_of_pos_right Real.pi_lt_four (by linarith : 0 < (n:ℝ))]

private lemma geom_bound (K N S : ℝ) (hk : 1 ≤ K) (hn : 0 < N)
    (hs : 0 ≤ S) (hs' : S ≤ 9*N) :
    (N + S*K)*(K*(S/N^2)) + S*(K*(S/N^2)) ≤ ((1+9*K)*K+9*K)*S/N := by
  have hk' : 0 ≤ K := by linarith
  calc
    _ ≤ (N + 9*N*K)*(K*(S/N^2)) + 9*N*(K*(S/N^2)) := by gcongr
    _ = _ := by field_simp

private def cost (K : ℝ) : ℝ := (1+9*K)*K+9*K

set_option maxHeartbeats 550000 in
private lemma rr_bound (δ K : ℝ) (hδ : 0 < δ) (hk : 1 ≤ K) (hb : hasK δ K)
    (s : ℂ) (hs : s.re = 1/2) (hi : 2 ≤ s.im) (n : ℕ) (hn : 1 ≤ n)
    (hy : (1+δ)*s.im ≤ 2*π*n) :
    ‖rr s (n+1) - rr s n‖ ≤ 4*cost K*‖s‖*(fr n - fr (n+1)) := by
  have hx : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hp : 0 < K := by linarith
  have hs0 : s ≠ 0 := by intro h;rw [h,Complex.zero_re] at hs;norm_num at hs
  have ht : 1/((n+1:ℕ):ℝ) ≤ 1/(n:ℝ) := one_div_le_one_div_of_le hx (by simp)
  have ht' : 1/(n:ℝ)-1/((n+1:ℕ):ℝ) ≤ 1/(n:ℝ)^2 := by
    push_cast
    field_simp
    linarith
  have hw : ww s n ∈ reg δ := on_ray δ hδ s hs hi n hn hy _ (by positivity) le_rfl
  have hw' : ww s (n+1) ∈ reg δ := on_ray δ hδ s hs hi n hn hy _ (by positivity) ht
  obtain ⟨hl, hu, he⟩ := ell_bd n hn
  have hz := on_ray δ hδ s hs hi n hn hy _ hl.le hu
  obtain ⟨h1,h2,_⟩ := hb _ hw _ hw'
  have h3 := (hb _ hw _ hz).2.2.trans (mul_le_mul_of_nonneg_left (w_gap s n hn _ hu he) hp.le)
  have h4 := h2.trans (mul_le_mul_of_nonneg_left (w_gap s n hn _ ht ht') hp.le)
  have h5 : ‖(n:ℂ) - s*kk (ww s n)‖ ≤ (n:ℝ) + ‖s‖*K := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_natCast, norm_mul]
    gcongr
  have h6 := ray_norm δ hδ s hs hi n hn hy
  rw [rr_step δ hδ s hs0 n hn hw, norm_mul, fsize s hs _ (by omega)]
  have hf : 0 ≤ fr (n+1) := by unfold fr; positivity
  calc
    _ ≤ (cost K*‖s‖/n) * fr (n+1) := by
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) hf
      rw [norm_mul, norm_mul]
      refine le_trans ?_ (geom_bound K n ‖s‖ hk hx (norm_nonneg _) h6)
      exact add_le_add (mul_le_mul h5 h3 (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
    _ = cost K*‖s‖ * (fr (n+1)/n) := by ring
    _ ≤ cost K*‖s‖ * (4 * (fr n - fr (n+1))) :=
      mul_le_mul_of_nonneg_left (fr_gap n hn) (by unfold cost; positivity)
    _ = _ := by ring


private lemma d_control (δ K : ℝ) (hδ : 0 < δ) (hk : 1 ≤ K) (hb : hasK δ K)
    (s : ℂ) (hs : s.re = 1/2) (hi : 2 ≤ s.im) (M : ℕ) (hm : 1 ≤ M)
    (hy : (1+δ)*s.im ≤ 2*π*M) (hz : riemannZeta s = 0) :
    ‖dd s M‖ ≤ (2*K+4*cost K)*‖s‖*fr M := by
  have hp : 0 < K := by linarith
  have hco : 0 < cost K := by unfold cost; positivity
  have hu (n : ℕ) (hn : M ≤ n) : (1+δ)*s.im ≤ 2*π*n :=
    hy.trans (by gcongr)
  have he (n : ℕ) (hn : M ≤ n) :
      |‖dd s n‖ - ‖rr s n‖| ≤ ‖s‖*K*fr M := by
    have hn1 := hm.trans hn
    have hw : ww s n ∈ reg δ := on_ray δ hδ s hs hi n hn1 (hu n hn) _ (by positivity) le_rfl
    have hw' := (hb _ hw _ hw).1
    have hfr : fr n ≤ fr M := by
      unfold fr
      exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by exact_mod_cast hn))
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [rr, sub_sub_cancel, norm_mul, norm_mul, fsize s hs n hn1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw' (norm_nonneg s)) hfr
      (by unfold fr; positivity) (by positivity)
  have ht (n : ℕ) (hn : M ≤ n) :
      ‖rr s M‖ - ‖rr s n‖ ≤ 4*cost K*‖s‖*(fr M - fr n) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hstep := rr_bound δ K hδ hk hb s hs hi n (hm.trans hn) (hu n hn)
      have hstep' := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hstep)).1
      linarith only [ih,hstep']
  have hne : s ≠ 1 := by intro h;rw [h, Complex.one_re] at hs;norm_num at hs
  have ht0 : Tendsto (dd s) atTop (𝓝 0) := by
    have h := d_lim s (by linarith)
    rw [riemannZeta_eq_inv_sub_mul hne] at hz
    rw [(mul_eq_zero.mp hz).resolve_left (inv_ne_zero (sub_ne_zero.mpr hne))] at h
    exact h
  have hl : Tendsto (fun n => ‖dd s M‖ - ‖dd s n‖) atTop (𝓝 ‖dd s M‖) := by
    simpa using ht0.norm.const_sub ‖dd s M‖
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  have h1 := (abs_le.mp (he M le_rfl)).2
  have h2 := (abs_le.mp (he n hn)).1
  have h3 := ht n hn
  have h4 : 0 ≤ 4*cost K*‖s‖*fr n := by unfold fr; positivity
  linarith only [h1,h2,h3,h4]


theorem Conjectures.TriangleLogSaving.Am130 : (open MeasureTheory in
open scoped Classical in
∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ) (M : ℕ),
 2 ≤ y → 1 ≤ M → (1+δ)*y ≤ 2*Real.pi*M →
 let s : ℂ := 1/2+Complex.I*y
 riemannZeta s = 0 →
 ‖(∑ n ∈ Finset.Icc 1 M, (n:ℂ)^(-s))-(M:ℂ)^(1-s)/(1-s)‖ ≤ C/Real.sqrt M) := by
  intro δ hδ
  obtain ⟨K,hk,hb⟩ := k_bounds δ hδ
  have hp : 0 < K := by linarith
  refine ⟨2*K + 4*cost K, by unfold cost; positivity, ?_⟩
  intro y M hy hm hmy s hz
  have hs : s.re = 1/2 := by simp [s]
  have hi : s.im = y := by simp [s]
  have hne : s ≠ 1 := by intro h;rw [h, Complex.one_re] at hs;norm_num at hs
  have hM : (M:ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hh := d_control δ K hδ hk hb s hs (by linarith) M hm (by rwa [hi]) hz
  have he : dd s M = (s - 1) * ((∑ n ∈ Finset.Icc 1 M, (n:ℂ)^(-s))-(M:ℂ)^(1-s)/(1-s)) := by
    unfold dd ff
    rw [sub_eq_add_neg (1:ℂ) s, Complex.cpow_add _ _ hM, Complex.cpow_one,
      ← sub_eq_add_neg]
    have h1 := sub_ne_zero.mpr (Ne.symm hne)
    field_simp
    ring
  have hn : ‖s-1‖ = ‖s‖ := by
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, hs]
    congr 1
    ring
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr (by intro h;rw [h,Complex.zero_re] at hs;norm_num at hs)
  rw [he, norm_mul, hn] at hh
  apply (mul_le_mul_iff_right₀ hs0).mp
  exact hh.trans_eq (by unfold fr;ring)
