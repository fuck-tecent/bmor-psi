import Mathlib
import Conjectures.Goldbach.Halasz1968ComplexMultiplicativeMeanValueZero

namespace TriInverse
open Filter Finset
open scoped Topology

noncomputable def S (a : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Icc 1 N, a n

theorem S_succ (a : ℕ → ℂ) (i : ℕ) : S a (i+1) = S a i + a (i+1) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ i+1)]

/-- Abel summation up to and beyond the peak of a unimodal weight. -/
theorem weighted_bound (a : ℕ → ℂ) (w : ℕ → ℝ) (l r : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r)
    (hw : ∀ i ∈ Icc l r, 0 ≤ w i ∧ w i ≤ 1)
    (hu : ∀ i ∈ Icc l r, ∀ j ∈ Icc l r, ∀ k ∈ Icc l r,
       i ≤ j → j ≤ k → min (w i) (w k) ≤ w j)
    (B : ℝ) (hb : 0 ≤ B)
    (hs : ∀ i : ℕ, l-1 ≤ i → i ≤ r → ‖S a i‖ ≤ B) :
    ‖∑ n ∈ Icc l r, (w n : ℂ)*a n‖ ≤ 2*B := by
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Icc l r) w (Finset.nonempty_Icc.mpr hlr)
  let W := fun j => ∑ n ∈ Icc l j, (w n : ℂ) * a n
  have aux (j : ℕ) (hj : l ≤ j) (hjr : j ≤ r) :
      ‖W j - (w j : ℂ)*S a j‖ ≤ (2*w (min j k)-w j)*B := by
    induction j, hj using Nat.le_induction with
    | base =>
      have hkl := (mem_Icc.mp hk).1
      have hsm : S a l = S a (l-1)+a l := by
        simpa only [Nat.sub_add_cancel hl] using S_succ a (l-1)
      have ew : W l = (w l : ℂ)*a l := by simp [W]
      have wl := (hw l (mem_Icc.mpr ⟨le_rfl,hlr⟩)).1
      rw [min_eq_left hkl, ew, hsm, mul_add, add_comm ((w l : ℂ)*S a (l-1)), sub_add_eq_sub_sub, sub_self, zero_sub,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg wl]
      rw [show 2*w l-w l = w l by ring]
      exact mul_le_mul_of_nonneg_left (hs (l-1) le_rfl (by omega)) wl
    | succ i hi ih =>
      have h0 := mem_Icc.mpr (show l ≤ i ∧ i ≤ r by omega)
      have h1 := mem_Icc.mpr (show l ≤ i+1 ∧ i+1 ≤ r by omega)
      have variation :
          2*w (min i k)-w i + |w i - w (i+1)| = 2*w (min (i+1) k)-w (i+1) := by
        by_cases h : i < k
        · have hw' := hu i h0 (i+1) h1 k hk (by omega) h
          rw [min_eq_left (hmax i h0)] at hw'
          rw [min_eq_left h.le, min_eq_left (show i+1 ≤ k from h), abs_of_nonpos (sub_nonpos.mpr hw')]
          ring
        · have hk' : k ≤ i := by omega
          have hw' := hu k hk i h0 (i+1) h1 hk' (by omega)
          rw [min_eq_right (hmax _ h1)] at hw'
          rw [min_eq_right hk', min_eq_right (show k ≤ i+1 by omega), abs_of_nonneg (sub_nonneg.mpr hw')]
          ring
      have ew : W (i+1) = W i + (w (i+1) : ℂ)*a (i+1) := by
        unfold W
        rw [Finset.sum_Icc_succ_top (by omega : l ≤ i+1)]
      have e : W (i+1) - (w (i+1) : ℂ)*S a (i+1) =
          W i - (w i : ℂ)*S a i + ((w i - w (i+1) : ℝ) : ℂ)*S a i := by
        rw [ew, S_succ, Complex.ofReal_sub]
        ring
      rw [e, ← variation, add_mul]
      apply (norm_add_le _ _).trans
      refine add_le_add (ih (by omega)) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hs i (by omega) (by omega)) (abs_nonneg _)
  have hr := mem_Icc.mpr (show l ≤ r ∧ r ≤ r by omega)
  have wl := (hw r hr).1
  have hk1 := (hw k hk).2
  have h₁ := aux r hlr le_rfl
  rw [min_eq_right (mem_Icc.mp hk).2] at h₁
  have h₂ : ‖(w r : ℂ)*S a r‖ ≤ w r*B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg wl]
    exact mul_le_mul_of_nonneg_left (hs r (by omega) le_rfl) wl
  change ‖W r‖ ≤ _
  have he := norm_add_le (W r - (w r : ℂ)*S a r) ((w r : ℂ)*S a r)
  rw [sub_add_cancel] at he
  exact he.trans ((add_le_add h₁ h₂).trans (by nlinarith))


theorem large_prefix (a : ℕ → ℂ) (w : ℕ → ℝ) (X δ μ : ℝ)
    (hX : 3 ≤ X) (hd : 0 < δ) (hd1 : δ ≤ 1) (hm : 0 < μ) (hlg : 4 ≤ μ*X)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1)
    (hw : ∀ n ∈ Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊, 0 ≤ w n ∧ w n ≤ 1)
    (hu : ∀ i ∈ Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊, ∀ j ∈ Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊,
      ∀ k ∈ Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊, i ≤ j → j ≤ k → min (w i) (w k) ≤ w j)
    (hl : μ*X ≤ ‖∑ n ∈ Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊, (w n : ℂ)*a n‖) :
    ∃ N : ℕ, X ≤ N ∧ (N : ℝ) ≤ 2*X ∧ (μ/8)*N ≤ ‖S a N‖ := by
  let l := ⌈X⌉₊
  let r := ⌊(1+δ)*X⌋₊
  have hx : X ≤ (l:ℝ) := Nat.le_ceil X
  have h1 : 1 ≤ l := by exact_mod_cast (show (1:ℝ) ≤ l by linarith)
  have h2 : (r:ℝ) ≤ 2*X := (Nat.floor_le (by positivity : 0 ≤ (1+δ)*X)).trans (by nlinarith)
  have hr : l ≤ r := by
    by_contra! h
    have he := Finset.Icc_eq_empty (not_le.mpr h)
    change μ*X ≤ ‖∑ n ∈ Icc l r, (w n : ℂ)*a n‖ at hl
    rw [he, Finset.sum_empty, norm_zero] at hl
    linarith
  obtain ⟨N,hN,hmax⟩ := exists_max_image (Icc l r) (fun i => ‖S a i‖) (nonempty_Icc.mpr hr)
  have hst (i : ℕ) (hi : l-1 ≤ i) (hi' : i ≤ r) : ‖S a i‖ ≤ ‖S a N‖+1 := by
    by_cases he : l ≤ i
    · exact (hmax _ (mem_Icc.mpr ⟨he,hi'⟩)).trans (by simp)
    have eh : S a i = S a l - a l := by
      have hl' : l = i+1 := by omega
      rw [hl', S_succ, add_sub_cancel_right]
    rw [eh]
    exact (norm_sub_le _ _).trans (add_le_add (hmax _ (mem_Icc.mpr ⟨le_rfl,hr⟩)) (ha _ h1).le)
  have hbound := hl.trans (weighted_bound a w l r h1 hr hw hu _ (by positivity) hst)
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hN
  have hn2 : (N:ℝ) ≤ 2*X := le_trans (Nat.cast_le.mpr hhi) h2
  exact ⟨N, hx.trans (Nat.cast_le.mpr hlo), hn2, by nlinarith⟩

end TriInverse

open Filter Finset OAI.TwoPointCorrelations
open scoped Topology ComplexConjugate
namespace TriInverse
noncomputable section

def K : ℝ := 36 * (halaszPrimePowerLogConstant + 1) * Real.exp 8

/-- Retain the size of the twisted mean in the phase estimate. -/
theorem near :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℂ, f 1 = 1 → OAI.TwoPointCorrelations.Multiplicative f →
      OneBounded f → ∀ t : ℝ,
      squaredDistance f (mrtArchimedeanTwist t) N ≤ Real.log (Real.log N)/8 →
      |t| ≤ (Real.log N) ^ (1/(16 : ℝ)) →
      ‖S f N‖ ≤ K * N * (Real.log N) ^ (-1/(16 : ℝ)) +
        2/(1+|t|) * ‖S (halaszTwistedFunction f t) N‖ := by
  filter_upwards [halasz_near_renormalization] with N hb
  intro f hf1 hfm hfb t hd ht
  have h := hb f hf1 hfm hfb ∅ (by simp) (by simp) t hd (-t) (by rwa [abs_neg])
  have hmask : mrtMissingCoefficient f ∅ = f := by
    funext n
    simp [mrtMissingCoefficient, mrtPrimeMask, mrtPrimeAvoids]
  have hcancel : halaszPhaseMean (halaszTwistedFunction f t) (-t) N = S f N := by
    exact sum_congr rfl fun n _ => HalaszAssembly.twisted_phase_cancel f t n
  have hz (g : ℕ → ℂ) : halaszPhaseMean g 0 N = S g N := by
    simp [halaszPhaseMean, halaszPowerPhase, S]
  dsimp only at h
  rw [hmask, hcancel, hz] at h
  have ht' := OAI.JointDickman.halasz_phase_factor_decay (-t) N
  rw [abs_neg] at ht'
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h
    ((norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right ht' (norm_nonneg _))))

theorem twist_sum (f : ℕ → ℂ) (t : ℝ) (N : ℕ) :
    (∑ p ∈ (Icc 2 N).filter Nat.Prime,
      (1-(f p*Complex.exp (Complex.I*((-t*Real.log p:ℝ):ℂ))).re)/(p:ℝ)) =
       squaredDistance f (mrtArchimedeanTwist t) N := by
  rw [squaredDistance, HalaszCompact.primesUpTo_eq]
  apply sum_congr rfl
  intro p _
  have h : conj (mrtArchimedeanTwist t p) =
      Complex.exp (Complex.I*((-t*Real.log p:ℝ):ℂ)) := by
    rw [mrtArchimedeanTwist, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, neg_mul, Complex.ofReal_neg]
    congr 1
    ring
  rw [h]

end
end TriInverse

open Filter Finset OAI.TwoPointCorrelations
open scoped Topology
namespace TriInverse

theorem combine (μ A v n Y Z : ℝ) (hm : 0 < μ) (hv : 1 ≤ v) (hn : 0 < n)
    (hl : μ/8*n ≤ Y) (hb : Y ≤ μ/64*n + 2/v*Z)
    (hz : Z ≤ n*(A+μ/64)) : μ*v ≤ 32*A := by
  have h₁ : (μ/8*n - μ/64*n)*v ≤ 2*Z := by
    apply (le_div_iff₀ (show 0 < v by linarith)).mp
    rw [mul_div_right_comm]
    linarith
  have h₂ : 7*μ*v ≤ 128*(A+μ/64) := by
    apply le_of_mul_le_mul_right _ hn
    linarith only [h₁, hz]
  linarith only [h₂, hm, mul_le_mul_of_nonneg_left hv hm.le]

/- Minimize the distance first. A smaller distance after twisting would have
to come from a high frequency, which already forces a small twisted mean. -/
set_option maxHeartbeats 1600000 in
theorem inverse_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ℝ, 0 < μ →
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℂ, f 1 = 1 → OAI.TwoPointCorrelations.Multiplicative f →
      OneBounded f → μ/8*N ≤ ‖S f N‖ →
      ∃ t : ℝ, 2*|t| ≤ Real.log N ∧
        let d := squaredDistance f (mrtArchimedeanTwist t) N
        μ*(1+|t|) ≤ C*(d+1)*Real.exp (-d) := by
  obtain ⟨C, X₀, hC, hmean⟩ := halasz_general_mean_value
  refine ⟨32*C, by positivity, ?_⟩
  intro μ hm
  have he : 0 < μ/64 := by positivity
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlogError : Tendsto
      (fun N : ℕ => C * (Real.log (Real.log (N : ℝ)) / Real.log N))
      atTop (nhds 0) := by
    have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog
    simpa only [Function.comp_def, pow_one, one_mul, add_zero, mul_zero] using
      hh.const_mul C
  have hnearError : Tendsto
      (fun N : ℕ => K * (Real.log (N : ℝ)) ^ (-1 / (16 : ℝ)))
      atTop (nhds 0) := by
    have hh := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hlog
    simpa only [Function.comp_def, neg_div, mul_zero] using hh.const_mul K
  have hdecay : Tendsto (fun M : ℝ => C * ((M + 1) * Real.exp (-M)))
      atTop (nhds 0) := by
    have hzero := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have hone := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hh : Tendsto (fun M : ℝ => (M + 1) * Real.exp (-M)) atTop (nhds 0) := by
      simpa [add_mul] using hone.add hzero
    simpa only [mul_zero] using hh.const_mul C
  obtain ⟨M, hM, hsmall⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and
      (hdecay.eventually (eventually_le_nhds he))).exists
  have hXN : ∀ᶠ N : ℕ in atTop, X₀ ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X₀)
  filter_upwards [near, HalaszHighFrequency.mean_small M (μ/64) hM he,
    hloglog.eventually (eventually_ge_atTop (8*M)), hXN,
    hlogError.eventually (eventually_le_nhds he), hnearError.eventually (eventually_le_nhds he),
    eventually_ge_atTop (1 : ℕ), hlog.eventually (eventually_ge_atTop 4)]
    with N hnear hhigh hcut hX herr herr' hN hL
  intro f hf1 hfm hfb hl
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let L := Real.log (N : ℝ)
  let R := L ^ (1/(16 : ℝ))
  change 4 ≤ L at hL
  have hR : 2*R ≤ L := by
    have hs : R ≤ Real.sqrt L := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    nlinarith [Real.sq_sqrt (show 0 ≤ L by linarith), sq_nonneg (Real.sqrt L - 2)]
  have hL8 : L ≤ L^8 := le_self_pow₀ (by linarith) (by decide)
  have hL0 : 0 ≤ L^8 := by linarith
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show -(L^8) ≤ L^8 by linarith))
    (HalaszCompact.distance_continuous f N).continuousOn
  let d := squaredDistance f (mrtArchimedeanTwist t) N
  have hd := halasz_distance_nonneg f hfb N t
  change 0 ≤ d at hd
  have hmin' : ∀ u ∈ Set.Icc (-(L^8)) (L^8),
      d ≤ squaredDistance f (mrtArchimedeanTwist u) N := fun _ hu => hmin hu
  have hdM : d ≤ M := by
    by_contra! h
    have hb : ‖S f N‖ ≤ C*N*((M+1)*Real.exp (-M)+Real.log L/L) :=
      hmean N hX f hf1 hfm hfb M hM (fun u hu => h.le.trans (hmin' u hu))
    change C * (Real.log L / L) ≤ μ/64 at herr
    linarith only [hb, hl, mul_le_mul_of_nonneg_right herr hn.le,
      mul_le_mul_of_nonneg_right hsmall hn.le, mul_pos hm hn]
  have htR : |t| ≤ R := by
    by_contra! h
    have hb : ‖S f N‖ ≤ μ/64*N :=
      (div_le_iff₀ hn).mp (hhigh f hf1 hfm hfb t hdM h.le (abs_le.mpr ht))
    linarith only [hl, hb, mul_pos hm hn]
  let g := halaszTwistedFunction f t
  have hg1 := halasz_twisted_one f hf1 t
  have hgm := halasz_twisted_multiplicative f hfm t
  have hgb := halasz_twisted_oneBounded f hfb t
  have hg : ‖S g N‖ ≤ (N:ℝ)*(C*((d+1)*Real.exp (-d))+μ/64) := by
    by_cases hfar : ∀ u ∈ Set.Icc (-(L^8)) (L^8),
        d ≤ squaredDistance g (mrtArchimedeanTwist u) N
    · have hb : ‖S g N‖ ≤ C*N*((d+1)*Real.exp (-d)+Real.log L/L) :=
        hmean N hX g hg1 hgm hgb d hd hfar
      change C * (Real.log L / L) ≤ μ/64 at herr
      linarith only [hb, mul_le_mul_of_nonneg_right herr hn.le]
    push Not at hfar
    obtain ⟨u, hu, hdu⟩ := hfar
    have huR : R ≤ |u| := by
      by_contra! h
      have htu : |t+u| ≤ L^8 :=
        (abs_add_le _ _).trans (by linarith only [htR, h, hR, hL8])
      apply hdu.not_ge
      unfold g
      rw [halasz_twisted_distance]
      exact hmin' _ (abs_le.mp htu)
    have hb : ‖S g N‖ ≤ μ/64*N :=
      (div_le_iff₀ hn).mp (hhigh g hg1 hgm hgb u (hdu.le.trans hdM) huR (abs_le.mpr hu))
    rw [mul_comm] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hn.le)
  have hphase := hnear f hf1 hfm hfb t (hdM.trans (by linarith only [hcut])) htR
  have hb : ‖S f N‖ ≤ μ/64*N + 2/(1+|t|)*‖S g N‖ := by
    refine hphase.trans (add_le_add_left ?_ _)
    linarith only [mul_le_mul_of_nonneg_right herr' hn.le]
  refine ⟨t, by change 2*|t| ≤ L; linarith only [htR, hR], ?_⟩
  dsimp only
  have h := combine μ _ (1+|t|) N _ _ hm (by simp) hn hl hb hg
  change μ*(1+|t|) ≤ 32*C*(d+1)*Real.exp (-d)
  linarith only [h]

end TriInverse

namespace TriInverse

theorem log_bound (C : ℝ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ d t : ℝ, 0 < μ → μ ≤ 1 → 0 ≤ d →
      μ*(1+|t|) ≤ C*(d+1)*Real.exp (-d) →
      d + Real.log (1+|t|) ≤ Real.log (1/μ)+A*Real.log (2+Real.log (1/μ)) := by
  let B := max 1 C
  have hB : 1 ≤ B := le_max_left _ _
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hb := Real.log_nonneg hB
  let D := 2*Real.log B+4
  have hD : 1 ≤ D := by unfold D; linarith
  have hDp := zero_lt_one.trans_le hD
  have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hd' := Real.log_nonneg hD
  let k := (Real.log B + Real.log D) / Real.log 2
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨1+k, by positivity, ?_⟩
  intro μ d t hm hm1 hd h
  let U := Real.log (1/μ)
  have hU : 0 ≤ U := Real.log_nonneg ((le_div_iff₀ hm).mpr (by linarith))
  have hv : 0 < 1+|t| := by positivity
  have hp : 0 < d+1 := by positivity
  have hh : d+Real.log (1+|t|) ≤ U+Real.log B+Real.log (d+1) := by
    have hlog := Real.log_le_log (mul_pos hm hv) h
    rw [Real.log_mul hm.ne' hv.ne', Real.log_mul (mul_pos hC hp).ne' (Real.exp_pos _).ne',
      Real.log_mul hC.ne' hp.ne', Real.log_exp] at hlog
    unfold U
    rw [one_div, Real.log_inv]
    linarith only [hlog, Real.log_le_log hC (show C ≤ B from le_max_right _ _)]
  have hhalf : Real.log (d+1) ≤ d/2+1 := by
    have hs := Real.log_le_sub_one_of_pos (half_pos hp)
    rw [Real.log_div hp.ne' (by norm_num)] at hs
    linarith only [hs, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hsize : d+1 ≤ D*(2+U) := by
    have hv' : 0 ≤ Real.log (1+|t|) := Real.log_nonneg (by simp)
    unfold D
    linarith only [hh, hv', hhalf, hb, hU, mul_nonneg hb hU]
  have hld := Real.log_le_log hp hsize
  rw [Real.log_mul hDp.ne' (by positivity)] at hld
  have hfinal : Real.log B + Real.log D ≤ k * Real.log (2+U) := by
    calc
      _ = k * Real.log 2 := (div_mul_cancel₀ _ h₂.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith only [hU])) hk
  change d + Real.log (1+|t|) ≤ U + (1+k)*Real.log (2+U)
  linarith only [hh, hld, hfinal]

end TriInverse

open TriInverse OAI.TwoPointCorrelations

theorem Conjectures.TriangleLogSaving.SI15 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∃ C : ℝ, 0 < C ∧ ∀ c κ δ : ℝ, 0 < c → c ≤ 1 → 0 < κ → κ ≤ 1 → 0 < δ → δ ≤ 1 →
let μ := κ*c*δ
∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
∀ w : ℕ → ℝ,
 let J := Finset.Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊
 (∀ n ∈ J, 0 ≤ w n ∧ w n ≤ 1) →
 (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i ≤ j → j ≤ k → min (w i) (w k) ≤ w j) →
 c*δ*X ≤ ∑ n ∈ J, w n →
 κ*(∑ n ∈ J, w n) ≤ ‖∑ n ∈ J, (w n:ℂ)*a n‖ →
 ∃ τ : ℝ, |τ| ≤ Real.log X ∧
  (∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
   (1-(a p*e (-τ*Real.log p)).re)/(p:ℝ)) + Real.log (1+|τ|) ≤
     Real.log (1/μ)+C*Real.log (2+Real.log (1/μ))) := by
  obtain ⟨C, hC, hinv⟩ := inverse_mean
  obtain ⟨A, hA, hlog⟩ := log_bound C hC
  refine ⟨A, hA, ?_⟩
  intro c κ δ hc hc1 hk hk1 hd hd1
  let μ := κ*c*δ
  have hm : 0 < μ := mul_pos (mul_pos hk hc) hd
  have hm1 : μ ≤ 1 := by
    have hkc : κ*c ≤ 1 := (mul_le_of_le_one_left hc.le hk1).trans hc1
    exact (mul_le_of_le_one_left hd.le hkc).trans hd1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hinv μ hm)
  refine ⟨max 3 (max (4/μ) N₀), le_max_left _ _, ?_⟩
  intro X hX a ha ham w J hw hu hmass hlarge
  obtain ⟨h3, hX'⟩ := max_le_iff.mp hX
  obtain ⟨h4, h0⟩ := max_le_iff.mp hX'
  have hx : 4 ≤ μ*X := by rw [mul_comm]; exact (div_le_iff₀ hm).mp h4
  have hl : μ*X ≤ ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊, (w n:ℂ)*a n‖ := by
    calc
      μ*X = κ*(c*δ*X) := by unfold μ; ring
      _ ≤ κ*(∑ n ∈ J, w n) := mul_le_mul_of_nonneg_left hmass hk.le
      _ ≤ _ := hlarge
  obtain ⟨N,hXN,hN,hS⟩ := large_prefix a w X δ μ h3 hd hd1 hm hx ha hw hu hl
  have ha1 : a 1 = 1 := by
    have hne : a 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [ha 1 le_rfl]; norm_num)
    apply mul_left_cancel₀ hne
    simpa only [one_mul, mul_one] using (ham 1 1 le_rfl le_rfl).symm
  have hmult : OAI.TwoPointCorrelations.Multiplicative a := fun i j hi hj _ => ham i j hi hj
  have hbound : OneBounded a := fun i hi => (ha i hi).le
  have hN' : N₀ ≤ N := Nat.cast_le.mp (h0.trans hXN)
  obtain ⟨t, ht, hb⟩ := hN₀ N hN' a ha1 hmult hbound hS
  refine ⟨t, ?_, ?_⟩
  · have hxp : 0 < X := by linarith
    have hnlog := Real.log_le_log (hxp.trans_le hXN) hN
    rw [Real.log_mul (by norm_num) hxp.ne'] at hnlog
    linarith only [ht, hnlog, Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ X by linarith)]
  · have hfl : ⌊X⌋₊ ≤ N := Nat.cast_le.mp ((Nat.floor_le (by linarith : 0 ≤ X)).trans hXN)
    have hdist := HalaszCompact.distance_mono a hbound t hfl
    have hadd := hlog μ _ t hm hm1 (halasz_distance_nonneg a hbound N t) hb
    exact (add_le_add_left ((twist_sum a t ⌊X⌋₊).le.trans hdist) _).trans hadd
