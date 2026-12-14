import Conjectures.Tfc.Tf076.RefBoost
import Conjectures.Tfc.Q4HighMultiplierEnvelope
import Conjectures.Tfc.Q4HighBlockFinitePositive
import Conjectures.Tfc.Q4SchurThreeComparisonMatrix
import Conjectures.Tfc.Q4SchurVertexExclusion

namespace Tf076HighBlock

open MeasureTheory Real Set Filter Topology
open scoped ENNReal BigOperators InnerProductSpace
open Route255Helpers Route255Banach Route255CertData Route255Cert Route255Linearize
open Tf076RefBoost

noncomputable abbrev L2H := Route255Linearize.HSpace

/-! ### Section 1: High Multiplier Envelope pEnv and Pointwise Secant Slope Bound -/

def aEnv : List ℤ :=
  [307184, 201317, -158649, -43458, 63969, 13070, -30873, -3921, 16338, 313,
   -9026, 1373, 5043, -2231, -2781, 2656, 1479, -2818, -737, 2804, 327, -2664, -110, 2436, -1]

noncomputable def pEnv (t : ℝ) : ℝ :=
  (∑ d ∈ Finset.range 25, (aEnv.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t) / 100000

noncomputable def fEnv (d : ℕ) : ℝ :=
  (aEnv.getD d 0 : ℝ) / (if d = 0 then 100000 else 200000)

noncomputable def PEnv (i j : ℕ) : ℝ :=
  fEnv (i - j + (j - i)) - fEnv (i + j + 2)

lemma pEnv_props (t : ISet) :
    0 ≤ pEnv t.val ∧ pEnv t.val ≤ 6 ∧
    (t.val ≤ -67 / 1000 → (864 / 125) * (1 + t.val) ≤ (1 - t.val) ^ 2 * pEnv t.val) ∧
    (-67 / 1000 ≤ t.val → t.val ≤ 37 / 200 → 17 / 3 ≤ pEnv t.val) ∧
    (37 / 200 ≤ t.val → 6709 / 1000 ≤ (1 + t.val) * pEnv t.val) :=
  Conjectures.Tfc.Q4HighMultiplierEnvelope t.val t.property

lemma continuous_pEnv : Continuous (fun t : ISet => pEnv t.val) := by
  dsimp only [pEnv]
  fun_prop

lemma integral_pEnv_U_U (i j : ℕ) :
    (∫ t : ISet, pEnv t.val * UFun i t * UFun j t ∂mu) = PEnv i j := by
  have hrew : (fun t : ISet => pEnv t.val * UFun i t * UFun j t) =
      fun t => (∑ d ∈ Finset.range 25, (aEnv.getD d 0 : ℝ) *
        ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t)) / 100000 := by
    ext t; dsimp only [pEnv]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun d _ => by ring
  rw [hrew, integral_div]
  have hint (d : ℕ) : Integrable (fun t : ISet =>
      (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t) mu :=
    integrable_mu_of_continuous (by
      refine (((Polynomial.continuous _).comp continuous_subtype_val).mul ?_).mul ?_ <;>
        exact (Polynomial.continuous _).comp continuous_subtype_val)
  have hsum_int : ∀ s : Finset ℕ,
      (∫ t : ISet, ∑ d ∈ s, (aEnv.getD d 0 : ℝ) *
        ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t) ∂mu) =
      ∑ d ∈ s, ∫ t : ISet, (aEnv.getD d 0 : ℝ) *
        ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t) ∂mu := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h1 : (fun t : ISet => ∑ d ∈ insert a s, (aEnv.getD d 0 : ℝ) *
          ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t)) =
          fun t => (aEnv.getD a 0 : ℝ) *
            ((Polynomial.Chebyshev.T ℝ (a : ℤ)).eval t.val * UFun i t * UFun j t) +
            ∑ d ∈ s, (aEnv.getD d 0 : ℝ) *
            ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t) := by
        ext t; exact Finset.sum_insert ha
      have hcs : Integrable (fun t : ISet => ∑ d ∈ s, (aEnv.getD d 0 : ℝ) *
          ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t)) mu :=
        integrable_mu_of_continuous (by fun_prop)
      rw [h1, integral_add ((hint a).const_mul _) hcs, ih, Finset.sum_insert ha]
  rw [hsum_int]
  simp_rw [integral_const_mul, integral_T_U_U]
  rw [Finset.sum_div]
  have hterm : ∀ d ∈ Finset.range 25,
      (aEnv.getD d 0 : ℝ) * ((if d = 0 then 1 else (1 / 2 : ℝ)) *
        ((if d = i - j + (j - i) then (1 : ℝ) else 0) - (if d = i + j + 2 then (1 : ℝ) else 0))) / 100000 =
      fEnv d * (if d = i - j + (j - i) then (1 : ℝ) else 0) -
        fEnv d * (if d = i + j + 2 then (1 : ℝ) else 0) := by
    intro d _
    dsimp only [fEnv]
    by_cases hd0 : d = 0
    · subst hd0; simp only [↓reduceIte]; split_ifs <;> ring
    · simp only [hd0, ↓reduceIte]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hpick (m : ℕ) : ∑ d ∈ Finset.range 25, fEnv d * (if d = m then (1 : ℝ) else 0) = fEnv m := by
    by_cases hm : m < 25
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d _ hdm; simp [hdm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    · have h0 : fEnv m = 0 := by
        dsimp only [fEnv]
        have hlen : aEnv.length = 25 := by decide
        have hgd : aEnv.getD m 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hgd]; simp
      rw [h0]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_range] at hd
      rw [ite_eq_right (by omega : d ≠ m), mul_zero]
  rw [hpick, hpick]; rfl

lemma PEnv_eq_zero_of_gap {i j : ℕ} (h : 25 ≤ i - j + (j - i)) : PEnv i j = 0 := by
  have hf0 (d : ℕ) (hd : 25 ≤ d) : fEnv d = 0 := by
    dsimp only [fEnv]
    have hlen : aEnv.length = 25 := by decide
    have hgd : aEnv.getD d 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hgd]; simp
  dsimp only [PEnv]
  rw [hf0 _ h, hf0 _ (by omega : 25 ≤ i + j + 2), sub_self]

noncomputable def secantSrc (t : ISet) (s₁ s₂ : ℝ) : ℝ :=
  if s₁ = s₂ then 0 else (srcFun t s₁ - srcFun t s₂) / (s₁ - s₂)

lemma secantSrc_mul (t : ISet) (s₁ s₂ : ℝ) :
    secantSrc t s₁ s₂ * (s₁ - s₂) = srcFun t s₁ - srcFun t s₂ := by
  dsimp only [secantSrc]
  by_cases h : s₁ = s₂
  · subst h; simp
  · rw [ite_eq_right h, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

lemma srcFun_eq_clampCubic (t : ISet) (s : ℝ) (hv : vFun t ≠ 0) :
    srcFun t s = (5 / (vFun t) ^ 2) * clampCubic (bOfV (vFun t)) (vFun t * s) := by
  dsimp only [srcFun, bOfV, clampCubic, phi, phi']
  rw [ite_eq_right hv]

lemma hasDerivAt_srcFun (t : ISet) (hv : 0 < vFun t) (s : ℝ) :
    HasDerivAt (fun x => srcFun t x)
      ((5 / vFun t) * phi' (max (-bOfV (vFun t)) (min (bOfV (vFun t)) (vFun t * s)))) s := by
  have hb_pos : 0 < bOfV (vFun t) := by
    dsimp only [bOfV]
    by_cases h1 : vFun t = 1
    · rw [ite_eq_left h1]; norm_num
    · rw [ite_eq_right h1]
      have h1m : 0 < 1 - vFun t := by linarith [(vFun_bounds t).2, lt_of_le_of_ne (vFun_bounds t).2 h1]
      exact lt_min (by norm_num) (div_pos (mul_pos (by norm_num) hv) h1m)
  have heq : (fun x => srcFun t x) = fun x => (5 / (vFun t) ^ 2) * clampCubic (bOfV (vFun t)) (vFun t * x) := by
    ext x; exact srcFun_eq_clampCubic t x hv.ne'
  rw [heq]
  have hlin : HasDerivAt (fun x : ℝ => vFun t * x) (vFun t) s := by
    simpa using (hasDerivAt_id s).const_mul (vFun t)
  have hcomp := (hasDerivAt_clampCubic_z (z₀ := vFun t * s) hb_pos).comp s hlin
  have hmul := hcomp.const_mul (5 / (vFun t) ^ 2)
  refine hmul.congr_deriv ?_
  dsimp only [clampCubicDerivZ]
  field_simp [hv.ne']

lemma deriv_srcFun_bounds (t : ISet) (hv : 0 < vFun t) (c : ℝ) (hc : |c| ≤ bOfV (vFun t)) :
    0 ≤ (5 / vFun t) * phi' c ∧ (5 / vFun t) * phi' c ≤ pEnv t.val := by
  obtain ⟨hp0, _, hleft, hmid, hright⟩ := pEnv_props t
  obtain ⟨hv0, hv1⟩ := vFun_bounds t
  have hphi_nn : 0 ≤ phi' c := by
    dsimp only [phi']; positivity
  refine ⟨mul_nonneg (by positivity) hphi_nn, ?_⟩
  have hpeq : (5 / vFun t) * phi' c =
      (15 / vFun t) * ((wFun c) ^ 2 / (1 + 5 * (wFun c) ^ 4)) := by
    dsimp only [phi']; ring
  rcases le_total t.val (-67 / 1000) with htl | htl
  · have hv_lt1 : vFun t < 1 := by dsimp only [vFun]; linarith
    have h1m : 0 < 1 - vFun t := by linarith
    have hcb : |c| ≤ (12 / 25 : ℝ) * vFun t / (1 - vFun t) := by
      have hb : bOfV (vFun t) ≤ (12 / 25 : ℝ) * vFun t / (1 - vFun t) := by
        dsimp only [bOfV]; rw [ite_eq_right hv_lt1.ne]; exact min_le_right _ _
      exact le_trans hc hb
    set y := wFun c
    have hyc : |y| ≤ |c| := abs_w_le c
    have hy2 : y ^ 2 ≤ ((12 / 25 : ℝ) * vFun t / (1 - vFun t)) ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) (le_trans hyc hcb) 2
    have hden : 1 ≤ 1 + 5 * y ^ 4 := by nlinarith [pow_nonneg (sq_nonneg y) 2]
    have hfrac : y ^ 2 / (1 + 5 * y ^ 4) ≤ y ^ 2 := div_le_self (sq_nonneg y) hden
    have hstep1 : (5 / vFun t) * phi' c ≤ (15 / vFun t) * ((12 / 25 : ℝ) * vFun t / (1 - vFun t)) ^ 2 := by
      rw [hpeq]
      exact mul_le_mul_of_nonneg_left (le_trans hfrac hy2) (by positivity)
    have hstep2 : (15 / vFun t) * ((12 / 25 : ℝ) * vFun t / (1 - vFun t)) ^ 2 =
        ((864 / 125 : ℝ) * (1 + t.val)) / (1 - t.val) ^ 2 := by
      have h1mt : 1 - t.val ≠ 0 := by linarith
      have h1pt : 1 + t.val ≠ 0 := by dsimp only [vFun] at hv; linarith
      have hv_eq : vFun t = (1 + t.val) / 2 := rfl
      have h1mv : 1 - vFun t = (1 - t.val) / 2 := by dsimp only [vFun]; ring
      rw [hv_eq, h1mv]
      field_simp [h1mt, h1pt]; ring
    rw [hstep2] at hstep1
    have h1mt_pos : 0 < (1 - t.val) ^ 2 := sq_pos_of_pos (by linarith)
    exact le_trans hstep1 ((div_le_iff₀ h1mt_pos).mpr (by linarith [hleft htl]))
  · rcases le_total t.val (37 / 200) with htm | htr
    · have h17 := (slope_bound_17_3 hv hv1 hc).2
      rw [hpeq]
      exact le_trans h17.le (hmid htl htm)
    · set y := wFun c
      have hden_pos : 0 < 1 + 5 * y ^ 4 := by positivity
      have h30 : 30 * y ^ 2 / (1 + 5 * y ^ 4) ≤ 6709 / 1000 := by
        rw [div_le_iff₀ hden_pos]
        have hsq : 0 ≤ (y ^ 2 - 3000 / 6709 : ℝ) ^ 2 := sq_nonneg _
        have hy4 : y ^ 4 = (y ^ 2) ^ 2 := by ring
        rw [hy4]; nlinarith
      have h1pt_pos : 0 < 1 + t.val := by linarith
      have hv_eq : (15 / vFun t) * (y ^ 2 / (1 + 5 * y ^ 4)) =
          (30 * y ^ 2 / (1 + 5 * y ^ 4)) / (1 + t.val) := by
        dsimp only [vFun] at hv ⊢
        field_simp [hv.ne', h1pt_pos.ne']; ring
      rw [hpeq, hv_eq]
      have hdiv := div_le_div_of_nonneg_right h30 h1pt_pos.le
      exact le_trans hdiv ((div_le_iff₀ h1pt_pos).mpr (by linarith [hright htr]))

lemma secantSrc_bounds (t : ISet) (s₁ s₂ : ℝ) :
    0 ≤ secantSrc t s₁ s₂ ∧ secantSrc t s₁ s₂ ≤ pEnv t.val := by
  obtain ⟨hp0, _, _, _, _⟩ := pEnv_props t
  by_cases heq : s₁ = s₂
  · dsimp only [secantSrc]; rw [ite_eq_left heq]; exact ⟨le_rfl, hp0⟩
  · by_cases hv0 : vFun t = 0
    · have hsrc0 (s : ℝ) : srcFun t s = 0 := by dsimp only [srcFun]; rw [ite_eq_left hv0]
      dsimp only [secantSrc]; rw [ite_eq_right heq, hsrc0, hsrc0, sub_self, zero_div]
      exact ⟨le_rfl, hp0⟩
    · have hv : 0 < vFun t := lt_of_le_of_ne (vFun_bounds t).1 (Ne.symm hv0)
      have hcl_le (x : ℝ) : |max (-bOfV (vFun t)) (min (bOfV (vFun t)) (vFun t * x))| ≤ bOfV (vFun t) := by
        have hb0 : 0 ≤ bOfV (vFun t) := by
          dsimp only [bOfV]
          by_cases h1 : vFun t = 1
          · rw [ite_eq_left h1]; norm_num
          · rw [ite_eq_right h1]
            have h1m : 0 ≤ 1 - vFun t := sub_nonneg.mpr (vFun_bounds t).2
            exact le_min (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hv.le) h1m)
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      dsimp only [secantSrc]; rw [ite_eq_right heq]
      rcases lt_or_gt_of_ne heq with hlt | hlt
      · have hcont : ContinuousOn (fun x => srcFun t x) (Set.Icc s₁ s₂) :=
          fun x _ => (hasDerivAt_srcFun t hv x).continuousAt.continuousWithinAt
        obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun x => srcFun t x) _ hlt hcont
          (fun x _ => hasDerivAt_srcFun t hv x)
        have hslope : (srcFun t s₁ - srcFun t s₂) / (s₁ - s₂) =
            (srcFun t s₂ - srcFun t s₁) / (s₂ - s₁) := by
          rw [← neg_sub s₂ s₁, ← neg_sub (srcFun t s₂) (srcFun t s₁), neg_div_neg_eq]
        rw [hslope, ← hξ]
        exact deriv_srcFun_bounds t hv _ (hcl_le ξ)
      · have hcont : ContinuousOn (fun x => srcFun t x) (Set.Icc s₂ s₁) :=
          fun x _ => (hasDerivAt_srcFun t hv x).continuousAt.continuousWithinAt
        obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun x => srcFun t x) _ hlt hcont
          (fun x _ => hasDerivAt_srcFun t hv x)
        rw [← hξ]
        exact deriv_srcFun_bounds t hv _ (hcl_le ξ)

lemma measurable_secantSrc (f g : FieldT) :
    Measurable (fun t : ISet => secantSrc t (f t) (g t)) := by
  have heq : (fun t : ISet => secantSrc t (f t) (g t)) =
      fun t => if f t = g t then (0 : ℝ) else (nsFun f t - nsFun g t) / (f t - g t) := rfl
  rw [heq]
  have hf : Measurable (fun t : ISet => f t) := f.continuous.measurable
  have hg : Measurable (fun t : ISet => g t) := g.continuous.measurable
  have hnf : Measurable (fun t : ISet => nsFun f t) := (continuous_ns f).measurable
  have hng : Measurable (fun t : ISet => nsFun g t) := (continuous_ns g).measurable
  exact Measurable.ite (measurableSet_eq_fun hf hg) measurable_const ((hnf.sub hng).div (hf.sub hg))

/-! ### Section 2: L² Multiplication Operator by a Bounded Measurable Weight m -/

lemma mulM_memLp (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (V : L2Mu) :
    MemLp (fun t : ISet => m t * V t) 2 mu := by
  have hmeas : AEStronglyMeasurable (fun t : ISet => m t * V t) mu :=
    hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable V)
  have hg : MemLp (fun t : ISet => (6 : ℝ) * ‖V t‖) 2 mu := (Lp.memLp V).norm.const_mul 6
  refine hg.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb t).1]
  exact mul_le_mul_of_nonneg_right (hb t).2 (abs_nonneg _)

noncomputable def mulMLp (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6)
    (V : L2Mu) : L2Mu :=
  (mulM_memLp m hm hb V).toLp (fun t => m t * V t)

lemma coeFn_mulMLp (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (V : L2Mu) :
    (mulMLp m hm hb V : ISet → ℝ) =ᵐ[mu] fun t => m t * V t :=
  (mulM_memLp m hm hb V).coeFn_toLp

lemma mulMLp_add (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (V₁ V₂ : L2Mu) :
    mulMLp m hm hb (V₁ + V₂) = mulMLp m hm hb V₁ + mulMLp m hm hb V₂ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulMLp m hm hb (V₁ + V₂), coeFn_mulMLp m hm hb V₁, coeFn_mulMLp m hm hb V₂,
    Lp.coeFn_add V₁ V₂, Lp.coeFn_add (mulMLp m hm hb V₁) (mulMLp m hm hb V₂)] with t h12 h1 h2 ha1 ha2
  rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply]; ring

lemma mulMLp_sub (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (V₁ V₂ : L2Mu) :
    mulMLp m hm hb (V₁ - V₂) = mulMLp m hm hb V₁ - mulMLp m hm hb V₂ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulMLp m hm hb (V₁ - V₂), coeFn_mulMLp m hm hb V₁, coeFn_mulMLp m hm hb V₂,
    Lp.coeFn_sub V₁ V₂, Lp.coeFn_sub (mulMLp m hm hb V₁) (mulMLp m hm hb V₂)] with t h12 h1 h2 hs1 hs2
  rw [h12, hs2, Pi.sub_apply, h1, h2, hs1, Pi.sub_apply]; ring

lemma mulMLp_smul (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (c : ℝ) (V : L2Mu) :
    mulMLp m hm hb (c • V) = c • mulMLp m hm hb V := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulMLp m hm hb (c • V), coeFn_mulMLp m hm hb V,
    Lp.coeFn_smul c V, Lp.coeFn_smul c (mulMLp m hm hb V)] with t hcv hv hs1 hs2
  rw [hcv, hs2, Pi.smul_apply, smul_eq_mul, hv, hs1, Pi.smul_apply, smul_eq_mul]; ring

lemma mulMLp_zero (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6) :
    mulMLp m hm hb 0 = 0 := by
  have h := mulMLp_smul m hm hb 0 0
  simpa using h

lemma inner_mulMLp_eq (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (V W : L2Mu) :
    ⟪mulMLp m hm hb V, W⟫_ℝ = ∫ t : ISet, m t * V t * W t ∂mu := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulMLp m hm hb V] with t ht
  rw [RCLike.inner_apply, conj_trivial, ht]; ring

lemma inner_mulMLp_symm (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (V W : L2Mu) :
    ⟪mulMLp m hm hb V, W⟫_ℝ = ⟪V, mulMLp m hm hb W⟫_ℝ := by
  rw [inner_mulMLp_eq, real_inner_comm, inner_mulMLp_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)

lemma inner_mulMLp_self_nonneg (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (V : L2Mu) :
    0 ≤ ⟪mulMLp m hm hb V, V⟫_ℝ := by
  rw [inner_mulMLp_eq]
  exact integral_nonneg fun t => by
    have : m t * V t * V t = m t * (V t) ^ 2 := by ring
    rw [this]; exact mul_nonneg (hb t).1 (sq_nonneg _)

lemma inner_mulMLp_self_le_mul (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6)
    (C : ℝ) (hC : ∀ t, m t ≤ C) (V : L2Mu) :
    ⟪mulMLp m hm hb V, V⟫_ℝ ≤ C * ‖V‖ ^ 2 := by
  rw [inner_mulMLp_eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hint1 : Integrable (fun t : ISet => m t * V t * V t) mu := by
    have h0 := (L2.integrable_inner (𝕜 := ℝ) (mulMLp m hm hb V) V)
    refine h0.congr ?_
    filter_upwards [coeFn_mulMLp m hm hb V] with t ht
    rw [RCLike.inner_apply, conj_trivial, ht]; ring
  have hint2 : Integrable (fun t : ISet => C * (V t * V t)) mu := by
    have h0 := (L2.integrable_inner (𝕜 := ℝ) V V).const_mul C
    refine h0.congr (Filter.Eventually.of_forall fun t => by
      change C * ⟪V t, V t⟫_ℝ = C * (V t * V t)
      rw [RCLike.inner_apply, conj_trivial])
  have hmono : (∫ t : ISet, m t * V t * V t ∂mu) ≤ ∫ t : ISet, C * (V t * V t) ∂mu := by
    refine integral_mono hint1 hint2 fun t => ?_
    have : m t * V t * V t = m t * (V t * V t) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hC t) (mul_self_nonneg (V t))
  rw [integral_const_mul] at hmono
  refine le_trans hmono (le_of_eq ?_)
  rw [integral_congr_ae (Filter.Eventually.of_forall fun t => by
    change V t * V t = ⟪V t, V t⟫_ℝ
    rw [RCLike.inner_apply, conj_trivial])]

lemma inner_mulMLp_mono {m₁ m₂ : ISet → ℝ} (hm₁ : Measurable m₁) (hb₁ : ∀ t, 0 ≤ m₁ t ∧ m₁ t ≤ 6)
    (hm₂ : Measurable m₂) (hb₂ : ∀ t, 0 ≤ m₂ t ∧ m₂ t ≤ 6) (hle : ∀ t, m₁ t ≤ m₂ t) (V : L2Mu) :
    ⟪mulMLp m₁ hm₁ hb₁ V, V⟫_ℝ ≤ ⟪mulMLp m₂ hm₂ hb₂ V, V⟫_ℝ := by
  rw [inner_mulMLp_eq, inner_mulMLp_eq]
  have hi (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6) :
      Integrable (fun t : ISet => m t * V t * V t) mu := by
    refine (L2.integrable_inner (𝕜 := ℝ) (mulMLp m hm hb V) V).congr ?_
    filter_upwards [coeFn_mulMLp m hm hb V] with t ht
    rw [RCLike.inner_apply, conj_trivial, ht]; ring
  refine integral_mono (hi m₁ hm₁ hb₁) (hi m₂ hm₂ hb₂) fun t => ?_
  have h1 : m₁ t * V t * V t = m₁ t * (V t) ^ 2 := by ring
  have h2 : m₂ t * V t * V t = m₂ t * (V t) ^ 2 := by ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right (hle t) (sq_nonneg _)

lemma inner_mulMLp_toLpC (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6)
    (f g : FieldT) :
    ⟪mulMLp m hm hb (toLpC f), toLpC g⟫_ℝ = ∫ t : ISet, m t * f t * g t ∂mu := by
  rw [inner_mulMLp_eq]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) mu f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) mu g] with t hf hg
  dsimp only [toLpC] at hf hg ⊢
  rw [hf, hg]

lemma inner_mulMLp_cauchy_sq (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ 6)
    (V W : L2Mu) :
    ⟪mulMLp m hm hb V, W⟫_ℝ ^ 2 ≤ ⟪mulMLp m hm hb V, V⟫_ℝ * ⟪mulMLp m hm hb W, W⟫_ℝ := by
  have hquad : ∀ s : ℝ, 0 ≤ ⟪mulMLp m hm hb V, V⟫_ℝ * (s * s) +
      (2 * ⟪mulMLp m hm hb V, W⟫_ℝ) * s + ⟪mulMLp m hm hb W, W⟫_ℝ := fun s => by
    have hnn := inner_mulMLp_self_nonneg m hm hb (s • V + W)
    rw [mulMLp_add, mulMLp_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, inner_mulMLp_symm m hm hb W V,
      real_inner_comm (mulMLp m hm hb V) W] at hnn
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  linarith

lemma pEnv_measurable : Measurable (fun t : ISet => pEnv t.val) :=
  continuous_pEnv.measurable

lemma pEnv_bdd (t : ISet) : 0 ≤ pEnv t.val ∧ pEnv t.val ≤ 6 :=
  ⟨(pEnv_props t).1, (pEnv_props t).2.1⟩

noncomputable abbrev mulPEnvLp (V : L2Mu) : L2Mu :=
  mulMLp (fun t : ISet => pEnv t.val) pEnv_measurable pEnv_bdd V

lemma mulPEnvLp_add (V₁ V₂ : L2Mu) : mulPEnvLp (V₁ + V₂) = mulPEnvLp V₁ + mulPEnvLp V₂ :=
  mulMLp_add _ pEnv_measurable pEnv_bdd V₁ V₂

lemma mulPEnvLp_smul (c : ℝ) (V : L2Mu) : mulPEnvLp (c • V) = c • mulPEnvLp V :=
  mulMLp_smul _ pEnv_measurable pEnv_bdd c V

lemma inner_mulPEnvLp_U_U (i j : ℕ) :
    ⟪mulPEnvLp (U_Lp i), U_Lp j⟫_ℝ = PEnv i j := by
  dsimp only [mulPEnvLp, U_Lp]
  rw [inner_mulMLp_toLpC]
  exact integral_pEnv_U_U i j

lemma inner_mulPEnvLp_le_3_cross (V W : L2Mu) (horth : ⟪V, W⟫_ℝ = 0) :
    |⟪mulPEnvLp V, W⟫_ℝ| ≤ 3 * ‖V‖ * ‖W‖ := by
  have hmem : MemLp (fun t : ISet => (pEnv t.val - 3) * V t) 2 mu := by
    have hmeas : AEStronglyMeasurable (fun t : ISet => (pEnv t.val - 3) * V t) mu :=
      (pEnv_measurable.sub measurable_const).aestronglyMeasurable.mul (Lp.aestronglyMeasurable V)
    refine ((Lp.memLp V).norm.const_mul 3).mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hp3 : |pEnv t.val - 3| ≤ 3 := by rw [abs_le]; constructor <;> linarith [(pEnv_bdd t).1, (pEnv_bdd t).2]
    exact mul_le_mul_of_nonneg_right hp3 (abs_nonneg _)
  let U : L2Mu := hmem.toLp (fun t => (pEnv t.val - 3) * V t)
  have hUeq : U = mulPEnvLp V - (3 : ℝ) • V := by
    refine Lp.ext ?_
    filter_upwards [hmem.coeFn_toLp, coeFn_mulMLp _ pEnv_measurable pEnv_bdd V,
      Lp.coeFn_sub (mulPEnvLp V) ((3 : ℝ) • V), Lp.coeFn_smul (3 : ℝ) V] with t h1 h2 h3 h4
    rw [h1, h3, Pi.sub_apply, h2, h4, Pi.smul_apply, smul_eq_mul]; ring
  have hnormU : ‖U‖ ≤ 3 * ‖V‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    have he : eLpNorm (fun t : ISet => (pEnv t.val - 3) * V t) 2 mu ≤ eLpNorm (fun t : ISet => (3 : ℝ) * V t) 2 mu := by
      refine eLpNorm_mono_ae hmem.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hp3 : |pEnv t.val - 3| ≤ 3 := by rw [abs_le]; constructor <;> linarith [(pEnv_bdd t).1, (pEnv_bdd t).2]
      exact mul_le_mul_of_nonneg_right hp3 (abs_nonneg _)
    have hsm : eLpNorm (fun t : ISet => (3 : ℝ) * V t) 2 mu = ENNReal.ofReal 3 * eLpNorm V 2 mu := by
      have hfun : (fun t : ISet => (3 : ℝ) * V t) = (3 : ℝ) • (V : ISet → ℝ) := rfl
      rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 3)]
    have hne : ENNReal.ofReal 3 * eLpNorm V 2 mu ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top V)
    have htr := ENNReal.toReal_mono hne (hsm ▸ he)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at htr
    exact htr
  have hinner : ⟪mulPEnvLp V, W⟫_ℝ = ⟪U, W⟫_ℝ := by
    rw [hUeq, inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero]
  rw [hinner]
  exact le_trans (abs_real_inner_le_norm U W) (mul_le_mul_of_nonneg_right hnormU (norm_nonneg W))

/-! ### Section 3: Weighted High Space XHigh and Coercivity -/

abbrev XHigh := lp (fun _ : ℕ => ℝ) 2

lemma xhigh_norm_sq (a : XHigh) : ‖a‖ ^ 2 = ∑' n : ℕ, (a n) ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp a
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2, Real.rpow_two] at h
  rw [h]
  refine tsum_congr fun n => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

lemma xhigh_summable_sq (a : XHigh) : Summable (fun n : ℕ => (a n) ^ 2) := by
  have h : Memℓp (a : ℕ → ℝ) 2 := a.property
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at h
  refine h.congr fun n => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

lemma xhigh_inner_eq (a b : XHigh) : ⟪a, b⟫_ℝ = ∑' n : ℕ, a n * b n := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp [RCLike.inner_apply, mul_comm]

lemma memXHigh_of_summable_sq {f : ℕ → ℝ} (hf : Summable (fun n => (f n) ^ 2)) :
    Memℓp (E := fun _ : ℕ => ℝ) f 2 := by
  refine memℓp_gen (p := 2) ?_
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2]
  refine hf.congr fun n => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma embedHigh_seq_mem (a : XHigh) :
    Memℓp (E := fun _ : ℕ => ℝ)
      (fun k : ℕ => if k < 3 then 0 else a (k - 3) / Real.sqrt ((k : ℝ) + 1)) 2 := by
  refine memXHigh_of_summable_sq ?_
  have hsh : Summable (fun k : ℕ => if k < 3 then (0 : ℝ) else (a (k - 3)) ^ 2) :=
    (summable_nat_add_iff 3).mp (by
      refine (xhigh_summable_sq a).congr fun n => ?_
      rw [ite_eq_right (by omega : ¬ (n + 3 < 3)), show n + 3 - 3 = n by omega])
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) hsh
  by_cases hk : k < 3
  · rw [ite_eq_left hk, ite_eq_left hk]; norm_num
  · rw [ite_eq_right hk, ite_eq_right hk, div_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    exact div_le_self (sq_nonneg _) (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)

noncomputable def embedHigh (a : XHigh) : L2H :=
  hBasis.repr.symm ⟨fun k => if k < 3 then 0 else a (k - 3) / Real.sqrt ((k : ℝ) + 1),
    embedHigh_seq_mem a⟩

lemma hBasis_repr_embedHigh (a : XHigh) (k : ℕ) :
    hBasis.repr (embedHigh a) k = if k < 3 then 0 else a (k - 3) / Real.sqrt ((k : ℝ) + 1) := by
  dsimp only [embedHigh]
  rw [LinearIsometryEquiv.apply_symm_apply]

lemma embedHigh_add (a b : XHigh) : embedHigh (a + b) = embedHigh a + embedHigh b := by
  apply hBasis.repr.injective
  ext k
  rw [map_add, lp.coeFn_add, Pi.add_apply, hBasis_repr_embedHigh, hBasis_repr_embedHigh, hBasis_repr_embedHigh]
  by_cases hk : k < 3
  · simp [hk]
  · simp only [hk, ↓reduceIte, lp.coeFn_add, Pi.add_apply, add_div]

lemma embedHigh_sub (a b : XHigh) : embedHigh (a - b) = embedHigh a - embedHigh b := by
  apply hBasis.repr.injective
  ext k
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hBasis_repr_embedHigh, hBasis_repr_embedHigh, hBasis_repr_embedHigh]
  by_cases hk : k < 3
  · simp [hk]
  · simp only [hk, ↓reduceIte, lp.coeFn_sub, Pi.sub_apply, sub_div]

lemma embedHigh_smul (c : ℝ) (a : XHigh) : embedHigh (c • a) = c • embedHigh a := by
  apply hBasis.repr.injective
  ext k
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hBasis_repr_embedHigh, hBasis_repr_embedHigh]
  by_cases hk : k < 3
  · simp [hk]
  · simp only [hk, ↓reduceIte, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

lemma embedHigh_zero : embedHigh 0 = 0 := by
  have h := embedHigh_smul 0 0; simpa using h

lemma norm_embedHigh_sq (a : XHigh) :
    ‖(embedHigh a).val‖ ^ 2 = ∑' n : ℕ, (a n) ^ 2 / ((n : ℝ) + 4) := by
  have h1 : ‖(embedHigh a).val‖ = ‖hBasis.repr (embedHigh a)‖ := by
    change ‖embedHigh a‖ = _
    exact (LinearIsometryEquiv.norm_map hBasis.repr (embedHigh a)).symm
  rw [h1, xhigh_norm_sq]
  have hsum : Summable (fun k : ℕ => (hBasis.repr (embedHigh a) k) ^ 2) :=
    xhigh_summable_sq (hBasis.repr (embedHigh a))
  rw [← hsum.sum_add_tsum_nat_add 3]
  have hlo : ∑ k ∈ Finset.range 3, (hBasis.repr (embedHigh a) k) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hBasis_repr_embedHigh, ite_eq_left (Finset.mem_range.mp hk)]; ring
  rw [hlo, zero_add]
  refine tsum_congr fun n => ?_
  rw [hBasis_repr_embedHigh, ite_eq_right (by omega : ¬ (n + 3 < 3)),
    show n + 3 - 3 = n by omega, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) + 1)]
  push_cast; ring

lemma inner_U_embedHigh (a : XHigh) (k : ℕ) :
    ⟪U_Lp k, (embedHigh a).val⟫_ℝ = if k < 3 then 0 else a (k - 3) / Real.sqrt ((k : ℝ) + 1) := by
  rw [← hBasis_repr_apply, hBasis_repr_embedHigh]

lemma inner_HSpace_eq_tsum (x y : L2H) :
    ⟪x.val, y.val⟫_ℝ = ∑' k : ℕ, hBasis.repr x k * hBasis.repr y k := by
  have h : ⟪x.val, y.val⟫_ℝ = ⟪x, y⟫_ℝ := rfl
  rw [h, ← LinearIsometryEquiv.inner_map_map hBasis.repr x y, xhigh_inner_eq]

lemma norm_embedHigh_sq_le (a : XHigh) : ‖(embedHigh a).val‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖a‖ ^ 2 := by
  rw [norm_embedHigh_sq, xhigh_norm_sq, ← tsum_mul_left]
  have hs1 : Summable (fun n : ℕ => (a n) ^ 2 / ((n : ℝ) + 4)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) ((xhigh_summable_sq a).mul_left (1 / 4))
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc (a n) ^ 2 / ((n : ℝ) + 4) ≤ (a n) ^ 2 / 4 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h4
      _ = (1 / 4 : ℝ) * (a n) ^ 2 := by ring
  refine Summable.tsum_le_tsum (fun n => ?_) hs1 ((xhigh_summable_sq a).mul_left (1 / 4))
  have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc (a n) ^ 2 / ((n : ℝ) + 4) ≤ (a n) ^ 2 / 4 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h4
    _ = (1 / 4 : ℝ) * (a n) ^ 2 := by ring

noncomputable def blockVec (a : XHigh) : Fin 45 → ℝ :=
  fun i => a i.val / Real.sqrt ((i.val : ℝ) + 4)

private lemma tailX_mem (a : XHigh) :
    Memℓp (E := fun _ : ℕ => ℝ) (fun n : ℕ => if n < 45 then 0 else a n) 2 := by
  refine memXHigh_of_summable_sq ?_
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (xhigh_summable_sq a)
  by_cases hn : n < 45
  · rw [ite_eq_left hn]; simp [sq_nonneg]
  · rw [ite_eq_right hn]

noncomputable def tailX (a : XHigh) : XHigh :=
  ⟨fun n => if n < 45 then 0 else a n, tailX_mem a⟩

private lemma headX_mem (a : XHigh) :
    Memℓp (E := fun _ : ℕ => ℝ) (fun n : ℕ => if n < 45 then a n else 0) 2 := by
  refine memXHigh_of_summable_sq ?_
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (xhigh_summable_sq a)
  by_cases hn : n < 45
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn]; simp [sq_nonneg]

noncomputable def headX (a : XHigh) : XHigh :=
  ⟨fun n => if n < 45 then a n else 0, headX_mem a⟩

lemma headX_add_tailX (a : XHigh) : headX a + tailX a = a := by
  ext n
  change (if n < 45 then a n else 0) + (if n < 45 then 0 else a n) = a n
  split_ifs <;> ring

lemma norm_sq_headX_add_tailX (a : XHigh) :
    ‖a‖ ^ 2 = (∑ i : Fin 45, ((i.val : ℝ) + 4) * (blockVec a i) ^ 2) + ‖tailX a‖ ^ 2 := by
  rw [xhigh_norm_sq, xhigh_norm_sq]
  have hs := xhigh_summable_sq a
  rw [← hs.sum_add_tsum_nat_add 45]
  apply congrArg₂ (· + ·)
  · dsimp only [blockVec]
    rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) + 4) * (a k / Real.sqrt ((k : ℝ) + 4)) ^ 2) 45]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 4)]
    have hpos : ((k : ℝ) + 4) ≠ 0 := by positivity
    field_simp [hpos]
  · have hst := xhigh_summable_sq (tailX a)
    rw [← hst.sum_add_tsum_nat_add 45]
    have hz : ∑ k ∈ Finset.range 45, (tailX a k) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      change (if k < 45 then (0 : ℝ) else a k) ^ 2 = 0
      rw [ite_eq_left (Finset.mem_range.mp hk)]; ring
    rw [hz, zero_add]
    refine tsum_congr fun n => ?_
    change (a (n + 45)) ^ 2 = (if n + 45 < 45 then (0 : ℝ) else a (n + 45)) ^ 2
    rw [ite_eq_right (by omega : ¬ (n + 45 < 45))]

lemma norm_embedHigh_tailX_sq (a : XHigh) :
    49 * ‖(embedHigh (tailX a)).val‖ ^ 2 ≤ ‖tailX a‖ ^ 2 := by
  rw [norm_embedHigh_sq, xhigh_norm_sq, ← tsum_mul_left]
  have hs1 : Summable (fun n : ℕ => (tailX a n) ^ 2 / ((n : ℝ) + 4)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (xhigh_summable_sq (tailX a))
    exact div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine Summable.tsum_le_tsum (fun n => ?_) (hs1.mul_left 49) (xhigh_summable_sq (tailX a))
  by_cases hn : n < 45
  · have h0 : tailX a n = 0 := if_pos hn
    rw [h0]; simp
  · have h49 : (49 : ℝ) ≤ (n : ℝ) + 4 := by
      have : (45 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (not_lt.mp hn)
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [sq_nonneg (tailX a n)]

noncomputable def blockField (z : Fin 45 → ℝ) : FieldT :=
  ∑ i : Fin 45, z i • UField (i.val + 3)

noncomputable def blockField1 (z : Fin 45 → ℝ) : FieldT :=
  ∑ i : Fin 45, (if i.val < 21 then z i else 0) • UField (i.val + 3)

noncomputable def blockField2 (z : Fin 45 → ℝ) : FieldT :=
  ∑ i : Fin 45, (if 21 ≤ i.val then z i else 0) • UField (i.val + 3)

lemma blockField_eq_add (z : Fin 45 → ℝ) :
    blockField z = blockField1 z + blockField2 z := by
  ext t
  dsimp only [blockField, blockField1, blockField2]
  simp only [ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < 21
  · rw [ite_eq_left h, ite_eq_right (by omega : ¬ (21 ≤ i.val))]; ring
  · rw [ite_eq_right h, ite_eq_left (by omega : 21 ≤ i.val)]; ring

lemma toLpC_blockField (z : Fin 45 → ℝ) :
    toLpC (blockField z) = ∑ i : Fin 45, z i • U_Lp (i.val + 3) := by
  dsimp only [blockField, toLpC, U_Lp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => map_smul (ContinuousMap.toLp 2 mu ℝ) _ _

lemma toLpC_blockField1 (z : Fin 45 → ℝ) :
    toLpC (blockField1 z) = ∑ i : Fin 45, (if i.val < 21 then z i else 0) • U_Lp (i.val + 3) := by
  dsimp only [blockField1, toLpC, U_Lp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => map_smul (ContinuousMap.toLp 2 mu ℝ) _ _

lemma toLpC_blockField2 (z : Fin 45 → ℝ) :
    toLpC (blockField2 z) = ∑ i : Fin 45, (if 21 ≤ i.val then z i else 0) • U_Lp (i.val + 3) := by
  dsimp only [blockField2, toLpC, U_Lp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => map_smul (ContinuousMap.toLp 2 mu ℝ) _ _

lemma embedHigh_headX (a : XHigh) :
    (embedHigh (headX a)).val = toLpC (blockField (blockVec a)) := by
  have hH : embedHigh (headX a) = toH (blockField (blockVec a)) := by
    apply hBasis.repr.injective
    ext k
    rw [hBasis_repr_embedHigh, hBasis_repr_apply]
    change (if k < 3 then 0 else (if k - 3 < 45 then a (k - 3) else 0) / Real.sqrt ((k : ℝ) + 1)) =
      ⟪U_Lp k, toLpC (blockField (blockVec a))⟫_ℝ
    rw [toLpC_blockField, inner_sum]
    simp_rw [inner_smul_right]
    have horth (i : Fin 45) : ⟪U_Lp k, U_Lp (i.val + 3)⟫_ℝ = if k = i.val + 3 then 1 else 0 :=
      (orthonormal_iff_ite.mp orthonormal_U_Lp) k (i.val + 3)
    simp_rw [horth]
    by_cases hk : k < 3
    · rw [ite_eq_left hk]
      symm; refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (by omega : k ≠ i.val + 3), mul_zero]
    · rw [ite_eq_right hk]
      by_cases hk2 : k - 3 < 45
      · rw [ite_eq_left hk2]
        let idx : Fin 45 := ⟨k - 3, hk2⟩
        rw [Finset.sum_eq_single idx]
        · have heq : k = idx.val + 3 := by dsimp only [idx]; omega
          rw [ite_eq_left heq, mul_one]
          dsimp only [blockVec, idx]
          have hcast : ((k - 3 : ℕ) : ℝ) + 4 = (k : ℝ) + 1 := by
            have : k - 3 + 4 = k + 1 := by omega
            exact_mod_cast this
          rw [hcast]
        · intro i _ hne
          have hne' : k ≠ i.val + 3 := by
            intro he; apply hne; ext; dsimp only [idx]; omega
          rw [ite_eq_right hne', mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ idx) hnot
      · rw [ite_eq_right hk2, zero_div]
        symm; refine Finset.sum_eq_zero fun i _ => ?_
        rw [ite_eq_right (by omega : k ≠ i.val + 3), mul_zero]
  exact congrArg Subtype.val hH

lemma embedHigh_split (a : XHigh) :
    (embedHigh a).val = toLpC (blockField (blockVec a)) + (embedHigh (tailX a)).val := by
  have h1 : embedHigh a = embedHigh (headX a) + embedHigh (tailX a) := by
    rw [← embedHigh_add, headX_add_tailX]
  rw [h1, Submodule.coe_add, embedHigh_headX]

lemma inner_blockField_tailX (z : Fin 45 → ℝ) (a : XHigh) :
    ⟪toLpC (blockField z), (embedHigh (tailX a)).val⟫_ℝ = 0 := by
  rw [toLpC_blockField, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_smul_left, inner_U_embedHigh, ite_eq_right (by omega : ¬ (i.val + 3 < 3))]
  have h0 : tailX a (i.val + 3 - 3) = 0 := by
    change (if i.val + 3 - 3 < 45 then (0 : ℝ) else a (i.val + 3 - 3)) = 0
    rw [ite_eq_left (by omega)]
  rw [h0, zero_div, mul_zero]

lemma inner_blockField2_tailX (z : Fin 45 → ℝ) (a : XHigh) :
    ⟪toLpC (blockField2 z), (embedHigh (tailX a)).val⟫_ℝ = 0 := by
  rw [toLpC_blockField2, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_smul_left, inner_U_embedHigh, ite_eq_right (by omega : ¬ (i.val + 3 < 3))]
  have h0 : tailX a (i.val + 3 - 3) = 0 := by
    change (if i.val + 3 - 3 < 45 then (0 : ℝ) else a (i.val + 3 - 3)) = 0
    rw [ite_eq_left (by omega)]
  rw [h0, zero_div, mul_zero]

lemma norm_toLpC_blockField_sq (z : Fin 45 → ℝ) :
    ‖toLpC (blockField z)‖ ^ 2 = ∑ i : Fin 45, (z i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, toLpC_blockField, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_sum]
  simp_rw [inner_smul_right]
  have horth (j : Fin 45) : ⟪U_Lp (i.val + 3), U_Lp (j.val + 3)⟫_ℝ = if i = j then 1 else 0 := by
    rw [(orthonormal_iff_ite.mp orthonormal_U_Lp) (i.val + 3) (j.val + 3)]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val + 3 ≠ j.val + 3 := fun he => h (Fin.ext (by omega))
      rw [ite_eq_right h, ite_eq_right hne]
  simp_rw [horth]
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hji; rw [ite_eq_right (Ne.symm hji), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

lemma norm_toLpC_blockField2_sq (z : Fin 45 → ℝ) :
    ‖toLpC (blockField2 z)‖ ^ 2 = ∑ i : Fin 45, (if 21 ≤ i.val then (z i) ^ 2 else 0) := by
  have h : blockField2 z = blockField (fun i => if 21 ≤ i.val then z i else 0) := rfl
  rw [h, norm_toLpC_blockField_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma inner_mulPEnvLp_U_tailX (l : ℕ) (hl : l ≤ 23) (a : XHigh) :
    ⟪mulPEnvLp (U_Lp l), (embedHigh (tailX a)).val⟫_ℝ = 0 := by
  have hmem : mulPEnvLp (U_Lp l) ∈ L2H := by
    have hcont : Continuous (fun t : ISet => pEnv t.val * UFun l t) :=
      continuous_pEnv.mul (continuous_U l)
    let f : FieldT := ⟨fun t => pEnv t.val * UFun l t, hcont⟩
    have heq : mulPEnvLp (U_Lp l) = toLpC f := by
      refine Lp.ext ?_
      filter_upwards [coeFn_mulMLp _ pEnv_measurable pEnv_bdd (U_Lp l),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) mu (UField l),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) mu f] with t h1 h2 h3
      dsimp only [mulPEnvLp, U_Lp, toLpC] at h1 h2 h3 ⊢
      rw [h1, h2, h3]; rfl
    rw [heq]; exact toLpC_mem_HSpace f
  have hts := inner_HSpace_eq_tsum ⟨mulPEnvLp (U_Lp l), hmem⟩ (embedHigh (tailX a))
  change ⟪(⟨mulPEnvLp (U_Lp l), hmem⟩ : L2H).val, (embedHigh (tailX a)).val⟫_ℝ = 0
  rw [hts]
  have hzero : (fun k : ℕ => hBasis.repr ⟨mulPEnvLp (U_Lp l), hmem⟩ k * hBasis.repr (embedHigh (tailX a)) k) = fun _ => 0 := by
    ext k
    rw [hBasis_repr_apply, hBasis_repr_embedHigh]
    by_cases hk : k < 48
    · by_cases hk3 : k < 3
      · rw [ite_eq_left hk3, mul_zero]
      · rw [ite_eq_right hk3]
        have h0 : tailX a (k - 3) = 0 := by
          change (if k - 3 < 45 then (0 : ℝ) else a (k - 3)) = 0
          rw [ite_eq_left (by omega)]
        rw [h0, zero_div, mul_zero]
    · rw [real_inner_comm, inner_mulPEnvLp_U_U, PEnv_eq_zero_of_gap (by omega : 25 ≤ l - k + (k - l)), zero_mul]
  rw [hzero, tsum_zero]

lemma inner_mulPEnvLp_blockField1_tailX (z : Fin 45 → ℝ) (a : XHigh) :
    ⟪mulPEnvLp (toLpC (blockField1 z)), (embedHigh (tailX a)).val⟫_ℝ = 0 := by
  rw [toLpC_blockField1]
  have hlin : ∀ s : Finset (Fin 45),
      mulPEnvLp (∑ i ∈ s, (if i.val < 21 then z i else 0) • U_Lp (i.val + 3)) =
      ∑ i ∈ s, (if i.val < 21 then z i else 0) • mulPEnvLp (U_Lp (i.val + 3)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mulPEnvLp, mulMLp_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        mulPEnvLp_add, mulPEnvLp_smul, ih]
  rw [hlin, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i.val < 21
  · rw [inner_smul_left, inner_mulPEnvLp_U_tailX (i.val + 3) (by omega) a, mul_zero]
  · rw [ite_eq_right hi, zero_smul, inner_zero_left]

lemma inner_mulPEnvLp_blockField (z : Fin 45 → ℝ) :
    ⟪mulPEnvLp (toLpC (blockField z)), toLpC (blockField z)⟫_ℝ =
      ∑ i : Fin 45, ∑ j : Fin 45, z i * PEnv (i.val + 3) (j.val + 3) * z j := by
  rw [toLpC_blockField]
  have hlin : ∀ s : Finset (Fin 45),
      mulPEnvLp (∑ i ∈ s, z i • U_Lp (i.val + 3)) =
      ∑ i ∈ s, z i • mulPEnvLp (U_Lp (i.val + 3)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mulPEnvLp, mulMLp_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, mulPEnvLp_add, mulPEnvLp_smul, ih]
  rw [hlin, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, inner_mulPEnvLp_U_U]
  simp only [conj_trivial]; ring

set_option maxRecDepth 4000 in
lemma high_quad_coercive_pEnv (a : XHigh) :
    (3 / 20 : ℝ) * ‖(embedHigh a).val‖ ^ 2 ≤ ‖a‖ ^ 2 - ⟪mulPEnvLp (embedHigh a).val, (embedHigh a).val⟫_ℝ := by
  set z := blockVec a
  set uB := toLpC (blockField z)
  set uB1 := toLpC (blockField1 z)
  set uB2 := toLpC (blockField2 z)
  set uT := (embedHigh (tailX a)).val
  have hsplit : (embedHigh a).val = uB + uT := embedHigh_split a
  have hBsplit : uB = uB1 + uB2 := by
    dsimp only [uB, uB1, uB2]; rw [blockField_eq_add, toLpC_add]
  have hnorm_a : ‖(embedHigh a).val‖ ^ 2 = (∑ i : Fin 45, (z i) ^ 2) + ‖uT‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, inner_blockField_tailX, norm_toLpC_blockField_sq]; ring
  have hquad_p : ⟪mulPEnvLp (embedHigh a).val, (embedHigh a).val⟫_ℝ =
      ⟪mulPEnvLp uB, uB⟫_ℝ + 2 * ⟪mulPEnvLp uB2, uT⟫_ℝ + ⟪mulPEnvLp uT, uT⟫_ℝ := by
    rw [hsplit, mulPEnvLp_add, inner_add_left, inner_add_right, inner_add_right]
    have hsym : ⟪mulPEnvLp uT, uB⟫_ℝ = ⟪mulPEnvLp uB, uT⟫_ℝ := by
      rw [inner_mulMLp_symm, real_inner_comm]
    have hcross : ⟪mulPEnvLp uB, uT⟫_ℝ = ⟪mulPEnvLp uB2, uT⟫_ℝ := by
      rw [hBsplit, mulPEnvLp_add, inner_add_left, inner_mulPEnvLp_blockField1_tailX, zero_add]
    linarith
  have hcross_le : 2 * ⟪mulPEnvLp uB2, uT⟫_ℝ ≤ (180 / 857 : ℝ) * ‖uB2‖ ^ 2 + (857 / 20 : ℝ) * ‖uT‖ ^ 2 := by
    have h1 := inner_mulPEnvLp_le_3_cross uB2 uT (inner_blockField2_tailX z a)
    have h2 : 2 * ⟪mulPEnvLp uB2, uT⟫_ℝ ≤ 6 * ‖uB2‖ * ‖uT‖ := by linarith [(abs_le.mp h1).2]
    have hsq : 0 ≤ (60 * ‖uB2‖ - 857 * ‖uT‖) ^ 2 / (20 * 857) := by positivity
    linarith
  have htail_p : ⟪mulPEnvLp uT, uT⟫_ℝ ≤ 6 * ‖uT‖ ^ 2 :=
    inner_mulMLp_self_le_mul _ pEnv_measurable pEnv_bdd 6 (fun t => (pEnv_bdd t).2) uT
  have htail_e : (49 : ℝ) * ‖uT‖ ^ 2 ≤ ‖tailX a‖ ^ 2 := norm_embedHigh_tailX_sq a
  have hblock_nn : 0 ≤ ∑ i : Fin 45, ∑ j : Fin 45,
      z i * ((if i = j then (i.val : ℝ) + 4 - 3 / 20 - (if 21 ≤ i.val then 180 / 857 else 0) else 0) -
        PEnv (i.val + 3) (j.val + 3)) * z j := by
    by_cases hz0 : z = 0
    · rw [hz0]; simp
    · have hpos := Conjectures.Tfc.Q4HighBlockFinitePositive z hz0
      refine le_of_lt ?_
      convert hpos using 2 with i _
      refine Finset.sum_congr rfl fun j _ => ?_
      have hP : PEnv (i.val + 3) (j.val + 3) =
          fEnv (i.val - j.val + (j.val - i.val)) - fEnv (i.val + j.val + 8) := by
        dsimp only [PEnv]
        congr 1
        · congr 1; omega
        · congr 1; omega
      rw [hP]; rfl
  have hdiag_expand : (∑ i : Fin 45, ∑ j : Fin 45,
      z i * ((if i = j then (i.val : ℝ) + 4 - 3 / 20 - (if 21 ≤ i.val then 180 / 857 else 0) else 0) -
        PEnv (i.val + 3) (j.val + 3)) * z j) =
      (∑ i : Fin 45, ((i.val : ℝ) + 4) * (z i) ^ 2) - (3 / 20 : ℝ) * (∑ i : Fin 45, (z i) ^ 2) -
      (180 / 857 : ℝ) * ‖uB2‖ ^ 2 - ⟪mulPEnvLp uB, uB⟫_ℝ := by
    rw [inner_mulPEnvLp_blockField, norm_toLpC_blockField2_sq]
    have hsplit_s : (∑ i : Fin 45, ∑ j : Fin 45,
        z i * ((if i = j then (i.val : ℝ) + 4 - 3 / 20 - (if 21 ≤ i.val then 180 / 857 else 0) else 0) -
          PEnv (i.val + 3) (j.val + 3)) * z j) =
        (∑ i : Fin 45, ∑ j : Fin 45,
          z i * (if i = j then (i.val : ℝ) + 4 - 3 / 20 - (if 21 ≤ i.val then 180 / 857 else 0) else 0) * z j) -
        (∑ i : Fin 45, ∑ j : Fin 45, z i * PEnv (i.val + 3) (j.val + 3) * z j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit_s]
    have hdiag : (∑ i : Fin 45, ∑ j : Fin 45,
        z i * (if i = j then (i.val : ℝ) + 4 - 3 / 20 - (if 21 ≤ i.val then 180 / 857 else 0) else 0) * z j) =
        ∑ i : Fin 45, (((i.val : ℝ) + 4) * (z i) ^ 2 - (3 / 20 : ℝ) * (z i) ^ 2 -
          (180 / 857 : ℝ) * (if 21 ≤ i.val then (z i) ^ 2 else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        by_cases h21 : 21 ≤ i.val <;> simp [h21] <;> ring
      · intro j _ hji; rw [ite_eq_right (Ne.symm hji)]; ring
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hdiag, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hnorm_tot := norm_sq_headX_add_tailX a
  linarith

lemma high_quad_coercive (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val)
    (a : XHigh) :
    (3 / 20 : ℝ) * ‖(embedHigh a).val‖ ^ 2 ≤
      ‖a‖ ^ 2 - ⟪mulMLp m hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩) (embedHigh a).val, (embedHigh a).val⟫_ℝ := by
  have hmono := inner_mulMLp_mono hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩)
    pEnv_measurable pEnv_bdd (fun t => (hb t).2) (embedHigh a).val
  have hp := high_quad_coercive_pEnv a
  dsimp only [mulPEnvLp] at hp
  linarith

lemma high_quad_energy (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val)
    (a : XHigh) :
    (1 / 41 : ℝ) * ‖a‖ ^ 2 ≤
      ‖a‖ ^ 2 - ⟪mulMLp m hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩) (embedHigh a).val, (embedHigh a).val⟫_ℝ := by
  have hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6 := fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩
  have h1 := high_quad_coercive m hm hb a
  have h2 := inner_mulMLp_self_le_mul m hm hb6 6 (fun t => (hb6 t).2) (embedHigh a).val
  linarith

lemma high_quad_weighted (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val)
    (a : XHigh) :
    (∑' n : ℕ, ((123 + 20 * ((n : ℝ) + 4)) / (1640 * ((n : ℝ) + 4))) * (a n) ^ 2) ≤
      ‖a‖ ^ 2 - ⟪mulMLp m hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩) (embedHigh a).val, (embedHigh a).val⟫_ℝ := by
  have h1 := high_quad_coercive m hm hb a
  have h2 := high_quad_energy m hm hb a
  have hs1 : Summable (fun n : ℕ => (3 / 40 : ℝ) * ((a n) ^ 2 / ((n : ℝ) + 4))) := by
    refine (Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (xhigh_summable_sq a)).mul_left (3 / 40)
    exact div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs2 : Summable (fun n : ℕ => (1 / 82 : ℝ) * (a n) ^ 2) := (xhigh_summable_sq a).mul_left (1 / 82)
  have hsum : (∑' n : ℕ, ((123 + 20 * ((n : ℝ) + 4)) / (1640 * ((n : ℝ) + 4))) * (a n) ^ 2) =
      (3 / 40 : ℝ) * ‖(embedHigh a).val‖ ^ 2 + (1 / 82 : ℝ) * ‖a‖ ^ 2 := by
    rw [norm_embedHigh_sq, xhigh_norm_sq, ← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2]
    refine tsum_congr fun n => ?_
    have hpos : ((n : ℝ) + 4) ≠ 0 := by positivity
    field_simp [hpos]; ring
  rw [hsum]; linarith

/-! ### Section 4: Self-Adjoint High Operator KOp, Neumann/Banach Inverse, and Schur Matrix DMat -/

private lemma KOp_seq_mem (m : ISet → ℝ) (hm : Measurable m) (hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (V : L2Mu) :
    Memℓp (E := fun _ : ℕ => ℝ)
      (fun n : ℕ => ⟪U_Lp (n + 3), mulMLp m hm hb6 V⟫_ℝ / Real.sqrt ((n : ℝ) + 4)) 2 := by
  refine memXHigh_of_summable_sq ?_
  have hbes : Summable (fun k : ℕ => ‖⟪U_Lp k, mulMLp m hm hb6 V⟫_ℝ‖ ^ 2) :=
    orthonormal_U_Lp.inner_products_summable (mulMLp m hm hb6 V)
  have hsh : Summable (fun n : ℕ => ‖⟪U_Lp (n + 3), mulMLp m hm hb6 V⟫_ℝ‖ ^ 2) :=
    (summable_nat_add_iff 3).mpr hbes
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hsh
  rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4), Real.norm_eq_abs, sq_abs]
  exact div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])

noncomputable def projHighM (m : ISet → ℝ) (hm : Measurable m) (hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6)
    (V : L2Mu) : XHigh :=
  ⟨fun n => ⟪U_Lp (n + 3), mulMLp m hm hb6 V⟫_ℝ / Real.sqrt ((n : ℝ) + 4), KOp_seq_mem m hm hb6 V⟩

lemma inner_projHighM (m : ISet → ℝ) (hm : Measurable m) (hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6)
    (V : L2Mu) (b : XHigh) :
    ⟪projHighM m hm hb6 V, b⟫_ℝ = ⟪mulMLp m hm hb6 V, (embedHigh b).val⟫_ℝ := by
  have hsum_H : HasSum (fun k : ℕ => hBasis.repr (embedHigh b) k • hBasis k) (embedHigh b) :=
    hBasis.hasSum_repr (embedHigh b)
  let L : L2H →L[ℝ] ℝ := (innerSL ℝ (mulMLp m hm hb6 V)).comp L2H.subtypeL
  have hsum_R : HasSum (fun k : ℕ => L (hBasis.repr (embedHigh b) k • hBasis k)) (L (embedHigh b)) :=
    hsum_H.map L.toAddMonoidHom L.continuous
  have hterm_eq : (fun k : ℕ => L (hBasis.repr (embedHigh b) k • hBasis k)) =
      fun k => ⟪U_Lp k, mulMLp m hm hb6 V⟫_ℝ * hBasis.repr (embedHigh b) k := by
    ext k
    dsimp only [L]
    rw [ContinuousLinearMap.comp_apply, map_smul, map_smul, smul_eq_mul,
      innerSL_apply_apply, hBasis_apply]
    change hBasis.repr (embedHigh b) k * ⟪mulMLp m hm hb6 V, U_Lp k⟫_ℝ =
      ⟪U_Lp k, mulMLp m hm hb6 V⟫_ℝ * hBasis.repr (embedHigh b) k
    rw [real_inner_comm (mulMLp m hm hb6 V), mul_comm]
  rw [hterm_eq] at hsum_R
  have hLval : L (embedHigh b) = ⟪mulMLp m hm hb6 V, (embedHigh b).val⟫_ℝ := rfl
  rw [← hLval, ← hsum_R.tsum_eq, xhigh_inner_eq, ← hsum_R.summable.sum_add_tsum_nat_add 3]
  have hlo : ∑ k ∈ Finset.range 3, ⟪U_Lp k, mulMLp m hm hb6 V⟫_ℝ * hBasis.repr (embedHigh b) k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hBasis_repr_embedHigh, ite_eq_left (Finset.mem_range.mp hk), mul_zero]
  rw [hlo, zero_add]
  refine tsum_congr fun n => ?_
  rw [hBasis_repr_embedHigh, ite_eq_right (by omega : ¬ (n + 3 < 3)), show n + 3 - 3 = n by omega]
  change (⟪U_Lp (n + 3), mulMLp m hm hb6 V⟫_ℝ / Real.sqrt ((n : ℝ) + 4)) * b n =
    ⟪U_Lp (n + 3), mulMLp m hm hb6 V⟫_ℝ * (b n / Real.sqrt (((n + 3 : ℕ) : ℝ) + 1))
  have hcast : (((n + 3 : ℕ) : ℝ) + 1) = (n : ℝ) + 4 := by push_cast; ring
  rw [hcast]; ring

noncomputable def KOp (m : ISet → ℝ) (hm : Measurable m) (hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6)
    (a : XHigh) : XHigh :=
  projHighM m hm hb6 (embedHigh a).val

lemma inner_KOp (m : ISet → ℝ) (hm : Measurable m) (hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (a b : XHigh) :
    ⟪KOp m hm hb6 a, b⟫_ℝ = ⟪mulMLp m hm hb6 (embedHigh a).val, (embedHigh b).val⟫_ℝ :=
  inner_projHighM m hm hb6 (embedHigh a).val b

lemma KOp_add (m : ISet → ℝ) (hm : Measurable m) (hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (a b : XHigh) :
    KOp m hm hb6 (a + b) = KOp m hm hb6 a + KOp m hm hb6 b := by
  ext n
  dsimp only [KOp, projHighM]
  change ⟪U_Lp (n + 3), mulMLp m hm hb6 (embedHigh (a + b)).val⟫_ℝ / Real.sqrt ((n : ℝ) + 4) =
    ⟪U_Lp (n + 3), mulMLp m hm hb6 (embedHigh a).val⟫_ℝ / Real.sqrt ((n : ℝ) + 4) +
    ⟪U_Lp (n + 3), mulMLp m hm hb6 (embedHigh b).val⟫_ℝ / Real.sqrt ((n : ℝ) + 4)
  rw [embedHigh_add, Submodule.coe_add, mulMLp_add, inner_add_right, add_div]

lemma KOp_sub (m : ISet → ℝ) (hm : Measurable m) (hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (a b : XHigh) :
    KOp m hm hb6 (a - b) = KOp m hm hb6 a - KOp m hm hb6 b := by
  ext n
  dsimp only [KOp, projHighM]
  change ⟪U_Lp (n + 3), mulMLp m hm hb6 (embedHigh (a - b)).val⟫_ℝ / Real.sqrt ((n : ℝ) + 4) =
    ⟪U_Lp (n + 3), mulMLp m hm hb6 (embedHigh a).val⟫_ℝ / Real.sqrt ((n : ℝ) + 4) -
    ⟪U_Lp (n + 3), mulMLp m hm hb6 (embedHigh b).val⟫_ℝ / Real.sqrt ((n : ℝ) + 4)
  rw [embedHigh_sub, Submodule.coe_sub, mulMLp_sub, inner_sub_right, sub_div]

lemma KOp_smul (m : ISet → ℝ) (hm : Measurable m) (hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (c : ℝ) (a : XHigh) :
    KOp m hm hb6 (c • a) = c • KOp m hm hb6 a := by
  ext n
  dsimp only [KOp, projHighM]
  change ⟪U_Lp (n + 3), mulMLp m hm hb6 (embedHigh (c • a)).val⟫_ℝ / Real.sqrt ((n : ℝ) + 4) =
    c * (⟪U_Lp (n + 3), mulMLp m hm hb6 (embedHigh a).val⟫_ℝ / Real.sqrt ((n : ℝ) + 4))
  rw [embedHigh_smul, Submodule.coe_smul, mulMLp_smul, inner_smul_right, mul_div_assoc]

lemma KOp_symm (m : ISet → ℝ) (hm : Measurable m) (hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6) (a b : XHigh) :
    ⟪KOp m hm hb6 a, b⟫_ℝ = ⟪a, KOp m hm hb6 b⟫_ℝ := by
  rw [inner_KOp, real_inner_comm (KOp m hm hb6 b) a, inner_KOp, inner_mulMLp_symm, real_inner_comm]

lemma norm_KOp_le (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val) (a : XHigh) :
    ‖KOp m hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩) a‖ ≤ (40 / 41 : ℝ) * ‖a‖ := by
  set hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6 := fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩
  set y := KOp m hm hb6 a
  have hca := inner_mulMLp_cauchy_sq m hm hb6 (embedHigh a).val (embedHigh y).val
  have h1 : ⟪mulMLp m hm hb6 (embedHigh a).val, (embedHigh y).val⟫_ℝ = ‖y‖ ^ 2 := by
    rw [← inner_KOp, real_inner_self_eq_norm_sq]
  have ha : ⟪mulMLp m hm hb6 (embedHigh a).val, (embedHigh a).val⟫_ℝ ≤ (40 / 41 : ℝ) * ‖a‖ ^ 2 := by
    linarith [high_quad_energy m hm hb a]
  have hy : ⟪mulMLp m hm hb6 (embedHigh y).val, (embedHigh y).val⟫_ℝ ≤ (40 / 41 : ℝ) * ‖y‖ ^ 2 := by
    linarith [high_quad_energy m hm hb y]
  have hnn_a : 0 ≤ ⟪mulMLp m hm hb6 (embedHigh a).val, (embedHigh a).val⟫_ℝ :=
    inner_mulMLp_self_nonneg m hm hb6 (embedHigh a).val
  have hnn_y : 0 ≤ ⟪mulMLp m hm hb6 (embedHigh y).val, (embedHigh y).val⟫_ℝ :=
    inner_mulMLp_self_nonneg m hm hb6 (embedHigh y).val
  rw [h1] at hca
  have hprod : (‖y‖ ^ 2) ^ 2 ≤ ((40 / 41 : ℝ) * ‖a‖ ^ 2) * ((40 / 41 : ℝ) * ‖y‖ ^ 2) :=
    le_trans hca (mul_le_mul ha hy hnn_y (by positivity))
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]; positivity
  · have hy2_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0))
    have hsq : ‖y‖ ^ 2 ≤ ((40 / 41 : ℝ) * ‖a‖) ^ 2 := by nlinarith
    nlinarith [norm_nonneg y, norm_nonneg a]

lemma KOp_contracting (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val) (f : XHigh) :
    ContractingWith (40 / 41 : NNReal)
      (fun a : XHigh => KOp m hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩) a + f) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : (KOp m hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩) a + f) -
      (KOp m hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩) b + f) =
      KOp m hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩) (a - b) := by
    rw [add_sub_add_right_eq_sub, KOp_sub]
  rw [hsub]
  exact norm_KOp_le m hm hb (a - b)

noncomputable def solveHigh (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val)
    (f : XHigh) : XHigh :=
  (KOp_contracting m hm hb f).fixedPoint (fun a => KOp m hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩) a + f)

lemma solveHigh_spec (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val) (f : XHigh) :
    solveHigh m hm hb f -
      KOp m hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩) (solveHigh m hm hb f) = f := by
  have hfp := (KOp_contracting m hm hb f).fixedPoint_isFixedPt
  change KOp m hm _ (solveHigh m hm hb f) + f = solveHigh m hm hb f at hfp
  calc solveHigh m hm hb f - KOp m hm _ (solveHigh m hm hb f)
      = (KOp m hm _ (solveHigh m hm hb f) + f) - KOp m hm _ (solveHigh m hm hb f) := by rw [hfp]
    _ = f := by abel

lemma solveHigh_unique (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val)
    (f a : XHigh)
    (ha : a - KOp m hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩) a = f) :
    a = solveHigh m hm hb f := by
  have hfp : KOp m hm (fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩) a + f = a := by
    rw [← ha]; abel
  exact (KOp_contracting m hm hb f).fixedPoint_unique hfp

lemma solveHigh_add (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val)
    (f g : XHigh) :
    solveHigh m hm hb (f + g) = solveHigh m hm hb f + solveHigh m hm hb g := by
  symm
  refine solveHigh_unique m hm hb (f + g) _ ?_
  rw [KOp_add]
  have hf := solveHigh_spec m hm hb f
  have hg := solveHigh_spec m hm hb g
  calc solveHigh m hm hb f + solveHigh m hm hb g - (KOp m hm _ (solveHigh m hm hb f) + KOp m hm _ (solveHigh m hm hb g))
      = (solveHigh m hm hb f - KOp m hm _ (solveHigh m hm hb f)) +
        (solveHigh m hm hb g - KOp m hm _ (solveHigh m hm hb g)) := by abel
    _ = f + g := by rw [hf, hg]

lemma solveHigh_smul (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val)
    (c : ℝ) (f : XHigh) :
    solveHigh m hm hb (c • f) = c • solveHigh m hm hb f := by
  symm
  refine solveHigh_unique m hm hb (c • f) _ ?_
  rw [KOp_smul, ← smul_sub, solveHigh_spec]

lemma solveHigh_symm (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val)
    (f g : XHigh) :
    ⟪f, solveHigh m hm hb g⟫_ℝ = ⟪solveHigh m hm hb f, g⟫_ℝ := by
  set af := solveHigh m hm hb f
  set ag := solveHigh m hm hb g
  have hf : af - KOp m hm _ af = f := solveHigh_spec m hm hb f
  have hg : ag - KOp m hm _ ag = g := solveHigh_spec m hm hb g
  rw [← hf, ← hg, inner_sub_left, inner_sub_right, KOp_symm]

noncomputable def vVec (m : ISet → ℝ) (hm : Measurable m) (hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6)
    (i : Fin 3) : XHigh :=
  projHighM m hm hb6 (U_Lp i.val)

noncomputable def DMat (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    let hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6 := fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩
    ⟪mulMLp m hm hb6 (U_Lp i.val), U_Lp j.val⟫_ℝ +
      ⟪vVec m hm hb6 i, solveHigh m hm hb (vVec m hm hb6 j)⟫_ℝ

lemma DMat_isHermitian (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val) :
    (DMat m hm hb).IsHermitian := by
  ext i j
  dsimp only [Matrix.conjTranspose_apply, star_trivial, DMat]
  rw [inner_mulMLp_symm, real_inner_comm (mulMLp m hm _ (U_Lp i.val)), solveHigh_symm,
    real_inner_comm (vVec m hm _ i)]
  simp only [star_trivial]

lemma DMat_quad_variational (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val)
    (d : Fin 3 → ℝ) (a : XHigh) :
    let hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6 := fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩
    let uLo : L2Mu := ∑ i : Fin 3, d i • U_Lp i.val
    ⟪mulMLp m hm hb6 (uLo + (embedHigh a).val), uLo + (embedHigh a).val⟫_ℝ - ‖a‖ ^ 2 ≤
      dotProduct d ((DMat m hm hb).mulVec d) := by
  intro hb6 uLo
  set vD : XHigh := ∑ i : Fin 3, d i • vVec m hm hb6 i
  set aStar : XHigh := solveHigh m hm hb vD
  have haStar_spec : aStar - KOp m hm hb6 aStar = vD := solveHigh_spec m hm hb vD
  have hmul_uLo : mulMLp m hm hb6 uLo = ∑ i : Fin 3, d i • mulMLp m hm hb6 (U_Lp i.val) := by
    dsimp only [uLo]
    have hlin : ∀ s : Finset (Fin 3),
        mulMLp m hm hb6 (∑ i ∈ s, d i • U_Lp i.val) = ∑ i ∈ s, d i • mulMLp m hm hb6 (U_Lp i.val) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [mulMLp_zero]
      | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mulMLp_add, mulMLp_smul, ih]
    exact hlin Finset.univ
  have hvD_inner (x : XHigh) : ⟪vD, x⟫_ℝ = ⟪mulMLp m hm hb6 uLo, (embedHigh x).val⟫_ℝ := by
    dsimp only [vD]
    rw [hmul_uLo, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_smul_left, vVec, inner_projHighM]
  have hquad_D : dotProduct d ((DMat m hm hb).mulVec d) =
      ⟪mulMLp m hm hb6 uLo, uLo⟫_ℝ + ⟪vD, aStar⟫_ℝ := by
    have haStar_sum : aStar = ∑ j : Fin 3, d j • solveHigh m hm hb (vVec m hm hb6 j) := by
      dsimp only [aStar, vD]
      have hlin : ∀ s : Finset (Fin 3),
          solveHigh m hm hb (∑ j ∈ s, d j • vVec m hm hb6 j) =
          ∑ j ∈ s, d j • solveHigh m hm hb (vVec m hm hb6 j) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          symm; refine solveHigh_unique m hm hb 0 0 ?_
          have h0 : KOp m hm hb6 0 = 0 := by have := KOp_smul m hm hb6 0 0; simpa using this
          simp [h0]
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, solveHigh_add, solveHigh_smul, ih]
      exact hlin Finset.univ
    rw [haStar_sum, hmul_uLo, sum_inner, sum_inner]
    simp only [dotProduct, Matrix.mulVec, DMat, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_smul_left, inner_sum, inner_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, inner_smul_right]
    simp only [conj_trivial]; ring
  have hexp : ⟪mulMLp m hm hb6 (uLo + (embedHigh a).val), uLo + (embedHigh a).val⟫_ℝ - ‖a‖ ^ 2 =
      ⟪mulMLp m hm hb6 uLo, uLo⟫_ℝ + 2 * ⟪vD, a⟫_ℝ - (‖a‖ ^ 2 - ⟪KOp m hm hb6 a, a⟫_ℝ) := by
    rw [mulMLp_add, inner_add_left, inner_add_right, inner_add_right, inner_KOp, hvD_inner,
      real_inner_comm uLo (mulMLp m hm hb6 (embedHigh a).val), ← inner_mulMLp_symm m hm hb6 uLo (embedHigh a).val,
      ← hvD_inner]
    ring
  have hcomp : 2 * ⟪vD, a⟫_ℝ - (‖a‖ ^ 2 - ⟪KOp m hm hb6 a, a⟫_ℝ) =
      ⟪vD, aStar⟫_ℝ - (‖a - aStar‖ ^ 2 - ⟪KOp m hm hb6 (a - aStar), a - aStar⟫_ℝ) := by
    have h1 : ⟪vD, a⟫_ℝ = ⟪aStar, a⟫_ℝ - ⟪KOp m hm hb6 aStar, a⟫_ℝ := by
      rw [← haStar_spec, inner_sub_left]
    have h2 : ⟪vD, aStar⟫_ℝ = ‖aStar‖ ^ 2 - ⟪KOp m hm hb6 aStar, aStar⟫_ℝ := by
      rw [← haStar_spec, inner_sub_left, real_inner_self_eq_norm_sq]
    rw [h1, h2, norm_sub_sq_real, KOp_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      KOp_symm m hm hb6 a aStar, real_inner_comm a (KOp m hm hb6 aStar), real_inner_comm a aStar]
    ring
  have hrem_nn : 0 ≤ ‖a - aStar‖ ^ 2 - ⟪KOp m hm hb6 (a - aStar), a - aStar⟫_ℝ := by
    rw [inner_KOp]
    have hco := high_quad_energy m hm hb (a - aStar)
    linarith [sq_nonneg ‖a - aStar‖]
  linarith

lemma DMat_quad_eq_attained (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val)
    (d : Fin 3 → ℝ) :
    let hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6 := fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩
    let uLo : L2Mu := ∑ i : Fin 3, d i • U_Lp i.val
    let aStar : XHigh := solveHigh m hm hb (∑ i : Fin 3, d i • vVec m hm hb6 i)
    dotProduct d ((DMat m hm hb).mulVec d) =
      ⟪mulMLp m hm hb6 (uLo + (embedHigh aStar).val), uLo + (embedHigh aStar).val⟫_ℝ - ‖aStar‖ ^ 2 := by
  intro hb6 uLo aStar
  set vD : XHigh := ∑ i : Fin 3, d i • vVec m hm hb6 i
  have haStar_spec : aStar - KOp m hm hb6 aStar = vD := solveHigh_spec m hm hb vD
  have hmul_uLo : mulMLp m hm hb6 uLo = ∑ i : Fin 3, d i • mulMLp m hm hb6 (U_Lp i.val) := by
    dsimp only [uLo]
    have hlin : ∀ s : Finset (Fin 3),
        mulMLp m hm hb6 (∑ i ∈ s, d i • U_Lp i.val) = ∑ i ∈ s, d i • mulMLp m hm hb6 (U_Lp i.val) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [mulMLp_zero]
      | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mulMLp_add, mulMLp_smul, ih]
    exact hlin Finset.univ
  have hvD_inner (x : XHigh) : ⟪vD, x⟫_ℝ = ⟪mulMLp m hm hb6 uLo, (embedHigh x).val⟫_ℝ := by
    dsimp only [vD]
    rw [hmul_uLo, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_smul_left, vVec, inner_projHighM]
  have hquad_D : dotProduct d ((DMat m hm hb).mulVec d) =
      ⟪mulMLp m hm hb6 uLo, uLo⟫_ℝ + ⟪vD, aStar⟫_ℝ := by
    have haStar_sum : aStar = ∑ j : Fin 3, d j • solveHigh m hm hb (vVec m hm hb6 j) := by
      dsimp only [aStar, vD]
      have hlin : ∀ s : Finset (Fin 3),
          solveHigh m hm hb (∑ j ∈ s, d j • vVec m hm hb6 j) =
          ∑ j ∈ s, d j • solveHigh m hm hb (vVec m hm hb6 j) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          symm; refine solveHigh_unique m hm hb 0 0 ?_
          have h0 : KOp m hm hb6 0 = 0 := by have := KOp_smul m hm hb6 0 0; simpa using this
          simp [h0]
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, solveHigh_add, solveHigh_smul, ih]
      exact hlin Finset.univ
    rw [haStar_sum, hmul_uLo, sum_inner, sum_inner]
    simp only [dotProduct, Matrix.mulVec, DMat, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_smul_left, inner_sum, inner_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, inner_smul_right]
    simp only [conj_trivial]; ring
  have h2 : ⟪vD, aStar⟫_ℝ = ‖aStar‖ ^ 2 - ⟪KOp m hm hb6 aStar, aStar⟫_ℝ := by
    rw [← haStar_spec, inner_sub_left, real_inner_self_eq_norm_sq]
  rw [hquad_D, mulMLp_add, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm uLo (mulMLp m hm hb6 (embedHigh aStar).val),
    ← inner_mulMLp_symm m hm hb6 uLo (embedHigh aStar).val, ← hvD_inner, ← inner_KOp]
  linarith

noncomputable def CMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![205947 / 50000, 104103 / 100000, -18597 / 12500;
     104103 / 100000, 547909 / 100000, -25671 / 50000;
     -18597 / 12500, -25671 / 50000, 15429 / 3125]

noncomputable def ΛMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i : Fin 3 => (i.val : ℝ) + 1)

lemma CMat_isHermitian : CMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CMat]

lemma CMat_sub_ΛMat_posDef : (CMat - ΛMat).PosDef :=
  (Conjectures.Tfc.Q4SchurThreeComparisonMatrix).choose_spec.2.2.1

lemma CMat_posDef : CMat.PosDef := by
  have hCL := CMat_sub_ΛMat_posDef
  have hL : ΛMat.PosSemidef := Matrix.PosSemidef.diagonal fun i => by
    change (0 : ℝ) ≤ (i.val : ℝ) + 1; positivity
  have hadd := hCL.add_posSemidef hL
  simpa [sub_add_cancel] using hadd

lemma CMat_trace_bound : (20 / 3 : ℝ) * CMat.trace ≤ (11 : ℝ) ^ 2 :=
  (Conjectures.Tfc.Q4SchurThreeComparisonMatrix).choose_spec.2.2.2

lemma DMat_posSemidef (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val) :
    (DMat m hm hb).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨DMat_isHermitian m hm hb, fun d => ?_⟩
  simp only [star_trivial]
  have hv := DMat_quad_variational m hm hb d 0
  rw [embedHigh_zero] at hv
  simp only [ZeroMemClass.coe_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at hv
  exact le_trans (inner_mulMLp_self_nonneg _ _ _ _) hv

set_option maxRecDepth 4000 in
lemma CMat_sub_DMat_posSemidef (m : ISet → ℝ) (hm : Measurable m) (hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val) :
    (CMat - DMat m hm hb).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨CMat_isHermitian.sub (DMat_isHermitian m hm hb), fun d => ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  rw [sub_nonneg]
  set hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6 := fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩
  set uLo : L2Mu := ∑ i : Fin 3, d i • U_Lp i.val
  set a : XHigh := solveHigh m hm hb (∑ i : Fin 3, d i • vVec m hm hb6 i)
  rw [DMat_quad_eq_attained m hm hb d]
  have hmono : ⟪mulMLp m hm hb6 (uLo + (embedHigh a).val), uLo + (embedHigh a).val⟫_ℝ ≤
      ⟪mulPEnvLp (uLo + (embedHigh a).val), uLo + (embedHigh a).val⟫_ℝ :=
    inner_mulMLp_mono hm hb6 pEnv_measurable pEnv_bdd (fun t => (hb t).2) _
  refine le_trans (sub_le_sub_right hmono _) ?_
  -- Now bound ⟪mulPEnvLp (uLo + embedHigh a), uLo + embedHigh a⟫ - ‖a‖^2 ≤ d^T CMat d using Q4SchurThreeComparisonMatrix
  set z := blockVec a
  set uB := toLpC (blockField z)
  set uB1 := toLpC (blockField1 z)
  set uB2 := toLpC (blockField2 z)
  set uT := (embedHigh (tailX a)).val
  have hsplit : (embedHigh a).val = uB + uT := embedHigh_split a
  have hBsplit : uB = uB1 + uB2 := by
    dsimp only [uB, uB1, uB2]; rw [blockField_eq_add, toLpC_add]
  have hmul_uLo : mulPEnvLp uLo = ∑ i : Fin 3, d i • mulPEnvLp (U_Lp i.val) := by
    dsimp only [uLo]
    have hlin : ∀ s : Finset (Fin 3),
        mulPEnvLp (∑ i ∈ s, d i • U_Lp i.val) = ∑ i ∈ s, d i • mulPEnvLp (U_Lp i.val) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [mulPEnvLp, mulMLp_zero]
      | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mulPEnvLp_add, mulPEnvLp_smul, ih]
    exact hlin Finset.univ
  have huLo_tail : ⟪mulPEnvLp uLo, uT⟫_ℝ = 0 := by
    rw [hmul_uLo, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_left, inner_mulPEnvLp_U_tailX i.val (by omega) a, mul_zero]
  have huLo_uLo : ⟪mulPEnvLp uLo, uLo⟫_ℝ = ∑ i : Fin 3, ∑ j : Fin 3, d i * PEnv i.val j.val * d j := by
    rw [hmul_uLo, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, inner_mulPEnvLp_U_U]; simp only [conj_trivial]; ring
  have huLo_uB : ⟪mulPEnvLp uLo, uB⟫_ℝ = ∑ i : Fin 45, ∑ j : Fin 3, z i * PEnv (i.val + 3) j.val * d j := by
    dsimp only [uB]
    rw [hmul_uLo, toLpC_blockField, sum_inner]
    have h1 : (∑ j : Fin 3, ⟪d j • mulPEnvLp (U_Lp j.val), ∑ i : Fin 45, z i • U_Lp (i.val + 3)⟫_ℝ) =
        ∑ j : Fin 3, ∑ i : Fin 45, z i * PEnv (i.val + 3) j.val * d j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, inner_mulPEnvLp_U_U]
      have hPs : PEnv j.val (i.val + 3) = PEnv (i.val + 3) j.val := by
        dsimp only [PEnv]; congr 1
        · congr 1; omega
        · congr 1; omega
      rw [hPs]; simp only [conj_trivial]; ring
    rw [h1, Finset.sum_comm]
  have hexp_p : ⟪mulPEnvLp (uLo + (embedHigh a).val), uLo + (embedHigh a).val⟫_ℝ =
      ⟪mulPEnvLp uLo, uLo⟫_ℝ + 2 * ⟪mulPEnvLp uLo, uB⟫_ℝ +
      ⟪mulPEnvLp uB, uB⟫_ℝ + 2 * ⟪mulPEnvLp uB2, uT⟫_ℝ + ⟪mulPEnvLp uT, uT⟫_ℝ := by
    rw [hsplit, mulPEnvLp_add, mulPEnvLp_add, inner_add_left, inner_add_left,
      inner_add_right, inner_add_right, inner_add_right, inner_add_right,
      inner_add_right, inner_add_right]
    have hs1 : ⟪mulPEnvLp uB, uLo⟫_ℝ = ⟪mulPEnvLp uLo, uB⟫_ℝ := by
      rw [inner_mulMLp_symm, real_inner_comm]
    have hs2 : ⟪mulPEnvLp uT, uLo⟫_ℝ = ⟪mulPEnvLp uLo, uT⟫_ℝ := by
      rw [inner_mulMLp_symm, real_inner_comm]
    have hs3 : ⟪mulPEnvLp uT, uB⟫_ℝ = ⟪mulPEnvLp uB, uT⟫_ℝ := by
      rw [inner_mulMLp_symm, real_inner_comm]
    have hcross : ⟪mulPEnvLp uB, uT⟫_ℝ = ⟪mulPEnvLp uB2, uT⟫_ℝ := by
      rw [hBsplit, mulPEnvLp_add, inner_add_left, inner_mulPEnvLp_blockField1_tailX, zero_add]
    linarith [huLo_tail]
  have hcross_le : 2 * ⟪mulPEnvLp uB2, uT⟫_ℝ ≤ (9 / 43 : ℝ) * ‖uB2‖ ^ 2 + 43 * ‖uT‖ ^ 2 := by
    have h1 := inner_mulPEnvLp_le_3_cross uB2 uT (inner_blockField2_tailX z a)
    have h2 : 2 * ⟪mulPEnvLp uB2, uT⟫_ℝ ≤ 6 * ‖uB2‖ * ‖uT‖ := by linarith [(abs_le.mp h1).2]
    have hsq : 0 ≤ (3 * ‖uB2‖ - 43 * ‖uT‖) ^ 2 / 43 := by positivity
    linarith
  have htail_p : ⟪mulPEnvLp uT, uT⟫_ℝ ≤ 6 * ‖uT‖ ^ 2 :=
    inner_mulMLp_self_le_mul _ pEnv_measurable pEnv_bdd 6 (fun t => (pEnv_bdd t).2) uT
  have htail_e : (49 : ℝ) * ‖uT‖ ^ 2 ≤ ‖tailX a‖ ^ 2 := norm_embedHigh_tailX_sq a
  have hnorm_tot := norm_sq_headX_add_tailX a
  -- Now unpack Q4SchurThreeComparisonMatrix
  obtain ⟨Q, hHQ, hCsub, _, _⟩ := Conjectures.Tfc.Q4SchurThreeComparisonMatrix
  let P3 : ℕ → ℕ → ℝ := fun i j => fEnv (i - j + (j - i)) - fEnv (i + j)
  let H3 : Matrix (Fin 45) (Fin 45) ℝ := fun i j =>
    (if i = j then (i.val : ℝ) + 4 - (if 21 ≤ i.val then 9 / 43 else 0) else 0) - P3 (i.val + 4) (j.val + 4)
  let M3 : Matrix (Fin 45) (Fin 3) ℝ := fun i j => P3 (i.val + 4) (j.val + 1)
  let L3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => P3 (i.val + 1) (j.val + 1)
  have hP3_eq (k l : ℕ) : P3 (k + 1) (l + 1) = PEnv k l := by
    dsimp only [P3, PEnv]
    congr 1
    · congr 1; omega
    · congr 1; omega
  have hH3_symm (i j : Fin 45) : H3 i j = H3 j i := by
    dsimp only [H3, P3]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
      congr 1; congr 1
      · congr 1; omega
      · congr 1; omega
  have hH3_nn (w : Fin 45 → ℝ) : 0 ≤ dotProduct w (H3.mulVec w) := by
    by_cases hw0 : w = 0
    · subst hw0; simp
    · have hpos := Conjectures.Tfc.Q4HighBlockFinitePositive w hw0
      have hdiff : ∑ i : Fin 45, ∑ j : Fin 45,
          w i * ((if i = j then (i.val : ℝ) + 4 - 3 / 20 - (if 21 ≤ i.val then 180 / 857 else 0) else 0) -
            (fEnv (i.val - j.val + (j.val - i.val)) - fEnv (i.val + j.val + 8))) * w j ≤
          dotProduct w (H3.mulVec w) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hPeq : P3 (i.val + 4) (j.val + 4) =
            fEnv (i.val - j.val + (j.val - i.val)) - fEnv (i.val + j.val + 8) := by
          dsimp only [P3]; congr 1
          · congr 1; omega
          · congr 1; omega
        dsimp only [H3]
        rw [hPeq]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          by_cases h21 : 21 ≤ i.val <;> simp only [h21, ↓reduceIte]
          · have hcoef : (i.val : ℝ) + 4 - 3 / 20 - 180 / 857 ≤ (i.val : ℝ) + 4 - 9 / 43 := by linarith
            nlinarith [sq_nonneg (w i)]
          · have hcoef : (i.val : ℝ) + 4 - 3 / 20 ≤ (i.val : ℝ) + 4 := by linarith
            nlinarith [sq_nonneg (w i)]
        · rw [ite_eq_right hij, ite_eq_right hij]; exact le_of_eq (by ring)
      exact le_trans (le_of_lt hpos) hdiff
  have hquad_mat : ⟪mulPEnvLp uLo, uLo⟫_ℝ + 2 * ⟪mulPEnvLp uLo, uB⟫_ℝ + ⟪mulPEnvLp uB, uB⟫_ℝ +
      (9 / 43 : ℝ) * ‖uB2‖ ^ 2 - (∑ i : Fin 45, ((i.val : ℝ) + 4) * (z i) ^ 2) =
      dotProduct d (L3.mulVec d) + 2 * dotProduct z (M3.mulVec d) - dotProduct z (H3.mulVec z) := by
    rw [huLo_uLo, huLo_uB, inner_mulPEnvLp_blockField, norm_toLpC_blockField2_sq]
    have hL_eq : dotProduct d (L3.mulVec d) = ∑ i : Fin 3, ∑ j : Fin 3, d i * PEnv i.val j.val * d j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [L3]; rw [hP3_eq]; ring
    have hM_eq : dotProduct z (M3.mulVec d) = ∑ i : Fin 45, ∑ j : Fin 3, z i * PEnv (i.val + 3) j.val * d j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [M3]; rw [show i.val + 4 = (i.val + 3) + 1 by omega, hP3_eq]; ring
    have hH_eq : dotProduct z (H3.mulVec z) =
        (∑ i : Fin 45, ((i.val : ℝ) + 4) * (z i) ^ 2) -
        (9 / 43 : ℝ) * (∑ i : Fin 45, (if 21 ≤ i.val then (z i) ^ 2 else 0)) -
        (∑ i : Fin 45, ∑ j : Fin 45, z i * PEnv (i.val + 3) (j.val + 3) * z j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, H3]
      have hsub : (∑ i : Fin 45, ∑ j : Fin 45, z i *
            (((if i = j then (i.val : ℝ) + 4 - (if 21 ≤ i.val then 9 / 43 else 0) else 0) -
              P3 (i.val + 4) (j.val + 4)) * z j)) =
          (∑ i : Fin 45, ∑ j : Fin 45, z i *
            ((if i = j then (i.val : ℝ) + 4 - (if 21 ≤ i.val then 9 / 43 else 0) else 0) * z j)) -
          (∑ i : Fin 45, ∑ j : Fin 45, z i * PEnv (i.val + 3) (j.val + 3) * z j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show i.val + 4 = (i.val + 3) + 1 by omega, show j.val + 4 = (j.val + 3) + 1 by omega, hP3_eq]
        ring
      rw [hsub]
      apply congrArg (· - ∑ i : Fin 45, ∑ j : Fin 45, z i * PEnv (i.val + 3) (j.val + 3) * z j)
      have hdiag : (∑ i : Fin 45, ∑ j : Fin 45, z i *
            ((if i = j then (i.val : ℝ) + 4 - (if 21 ≤ i.val then 9 / 43 else 0) else 0) * z j)) =
          ∑ i : Fin 45, (((i.val : ℝ) + 4) * (z i) ^ 2 - (9 / 43 : ℝ) * (if 21 ≤ i.val then (z i) ^ 2 else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          by_cases h21 : 21 ≤ i.val <;> simp [h21] <;> ring
        · intro j _ hji; rw [ite_eq_right (Ne.symm hji)]; ring
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [hdiag, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hL_eq, hM_eq, hH_eq]
    set S1 := ∑ i : Fin 3, ∑ j : Fin 3, d i * PEnv i.val j.val * d j
    set S2 := ∑ i : Fin 45, ∑ j : Fin 3, z i * PEnv (i.val + 3) j.val * d j
    set S3 := ∑ i : Fin 45, ∑ j : Fin 45, z i * PEnv (i.val + 3) (j.val + 3) * z j
    set S4 := ∑ i : Fin 45, (if 21 ≤ i.val then (z i) ^ 2 else 0)
    set S5 := ∑ i : Fin 45, ((i.val : ℝ) + 4) * (z i) ^ 2
    ring
  -- Complete the square using H3 * Q = M3
  have hcomp_sq : dotProduct d (L3.mulVec d) + 2 * dotProduct z (M3.mulVec d) - dotProduct z (H3.mulVec z) =
      dotProduct d ((L3 + M3.transpose * Q).mulVec d) -
      dotProduct (z - Q.mulVec d) (H3.mulVec (z - Q.mulVec d)) := by
    set w := Q.mulVec d
    have hHw : H3.mulVec w = M3.mulVec d := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec]; exact congrFun (congrArg Matrix.mulVec hHQ) d
    have hMQ : dotProduct d ((M3.transpose * Q).mulVec d) = dotProduct w (M3.mulVec d) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hHsym (u v : Fin 45 → ℝ) : dotProduct u (H3.mulVec v) = dotProduct v (H3.mulVec u) := by
      have ht : H3.transpose = H3 := by ext i j; exact hH3_symm j i
      rw [Matrix.dotProduct_mulVec, show Matrix.vecMul u H3 = H3.mulVec u by
        simpa only [ht] using Matrix.vecMul_transpose H3 u, dotProduct_comm]
    rw [Matrix.add_mulVec, dotProduct_add, hMQ, Matrix.mulVec_sub, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, hHw, hHsym w z, hHw]
    ring
  have hC_ge : dotProduct d ((L3 + M3.transpose * Q).mulVec d) ≤ dotProduct d (CMat.mulVec d) := by
    have hnn0 := hCsub.posSemidef.dotProduct_mulVec_nonneg d
    simp only [star_trivial] at hnn0
    have hnn : 0 ≤ dotProduct d ((CMat - (L3 + M3.transpose * Q)).mulVec d) := by convert hnn0 <;> rfl
    rw [Matrix.sub_mulVec, dotProduct_sub] at hnn
    linarith
  have hH_rem := hH3_nn (z - Q.mulVec d)
  linarith

/-! ### Section 5: Schur Equation Decomposition and L² Bound for Local Isolation -/

lemma cfFun_sub_eq (f g : FieldT) (k : ℕ) : cfFun (f - g) k = cfFun f k - cfFun g k := by
  dsimp only [cfFun]
  change (∫ t : ISet, (f t - g t) * UFun k t ∂mu) = _
  simp_rw [sub_mul]
  exact integral_sub (integrable_mu_of_continuous (f.continuous.mul (continuous_U k)))
    (integrable_mu_of_continuous (g.continuous.mul (continuous_U k)))

lemma schur_eq_exists_err (W_cand W_test : FieldT)
    (hcand : ∀ k : ℕ, ((k : ℝ) + 1) * cfFun W_cand k = cfFun (nsFun W_cand) k)
    (hres_sum : Summable (fun n : ℕ =>
      (cfFun (nsFun W_test) (n + 3) - ((n : ℝ) + 4) * cfFun W_test (n + 3)) ^ 2 / ((n : ℝ) + 4))) :
    let d : Fin 3 → ℝ := fun i => cfFun W_cand i.val - cfFun W_test i.val
    let G : Fin 3 → ℝ := fun i => cfFun (nsFun W_test) i.val - ((i.val : ℝ) + 1) * cfFun W_test i.val
    let ρ : ℕ → ℝ := fun n => cfFun (nsFun W_test) (n + 3) - ((n : ℝ) + 4) * cfFun W_test (n + 3)
    let r : ℝ := Real.sqrt (∑' n : ℕ, (246 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2)
    ∃ (D : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 → ℝ),
      D.PosSemidef ∧ (CMat - D).PosSemidef ∧
      (∀ i : Fin 3, |e i| ≤ 11 * r) ∧
      (ΛMat.mulVec d - G) - e = D.mulVec d := by
  intro d G ρ r
  let m : ISet → ℝ := fun t => secantSrc t (W_cand t) (W_test t)
  have hm : Measurable m := measurable_secantSrc W_cand W_test
  have hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val := fun t => secantSrc_bounds t (W_cand t) (W_test t)
  have hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6 := fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩
  let h : FieldT := W_cand - W_test
  have hmul_eq : ∀ t : ISet, m t * h t = nsFun W_cand t - nsFun W_test t := fun t =>
    secantSrc_mul t (W_cand t) (W_test t)
  have hmode (k : ℕ) :
      ((k : ℝ) + 1) * cfFun h k - (cfFun (nsFun W_test) k - ((k : ℝ) + 1) * cfFun W_test k) =
      ⟪U_Lp k, mulMLp m hm hb6 (toLpC h)⟫_ℝ := by
    rw [real_inner_comm, U_Lp, inner_mulMLp_toLpC]
    change _ = ∫ t : ISet, m t * h t * UFun k t ∂mu
    have heq : (fun t : ISet => m t * h t * UFun k t) =
        fun t => nsFun W_cand t * UFun k t - nsFun W_test t * UFun k t := by
      ext t; rw [hmul_eq t]; ring
    have hi1 : Integrable (fun t : ISet => nsFun W_cand t * UFun k t) mu :=
      integrable_mu_of_continuous ((continuous_ns W_cand).mul (continuous_U k))
    have hi2 : Integrable (fun t : ISet => nsFun W_test t * UFun k t) mu :=
      integrable_mu_of_continuous ((continuous_ns W_test).mul (continuous_U k))
    rw [heq, integral_sub hi1 hi2]
    change ((k : ℝ) + 1) * cfFun (W_cand - W_test) k - _ = cfFun (nsFun W_cand) k - cfFun (nsFun W_test) k
    rw [cfFun_sub_eq, ← hcand k]; ring
  have hhigh_mem : Memℓp (E := fun _ : ℕ => ℝ) (fun n : ℕ => Real.sqrt ((n : ℝ) + 4) * cfFun h (n + 3)) 2 := by
    refine memXHigh_of_summable_sq ?_
    have hKmem := KOp_seq_mem m hm hb6 (toLpC h)
    have hKsum : Summable (fun n : ℕ => (⟪U_Lp (n + 3), mulMLp m hm hb6 (toLpC h)⟫_ℝ / Real.sqrt ((n : ℝ) + 4)) ^ 2) := by
      have h0 := hKmem
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h0
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [h2] at h0
      refine h0.congr fun n => ?_
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) ((hKsum.add hres_sum).mul_left 2)
    have hmn := hmode (n + 3)
    have hcast : (((n + 3 : ℕ) : ℝ) + 1) = (n : ℝ) + 4 := by push_cast; ring
    rw [hcast] at hmn
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
    have hdiv : Real.sqrt ((n : ℝ) + 4) * cfFun h (n + 3) =
        ⟪U_Lp (n + 3), mulMLp m hm hb6 (toLpC h)⟫_ℝ / Real.sqrt ((n : ℝ) + 4) +
        ρ n / Real.sqrt ((n : ℝ) + 4) := by
      have h1 : ((n : ℝ) + 4) * cfFun h (n + 3) = ⟪U_Lp (n + 3), mulMLp m hm hb6 (toLpC h)⟫_ℝ + ρ n := by
        dsimp only [ρ]; linarith
      rw [← add_div, ← h1, eq_div_iff hsq_pos.ne']
      rw [mul_right_comm, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4)]
    rw [hdiv]
    have hsq2 : (⟪U_Lp (n + 3), mulMLp m hm hb6 (toLpC h)⟫_ℝ / Real.sqrt ((n : ℝ) + 4) +
        ρ n / Real.sqrt ((n : ℝ) + 4)) ^ 2 ≤
        2 * ((⟪U_Lp (n + 3), mulMLp m hm hb6 (toLpC h)⟫_ℝ / Real.sqrt ((n : ℝ) + 4)) ^ 2 +
        (ρ n / Real.sqrt ((n : ℝ) + 4)) ^ 2) := by
      nlinarith [sq_nonneg (⟪U_Lp (n + 3), mulMLp m hm hb6 (toLpC h)⟫_ℝ / Real.sqrt ((n : ℝ) + 4) -
        ρ n / Real.sqrt ((n : ℝ) + 4))]
    have hr2 : (ρ n / Real.sqrt ((n : ℝ) + 4)) ^ 2 = (ρ n) ^ 2 / ((n : ℝ) + 4) := by
      rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4)]
    rw [hr2] at hsq2; exact hsq2
  let ah : XHigh := ⟨fun n => Real.sqrt ((n : ℝ) + 4) * cfFun h (n + 3), hhigh_mem⟩
  let uLo : L2Mu := ∑ i : Fin 3, d i • U_Lp i.val
  have hdecomp : toLpC h = uLo + (embedHigh ah).val := by
    have hmem_uLo : uLo ∈ L2H :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i.val, rfl⟩))
    have hH : toH h = ⟨uLo, hmem_uLo⟩ + embedHigh ah := by
      apply hBasis.repr.injective
      ext k
      rw [map_add, lp.coeFn_add, Pi.add_apply, hBasis_repr_apply, hBasis_repr_apply, hBasis_repr_embedHigh]
      change ⟪U_Lp k, toLpC h⟫_ℝ = ⟪U_Lp k, uLo⟫_ℝ + _
      rw [inner_toLpC_U]
      have huLo_k : ⟪U_Lp k, uLo⟫_ℝ = if hk : k < 3 then d ⟨k, hk⟩ else 0 := by
        dsimp only [uLo]; rw [inner_sum]
        simp_rw [inner_smul_right, (orthonormal_iff_ite.mp orthonormal_U_Lp) k]
        by_cases hk : k < 3
        · rw [dif_pos hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin 3)]
          · simp
          · intro j _ hjk
            have hne : k ≠ j.val := fun he => hjk (Fin.ext he.symm)
            rw [ite_eq_right hne, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin 3)) hnot
        · rw [dif_neg hk]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [ite_eq_right (by omega : k ≠ j.val), mul_zero]
      rw [huLo_k]
      by_cases hk : k < 3
      · rw [dif_pos hk, ite_eq_left hk, add_zero]
        dsimp only [d, h]; exact cfFun_sub_eq W_cand W_test k
      · rw [dif_neg hk, ite_eq_right hk, zero_add]
        change cfFun h k = Real.sqrt (((k - 3 : ℕ) : ℝ) + 4) * cfFun h (k - 3 + 3) / Real.sqrt ((k : ℝ) + 1)
        have hk3 : k - 3 + 3 = k := by omega
        have hcast : ((k - 3 : ℕ) : ℝ) + 4 = (k : ℝ) + 1 := by exact_mod_cast (by omega : k - 3 + 4 = k + 1)
        rw [hk3, hcast]
        have hpos : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hpos]
    exact congrArg Subtype.val hH
  have hrVec_mem : Memℓp (E := fun _ : ℕ => ℝ) (fun n : ℕ => ρ n / Real.sqrt ((n : ℝ) + 4)) 2 := by
    refine memXHigh_of_summable_sq ?_
    refine hres_sum.congr fun n => ?_
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4)]
  let rVec : XHigh := ⟨fun n => ρ n / Real.sqrt ((n : ℝ) + 4), hrVec_mem⟩
  let vD : XHigh := ∑ j : Fin 3, d j • vVec m hm hb6 j
  have hah_eq : ah - KOp m hm hb6 ah = vD + rVec := by
    ext n
    have hmn := hmode (n + 3)
    have hcast : (((n + 3 : ℕ) : ℝ) + 1) = (n : ℝ) + 4 := by push_cast; ring
    rw [hcast, hdecomp, mulMLp_add, inner_add_right] at hmn
    have hmul_uLo : mulMLp m hm hb6 uLo = ∑ j : Fin 3, d j • mulMLp m hm hb6 (U_Lp j.val) := by
      dsimp only [uLo]
      have hlin : ∀ s : Finset (Fin 3),
          mulMLp m hm hb6 (∑ j ∈ s, d j • U_Lp j.val) = ∑ j ∈ s, d j • mulMLp m hm hb6 (U_Lp j.val) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [mulMLp_zero]
        | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, mulMLp_add, mulMLp_smul, ih]
      exact hlin Finset.univ
    have hvD_n : vD n = ⟪U_Lp (n + 3), mulMLp m hm hb6 uLo⟫_ℝ / Real.sqrt ((n : ℝ) + 4) := by
      rw [hmul_uLo, inner_sum, Finset.sum_div]
      dsimp only [vD]
      have hsum_apply : ∀ s : Finset (Fin 3), (∑ j ∈ s, d j • vVec m hm hb6 j) n =
          ∑ j ∈ s, d j * vVec m hm hb6 j n := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, lp.coeFn_add, Pi.add_apply,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih]
      rw [hsum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right]; dsimp only [vVec, projHighM]; ring
    change ah n - KOp m hm hb6 ah n = vD n + rVec n
    rw [hvD_n]
    dsimp only [ah, KOp, projHighM, rVec, ρ]
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
    rw [← add_div, eq_div_iff hsq_pos.ne']
    have h1 : (Real.sqrt ((n : ℝ) + 4) * cfFun h (n + 3) -
        ⟪U_Lp (n + 3), mulMLp m hm hb6 (embedHigh ah).val⟫_ℝ / Real.sqrt ((n : ℝ) + 4)) *
        Real.sqrt ((n : ℝ) + 4) =
        ((n : ℝ) + 4) * cfFun h (n + 3) - ⟪U_Lp (n + 3), mulMLp m hm hb6 (embedHigh ah).val⟫_ℝ := by
      rw [sub_mul, mul_right_comm, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4),
        div_mul_cancel₀ _ hsq_pos.ne']
    rw [h1]; linarith
  have hah_sol : ah = (∑ j : Fin 3, d j • solveHigh m hm hb (vVec m hm hb6 j)) + solveHigh m hm hb rVec := by
    have h1 : ah = solveHigh m hm hb (vD + rVec) := solveHigh_unique m hm hb (vD + rVec) ah hah_eq
    rw [h1, solveHigh_add]
    congr 1
    dsimp only [vD]
    have hlin : ∀ s : Finset (Fin 3),
        solveHigh m hm hb (∑ j ∈ s, d j • vVec m hm hb6 j) =
        ∑ j ∈ s, d j • solveHigh m hm hb (vVec m hm hb6 j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        symm; refine solveHigh_unique m hm hb 0 0 ?_
        have h0 : KOp m hm hb6 0 = 0 := by have := KOp_smul m hm hb6 0 0; simpa using this
        simp [h0]
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, solveHigh_add, solveHigh_smul, ih]
    exact hlin Finset.univ
  let aRes : XHigh := solveHigh m hm hb rVec
  let e : Fin 3 → ℝ := fun i => ⟪vVec m hm hb6 i, aRes⟫_ℝ
  refine ⟨DMat m hm hb, e, DMat_posSemidef m hm hb, CMat_sub_DMat_posSemidef m hm hb, ?_, ?_⟩
  · -- Bound |e i| ≤ 11 * r
    intro i
    let ai : XHigh := solveHigh m hm hb (vVec m hm hb6 i)
    have hai_spec : ai - KOp m hm hb6 ai = vVec m hm hb6 i := solveHigh_spec m hm hb (vVec m hm hb6 i)
    have haRes_spec : aRes - KOp m hm hb6 aRes = rVec := solveHigh_spec m hm hb rVec
    -- Cauchy-Schwarz for B(x, y) = ⟪x - KOp x, y⟫
    have hB_nn (x : XHigh) : 0 ≤ ⟪x - KOp m hm hb6 x, x⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, inner_KOp]
      linarith [high_quad_energy m hm hb x, sq_nonneg ‖x‖]
    have hcs : (e i) ^ 2 ≤ ⟪ai - KOp m hm hb6 ai, ai⟫_ℝ * ⟪aRes - KOp m hm hb6 aRes, aRes⟫_ℝ := by
      have hquad : ∀ s : ℝ, 0 ≤ ⟪ai - KOp m hm hb6 ai, ai⟫_ℝ * (s * s) +
          (2 * ⟪ai - KOp m hm hb6 ai, aRes⟫_ℝ) * s + ⟪aRes - KOp m hm hb6 aRes, aRes⟫_ℝ := fun s => by
        have hnn := hB_nn (s • ai + aRes)
        rw [KOp_add, KOp_smul] at hnn
        have hrew : s • ai + aRes - (s • KOp m hm hb6 ai + KOp m hm hb6 aRes) =
            s • (ai - KOp m hm hb6 ai) + (aRes - KOp m hm hb6 aRes) := by
          rw [smul_sub]; abel
        rw [hrew, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_right] at hnn
        have hsym : ⟪aRes - KOp m hm hb6 aRes, ai⟫_ℝ = ⟪ai - KOp m hm hb6 ai, aRes⟫_ℝ := by
          rw [inner_sub_left, inner_sub_left, real_inner_comm aRes ai, KOp_symm, real_inner_comm (KOp m hm hb6 ai) aRes]
        rw [hsym] at hnn
        linarith
      have hd := discrim_le_zero hquad
      unfold discrim at hd
      dsimp only [e]; rw [← hai_spec]
      linarith
    -- Bound 1: ⟪vVec i, ai⟫ ≤ CMat.trace
    have hB_ai_le : ⟪ai - KOp m hm hb6 ai, ai⟫_ℝ ≤ CMat.trace := by
      rw [hai_spec]
      have hDii : ⟪vVec m hm hb6 i, ai⟫_ℝ ≤ DMat m hm hb i i := by
        dsimp only [DMat, ai]
        linarith [inner_mulMLp_self_nonneg m hm hb6 (U_Lp i.val)]
      have hCii : DMat m hm hb i i ≤ CMat i i := by
        have hnn := (CMat_sub_DMat_posSemidef m hm hb).dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply,
          Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hnn
        linarith
      have hCdiag_nn (j : Fin 3) : 0 ≤ CMat j j := by
        have hnn := CMat_posDef.posSemidef.dotProduct_mulVec_nonneg (Pi.single j (1 : ℝ))
        simp only [star_trivial, dotProduct, Matrix.mulVec,
          Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hnn
        exact hnn
      have hle_tr : CMat i i ≤ CMat.trace := by
        rw [Matrix.trace]
        exact Finset.single_le_sum (fun j _ => hCdiag_nn j) (Finset.mem_univ i)
      linarith
    -- Bound 2: ⟪rVec, aRes⟫ ≤ (20 / 3) * r^2
    have hB_res_le : ⟪aRes - KOp m hm hb6 aRes, aRes⟫_ℝ ≤ (20 / 3 : ℝ) * r ^ 2 := by
      have hw_sum : Summable (fun n : ℕ => (246 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2) := by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hres_sum.mul_left (246 / 20))
        have h1 : (20 : ℝ) * ((n : ℝ) + 4) ≤ 123 + 20 * ((n : ℝ) + 4) := by linarith
        have hdiv : 246 / (123 + 20 * ((n : ℝ) + 4)) ≤ 246 / (20 * ((n : ℝ) + 4)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
        have heq : (246 / 20 : ℝ) * ((ρ n) ^ 2 / ((n : ℝ) + 4)) = (246 / (20 * ((n : ℝ) + 4))) * (ρ n) ^ 2 := by
          have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
          field_simp [hn4]
        rw [heq]
        exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
      have hB_eq : ⟪aRes - KOp m hm hb6 aRes, aRes⟫_ℝ = ∑' n : ℕ, rVec n * aRes n := by
        rw [haRes_spec, xhigh_inner_eq]
      have hw_co : (∑' n : ℕ, ((123 + 20 * ((n : ℝ) + 4)) / (1640 * ((n : ℝ) + 4))) * (aRes n) ^ 2) ≤
          ⟪aRes - KOp m hm hb6 aRes, aRes⟫_ℝ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, inner_KOp]
        exact high_quad_weighted m hm hb aRes
      have hs_lhs : Summable (fun n : ℕ => 2 * (rVec n * aRes n)) := by
        have h1 := xhigh_summable_sq rVec
        have h2 := xhigh_summable_sq aRes
        refine Summable.of_norm_bounded (g := fun n => (rVec n) ^ 2 + (aRes n) ^ 2) (h1.add h2) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
        nlinarith [sq_nonneg (|rVec n| - |aRes n|), sq_abs (rVec n), sq_abs (aRes n)]
      have hs_a : Summable (fun n : ℕ => ((123 + 20 * ((n : ℝ) + 4)) / (1640 * ((n : ℝ) + 4))) * (aRes n) ^ 2) := by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) ((xhigh_summable_sq aRes).mul_left 1)
        have hle1 : (123 + 20 * ((n : ℝ) + 4)) / (1640 * ((n : ℝ) + 4)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [sq_nonneg (aRes n)]
      have hs_r : Summable (fun n : ℕ => (1640 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2) := by
        refine (hw_sum.mul_left (20 / 3)).congr fun n => by ring
      have hterm_le (n : ℕ) : 2 * (rVec n * aRes n) ≤
          (1640 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2 +
          ((123 + 20 * ((n : ℝ) + 4)) / (1640 * ((n : ℝ) + 4))) * (aRes n) ^ 2 := by
        set w := (123 + 20 * ((n : ℝ) + 4)) / (1640 * ((n : ℝ) + 4))
        have hw_pos : 0 < w := by dsimp only [w]; positivity
        have hsq : 0 ≤ (rVec n / Real.sqrt w - Real.sqrt w * aRes n) ^ 2 := sq_nonneg _
        have hexp : (rVec n / Real.sqrt w - Real.sqrt w * aRes n) ^ 2 =
            (rVec n) ^ 2 / w - 2 * (rVec n * aRes n) + w * (aRes n) ^ 2 := by
          have hsw : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
          rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt hw_pos.le]
          field_simp [hsw]
        have hrw : (rVec n) ^ 2 / w = (1640 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2 := by
          dsimp only [rVec, w]
          rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4)]
          have h1 : (n : ℝ) + 4 ≠ 0 := by positivity
          have h2 : 123 + 20 * ((n : ℝ) + 4) ≠ 0 := by positivity
          field_simp [h1, h2]
        linarith
      have htsum_le := Summable.tsum_le_tsum hterm_le hs_lhs (hs_r.add hs_a)
      rw [tsum_mul_left, ← hB_eq, hs_r.tsum_add hs_a] at htsum_le
      have hr2_eq : r ^ 2 = ∑' n : ℕ, (246 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2 :=
        Real.sq_sqrt (tsum_nonneg fun n => by positivity)
      have h1640 : (∑' n : ℕ, (1640 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2) = (20 / 3 : ℝ) * r ^ 2 := by
        rw [hr2_eq, ← tsum_mul_left]
        refine tsum_congr fun n => by ring
      linarith
    have hprod : (e i) ^ 2 ≤ (11 * r) ^ 2 := by
      have h1 := le_trans hcs (mul_le_mul hB_ai_le hB_res_le (hB_nn aRes) (by
        have htr := CMat_trace_bound
        exact le_trans (hB_nn ai) hB_ai_le))
      have htr := CMat_trace_bound
      have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
      have h2 : CMat.trace * ((20 / 3 : ℝ) * r ^ 2) ≤ (11 : ℝ) ^ 2 * r ^ 2 := by
        have : CMat.trace * ((20 / 3 : ℝ) * r ^ 2) = ((20 / 3 : ℝ) * CMat.trace) * r ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right htr hr2_nn
      linarith [show (11 : ℝ) ^ 2 * r ^ 2 = (11 * r) ^ 2 by ring]
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    rw [← sq_abs (e i)] at hprod
    nlinarith [abs_nonneg (e i)]
  · -- Verify (ΛMat.mulVec d - G) - e = (DMat m).mulVec d
    ext i
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, ΛMat, Matrix.diagonal_apply]
    have hdiag : (∑ j : Fin 3, (if i = j then (i.val : ℝ) + 1 else 0) * d j) = ((i.val : ℝ) + 1) * d i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [ite_eq_right (Ne.symm hji), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hdiag]
    have hmi := hmode i.val
    have hd_i : cfFun h i.val = d i := cfFun_sub_eq W_cand W_test i.val
    rw [hd_i, hdecomp, mulMLp_add, inner_add_right] at hmi
    have hmul_uLo : mulMLp m hm hb6 uLo = ∑ j : Fin 3, d j • mulMLp m hm hb6 (U_Lp j.val) := by
      dsimp only [uLo]
      have hlin : ∀ s : Finset (Fin 3),
          mulMLp m hm hb6 (∑ j ∈ s, d j • U_Lp j.val) = ∑ j ∈ s, d j • mulMLp m hm hb6 (U_Lp j.val) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [mulMLp_zero]
        | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, mulMLp_add, mulMLp_smul, ih]
      exact hlin Finset.univ
    have hpart1 : ⟪U_Lp i.val, mulMLp m hm hb6 uLo⟫_ℝ =
        ∑ j : Fin 3, ⟪mulMLp m hm hb6 (U_Lp i.val), U_Lp j.val⟫_ℝ * d j := by
      rw [hmul_uLo, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, ← inner_mulMLp_symm]; ring
    have hpart2 : ⟪U_Lp i.val, mulMLp m hm hb6 (embedHigh ah).val⟫_ℝ =
        (∑ j : Fin 3, ⟪vVec m hm hb6 i, solveHigh m hm hb (vVec m hm hb6 j)⟫_ℝ * d j) + e i := by
      rw [← inner_mulMLp_symm, ← inner_projHighM m hm hb6 (U_Lp i.val) ah]
      change ⟪vVec m hm hb6 i, ah⟫_ℝ = _
      rw [hah_sol, inner_add_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right]; ring
    have hDsum : (∑ j : Fin 3, DMat m hm hb i j * d j) =
        (∑ j : Fin 3, ⟪mulMLp m hm hb6 (U_Lp i.val), U_Lp j.val⟫_ℝ * d j) +
        (∑ j : Fin 3, ⟪vVec m hm hb6 i, solveHigh m hm hb (vVec m hm hb6 j)⟫_ℝ * d j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [DMat]; ring
    rw [hpart1, hpart2] at hmi
    rw [hDsum]
    change ((i.val : ℝ) + 1) * d i - G i - e i = _
    dsimp only [G] at *
    linarith

lemma diff_l2_sq_le_seven_thirds_low3_mul_eNorm (W₁ W₂ : FieldT)
    (h1 : ∀ k : ℕ, ((k : ℝ) + 1) * cfFun W₁ k = cfFun (nsFun W₁) k)
    (h2 : ∀ k : ℕ, ((k : ℝ) + 1) * cfFun W₂ k = cfFun (nsFun W₂) k) :
    let h := W₁ - W₂
    let low3Sq := (cfFun h 0) ^ 2 + (cfFun h 1) ^ 2 + (cfFun h 2) ^ 2
    Summable (fun k : ℕ => ((k : ℝ) + 1) * (cfFun h k) ^ 2) ∧
    (∫ t : ISet, (h t) ^ 2 ∂mu) ≤ 21 * low3Sq ∧
    (∫ t : ISet, (h t) ^ 2 ∂mu) ≤ (7 / 3 : ℝ) * Real.sqrt low3Sq *
      Real.sqrt (∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2) := by
  intro h low3Sq
  let m : ISet → ℝ := fun t => secantSrc t (W₁ t) (W₂ t)
  have hm : Measurable m := measurable_secantSrc W₁ W₂
  have hb : ∀ t, 0 ≤ m t ∧ m t ≤ pEnv t.val := fun t => secantSrc_bounds t (W₁ t) (W₂ t)
  have hb6 : ∀ t, 0 ≤ m t ∧ m t ≤ 6 := fun t => ⟨(hb t).1, le_trans (hb t).2 (pEnv_bdd t).2⟩
  have hmode (k : ℕ) : ((k : ℝ) + 1) * cfFun h k = ⟪U_Lp k, mulMLp m hm hb6 (toLpC h)⟫_ℝ := by
    rw [real_inner_comm, U_Lp, inner_mulMLp_toLpC]
    change _ = ∫ t : ISet, m t * h t * UFun k t ∂mu
    have heq : (fun t : ISet => m t * h t * UFun k t) =
        fun t => nsFun W₁ t * UFun k t - nsFun W₂ t * UFun k t := by
      ext t; dsimp only [m, h]
      change secantSrc t (W₁ t) (W₂ t) * (W₁ t - W₂ t) * UFun k t = _
      rw [secantSrc_mul]; ring
    have hi1 : Integrable (fun t : ISet => nsFun W₁ t * UFun k t) mu :=
      integrable_mu_of_continuous ((continuous_ns W₁).mul (continuous_U k))
    have hi2 : Integrable (fun t : ISet => nsFun W₂ t * UFun k t) mu :=
      integrable_mu_of_continuous ((continuous_ns W₂).mul (continuous_U k))
    rw [heq, integral_sub hi1 hi2]
    change ((k : ℝ) + 1) * cfFun (W₁ - W₂) k = cfFun (nsFun W₁) k - cfFun (nsFun W₂) k
    rw [cfFun_sub_eq, ← h1 k, ← h2 k]; ring
  have hsum_e : Summable (fun k : ℕ => ((k : ℝ) + 1) * (cfFun h k) ^ 2) := by
    have hbes := orthonormal_U_Lp.inner_products_summable (mulMLp m hm hb6 (toLpC h))
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hbes
    have hmk := hmode k
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1' : ((k : ℝ) + 1) * (cfFun h k) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * (cfFun h k) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg (cfFun h k))
    rw [Real.norm_eq_abs, sq_abs, ← hmk]
    linarith [show ((k : ℝ) + 1) ^ 2 * (cfFun h k) ^ 2 = (((k : ℝ) + 1) * cfFun h k) ^ 2 by ring]
  have hhigh_mem : Memℓp (E := fun _ : ℕ => ℝ) (fun n : ℕ => Real.sqrt ((n : ℝ) + 4) * cfFun h (n + 3)) 2 := by
    refine memXHigh_of_summable_sq ?_
    have hsh := (summable_nat_add_iff 3).mpr hsum_e
    refine hsh.congr fun n => ?_
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4)]
    push_cast; ring
  let ah : XHigh := ⟨fun n => Real.sqrt ((n : ℝ) + 4) * cfFun h (n + 3), hhigh_mem⟩
  let uLo : L2Mu := ∑ i : Fin 3, cfFun h i.val • U_Lp i.val
  have hdecomp : toLpC h = uLo + (embedHigh ah).val := by
    have hmem_uLo : uLo ∈ L2H :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i.val, rfl⟩))
    have hH : toH h = ⟨uLo, hmem_uLo⟩ + embedHigh ah := by
      apply hBasis.repr.injective
      ext k
      rw [map_add, lp.coeFn_add, Pi.add_apply, hBasis_repr_apply, hBasis_repr_apply, hBasis_repr_embedHigh]
      change ⟪U_Lp k, toLpC h⟫_ℝ = ⟪U_Lp k, uLo⟫_ℝ + _
      rw [inner_toLpC_U]
      have huLo_k : ⟪U_Lp k, uLo⟫_ℝ = if hk : k < 3 then cfFun h k else 0 := by
        dsimp only [uLo]; rw [inner_sum]
        simp_rw [inner_smul_right, (orthonormal_iff_ite.mp orthonormal_U_Lp) k]
        by_cases hk : k < 3
        · rw [dif_pos hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin 3)]
          · simp
          · intro j _ hjk
            have hne : k ≠ j.val := fun he => hjk (Fin.ext he.symm)
            rw [ite_eq_right hne, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin 3)) hnot
        · rw [dif_neg hk]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [ite_eq_right (by omega : k ≠ j.val), mul_zero]
      rw [huLo_k]
      by_cases hk : k < 3
      · rw [dif_pos hk, ite_eq_left hk, add_zero]
      · rw [dif_neg hk, ite_eq_right hk, zero_add]
        change cfFun h k = Real.sqrt (((k - 3 : ℕ) : ℝ) + 4) * cfFun h (k - 3 + 3) / Real.sqrt ((k : ℝ) + 1)
        have hk3 : k - 3 + 3 = k := by omega
        have hcast : ((k - 3 : ℕ) : ℝ) + 4 = (k : ℝ) + 1 := by exact_mod_cast (by omega : k - 3 + 4 = k + 1)
        rw [hk3, hcast]
        have hpos : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hpos]
    exact congrArg Subtype.val hH
  -- Test against uLo: eLo - ⟪m uLo, uLo⟫ = ⟪m uLo, embedHigh ah⟫
  have htest_lo : (cfFun h 0) ^ 2 + 2 * (cfFun h 1) ^ 2 + 3 * (cfFun h 2) ^ 2 =
      ⟪mulMLp m hm hb6 uLo, uLo⟫_ℝ + ⟪mulMLp m hm hb6 uLo, (embedHigh ah).val⟫_ℝ := by
    have hsum3 : ∑ i : Fin 3, ((i.val : ℝ) + 1) * (cfFun h i.val) ^ 2 =
        ⟪uLo, mulMLp m hm hb6 (toLpC h)⟫_ℝ := by
      dsimp only [uLo]; rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, ← hmode i.val]; simp only [conj_trivial]; ring
    rw [Fin.sum_univ_three] at hsum3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hsum3
    rw [hdecomp, mulMLp_add, inner_add_right, ← inner_mulMLp_symm m hm hb6 uLo uLo,
      ← inner_mulMLp_symm m hm hb6 uLo (embedHigh ah).val] at hsum3
    linarith
  -- Test against embedHigh ah: ‖ah‖^2 - ⟪m (embedHigh ah), embedHigh ah⟫ = ⟪m uLo, embedHigh ah⟫
  have htest_hi : ‖ah‖ ^ 2 - ⟪mulMLp m hm hb6 (embedHigh ah).val, (embedHigh ah).val⟫_ℝ =
      ⟪mulMLp m hm hb6 uLo, (embedHigh ah).val⟫_ℝ := by
    have h1 : ‖ah‖ ^ 2 = ⟪projHighM m hm hb6 (toLpC h), ah⟫_ℝ := by
      rw [xhigh_norm_sq, xhigh_inner_eq]
      refine tsum_congr fun n => ?_
      dsimp only [projHighM, ah]
      rw [← hmode (n + 3)]
      have hcast : (((n + 3 : ℕ) : ℝ) + 1) = (n : ℝ) + 4 := by push_cast; ring
      rw [hcast]
      have hpos : Real.sqrt ((n : ℝ) + 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq : Real.sqrt ((n : ℝ) + 4) * Real.sqrt ((n : ℝ) + 4) = (n : ℝ) + 4 :=
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4)
      calc (Real.sqrt ((n : ℝ) + 4) * cfFun h (n + 3)) ^ 2
          = (Real.sqrt ((n : ℝ) + 4) * Real.sqrt ((n : ℝ) + 4)) * (cfFun h (n + 3)) ^ 2 := by ring
        _ = ((n : ℝ) + 4) * (cfFun h (n + 3)) ^ 2 := by rw [hsq]
        _ = ((n : ℝ) + 4) * cfFun h (n + 3) / Real.sqrt ((n : ℝ) + 4) *
              (Real.sqrt ((n : ℝ) + 4) * cfFun h (n + 3)) := by field_simp [hpos]
    rw [inner_projHighM, hdecomp, mulMLp_add, inner_add_left] at h1
    linarith
  have hco := high_quad_coercive m hm hb ah
  have hnn_lo := inner_mulMLp_self_nonneg m hm hb6 uLo
  set ySq := ‖(embedHigh ah).val‖ ^ 2
  have hySq_le : ySq ≤ 20 * low3Sq := by
    have h3 : (cfFun h 0) ^ 2 + 2 * (cfFun h 1) ^ 2 + 3 * (cfFun h 2) ^ 2 ≤ 3 * low3Sq := by
      dsimp only [low3Sq]; nlinarith [sq_nonneg (cfFun h 0), sq_nonneg (cfFun h 1)]
    linarith
  have horth_lo_hi : ⟪uLo, (embedHigh ah).val⟫_ℝ = 0 := by
    dsimp only [uLo]; rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_left, inner_U_embedHigh, ite_eq_left i.isLt, mul_zero]
  have hnorm_uLo : ‖uLo‖ ^ 2 = low3Sq := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [uLo]; rw [sum_inner]
    have hterm (i : Fin 3) : ⟪cfFun h i.val • U_Lp i.val, ∑ j : Fin 3, cfFun h j.val • U_Lp j.val⟫_ℝ =
        (cfFun h i.val) ^ 2 := by
      rw [inner_smul_left, inner_sum]
      simp_rw [inner_smul_right, (orthonormal_iff_ite.mp orthonormal_U_Lp) i.val]
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji
        have hne : i.val ≠ j.val := fun he => hji (Fin.ext he.symm)
        rw [ite_eq_right hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [Finset.sum_congr rfl fun i _ => hterm i, Fin.sum_univ_three]
    rfl
  have hl2_eq : (∫ t : ISet, (h t) ^ 2 ∂mu) = low3Sq + ySq := by
    rw [← norm_toLpC_sq h, hdecomp, norm_add_sq_real, horth_lo_hi, hnorm_uLo]; ring
  have heNorm_ge : low3Sq + 4 * ySq ≤ ∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2 := by
    rw [← hsum_e.sum_add_tsum_nat_add 3]
    have hlo3 : ∑ k ∈ Finset.range 3, ((k : ℝ) + 1) * (cfFun h k) ^ 2 =
        (cfFun h 0) ^ 2 + 2 * (cfFun h 1) ^ 2 + 3 * (cfFun h 2) ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    have hhi4 : 4 * ySq ≤ ∑' n : ℕ, (((n + 3 : ℕ) : ℝ) + 1) * (cfFun h (n + 3)) ^ 2 := by
      have h1 : ‖ah‖ ^ 2 = ∑' n : ℕ, (((n + 3 : ℕ) : ℝ) + 1) * (cfFun h (n + 3)) ^ 2 := by
        rw [xhigh_norm_sq]
        refine tsum_congr fun n => ?_
        dsimp only [ah]
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4)]
        push_cast; ring
      rw [← h1]
      linarith [norm_embedHigh_sq_le ah]
    have hlo_ge : low3Sq ≤ (cfFun h 0) ^ 2 + 2 * (cfFun h 1) ^ 2 + 3 * (cfFun h 2) ^ 2 := by
      dsimp only [low3Sq]; nlinarith [sq_nonneg (cfFun h 1), sq_nonneg (cfFun h 2)]
    linarith
  refine ⟨hsum_e, by linarith, ?_⟩
  rw [hl2_eq]
  have hlow_nn : 0 ≤ low3Sq := by dsimp only [low3Sq]; positivity
  have hy_nn : 0 ≤ ySq := sq_nonneg _
  have he_nn : 0 ≤ ∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2 := tsum_nonneg fun k => by positivity
  have hsq_ineq : (low3Sq + ySq) ^ 2 ≤ ((7 / 3 : ℝ) * Real.sqrt low3Sq *
      Real.sqrt (∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hlow_nn, Real.sq_sqrt he_nn]
    have hfac : (low3Sq + ySq) ^ 2 ≤ (49 / 9 : ℝ) * low3Sq * (low3Sq + 4 * ySq) := by
      have hprod : 0 ≤ (20 * low3Sq - ySq) * (2 * low3Sq + 9 * ySq) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have hge : (49 / 9 : ℝ) * low3Sq * (low3Sq + 4 * ySq) ≤
        (49 / 9 : ℝ) * low3Sq * (∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2) :=
      mul_le_mul_of_nonneg_left heNorm_ge (by positivity)
    linarith [show ((7 / 3 : ℝ) ^ 2) = 49 / 9 by norm_num]
  have hrhs_nn : 0 ≤ (7 / 3 : ℝ) * Real.sqrt low3Sq * Real.sqrt (∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2) := by
    positivity
  nlinarith

end Tf076HighBlock

