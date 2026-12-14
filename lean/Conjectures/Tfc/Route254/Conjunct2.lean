import Conjectures.Tfc.Route254.Galerkin

open MeasureTheory Real Set Filter Topology
open scoped ENNReal Polynomial

namespace Route254Helpers

noncomputable def capVal : ℝ :=
  277719101830822407068413473217364339758390514616179200088 / (2 : ℝ) ^ 192

lemma vFun_nonneg (t : ISet) : 0 ≤ vFun t := by
  dsimp only [vFun]
  linarith [t.property.1]

lemma vFun_le_one (t : ISet) : vFun t ≤ 1 := by
  dsimp only [vFun]
  linarith [t.property.2]

lemma continuous_vFun : Continuous vFun :=
  (continuous_const.add continuous_subtype_val).div_const 2

lemma UFun_zero (t : ISet) : UFun 0 t = 1 := by
  simp [UFun]

lemma UFun_one (t : ISet) : UFun 1 t = 2 * t.val := by
  simp [UFun, Polynomial.Chebyshev.U_one]

lemma vFun_eq_cheb (t : ISet) : vFun t = (1 / 2 : ℝ) * UFun 0 t + (1 / 4 : ℝ) * UFun 1 t := by
  rw [UFun_zero, UFun_one]
  dsimp only [vFun]
  ring

lemma integral_vFun_mul_U (l : ℕ) :
    ∫ t, vFun t * UFun l t ∂mu = (if l = 0 then (1 / 2 : ℝ) else if l = 1 then (1 / 4 : ℝ) else 0) := by
  have hfun : (fun t => vFun t * UFun l t) =
      fun t => (1 / 2 : ℝ) * (UFun 0 t * UFun l t) + (1 / 4 : ℝ) * (UFun 1 t * UFun l t) := by
    ext t; rw [vFun_eq_cheb]; ring
  have hUcont : ∀ m : ℕ, Continuous (UFun m) := continuous_U
  have hi0 : Integrable (fun t => (1 / 2 : ℝ) * (UFun 0 t * UFun l t)) mu :=
    integrable_mu_of_continuous (continuous_const.mul ((hUcont 0).mul (hUcont l)))
  have hi1 : Integrable (fun t => (1 / 4 : ℝ) * (UFun 1 t * UFun l t)) mu :=
    integrable_mu_of_continuous (continuous_const.mul ((hUcont 1).mul (hUcont l)))
  rw [hfun, integral_add hi0 hi1, integral_const_mul, integral_const_mul]
  change (1 / 2 : ℝ) * cfFun (UFun 0) l + (1 / 4 : ℝ) * cfFun (UFun 1) l = _
  rw [cf_U 0 l, cf_U 1 l]
  by_cases h0 : l = 0
  · subst h0; norm_num
  · by_cases h1 : l = 1
    · subst h1; norm_num
    · simp [h0, h1]

lemma integral_vFun_mu : ∫ t, vFun t ∂mu = 1 / 2 := by
  have h := integral_vFun_mul_U 0
  simp only [UFun_zero, mul_one, ↓reduceIte] at h
  exact h

/-- Elementary Cauchy-Schwarz on mu for continuous functions with nonnegative weight vFun. -/
lemma weighted_cauchy_schwarz {f g : ISet → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t, vFun t * f t * g t ∂mu) ^ 2 ≤
      (∫ t, vFun t * (f t) ^ 2 ∂mu) * (∫ t, vFun t * (g t) ^ 2 ∂mu) := by
  set A := ∫ t, vFun t * (f t) ^ 2 ∂mu
  set B := ∫ t, vFun t * f t * g t ∂mu
  set C := ∫ t, vFun t * (g t) ^ 2 ∂mu
  have hquad : ∀ s : ℝ, 0 ≤ A * s ^ 2 + 2 * B * s + C := by
    intro s
    have h1 : Integrable (fun t => vFun t * (f t) ^ 2) mu :=
      integrable_mu_of_continuous (continuous_vFun.mul (hf.pow 2))
    have h2 : Integrable (fun t => vFun t * f t * g t) mu :=
      integrable_mu_of_continuous ((continuous_vFun.mul hf).mul hg)
    have h3 : Integrable (fun t => vFun t * (g t) ^ 2) mu :=
      integrable_mu_of_continuous (continuous_vFun.mul (hg.pow 2))
    have heq : A * s ^ 2 + 2 * B * s + C =
        ∫ t, vFun t * (s * f t + g t) ^ 2 ∂mu := by
      have hfn : (fun t => vFun t * (s * f t + g t) ^ 2) =
          fun t => (s ^ 2 * (vFun t * (f t) ^ 2) + (2 * s) * (vFun t * f t * g t)) +
            vFun t * (g t) ^ 2 := by
        ext t; ring
      have h12 : Integrable (fun t => s ^ 2 * (vFun t * (f t) ^ 2) + (2 * s) * (vFun t * f t * g t)) mu :=
        (h1.const_mul (s ^ 2)).add (h2.const_mul (2 * s))
      rw [hfn, integral_add h12 h3,
        integral_add (h1.const_mul (s ^ 2)) (h2.const_mul (2 * s)),
        integral_const_mul, integral_const_mul]
      dsimp only [A, B, C]; ring
    rw [heq]
    exact integral_nonneg (fun t => mul_nonneg (vFun_nonneg t) (sq_nonneg _))
  have hA_nn : 0 ≤ A := integral_nonneg (fun t => mul_nonneg (vFun_nonneg t) (sq_nonneg _))
  have hC_nn : 0 ≤ C := integral_nonneg (fun t => mul_nonneg (vFun_nonneg t) (sq_nonneg _))
  by_cases hA : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have h := hquad (-(C + 1) / (2 * B))
      rw [hA, zero_mul, zero_add] at h
      have hmul : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by
        field_simp [hne]
      linarith
    rw [hA, hB0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA)
    have h := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Elementary Holder (4/3, 4) for continuous f on (ISet, vFun * mu):
    (∫ v f)^4 <= (∫ v)^3 * (∫ v f^4). -/
lemma weighted_holder4 {f : ISet → ℝ} (hf : Continuous f) (hf_nn : ∀ t, 0 ≤ f t) :
    (∫ t, vFun t * f t ∂mu) ^ 4 ≤
      (1 / 2 : ℝ) ^ 3 * ∫ t, vFun t * (f t) ^ 4 ∂mu := by
  have hcs1 := weighted_cauchy_schwarz (f := fun _ => (1 : ℝ)) continuous_const hf
  have hcs2 := weighted_cauchy_schwarz (f := fun _ => (1 : ℝ)) (g := fun t => (f t) ^ 2) continuous_const (hf.pow 2)
  simp only [one_pow, mul_one, integral_vFun_mu] at hcs1 hcs2
  have hpow4 : (fun t => vFun t * ((f t) ^ 2) ^ 2) = fun t => vFun t * (f t) ^ 4 := by
    ext t; ring
  rw [hpow4] at hcs2
  have hI1_nn : 0 ≤ ∫ t, vFun t * f t ∂mu :=
    integral_nonneg (fun t => mul_nonneg (vFun_nonneg t) (hf_nn t))
  have hI2_nn : 0 ≤ ∫ t, vFun t * (f t) ^ 2 ∂mu :=
    integral_nonneg (fun t => mul_nonneg (vFun_nonneg t) (sq_nonneg _))
  have h1sq : ((∫ t, vFun t * f t ∂mu) ^ 2) ^ 2 ≤
      ((1 / 2 : ℝ) * ∫ t, vFun t * (f t) ^ 2 ∂mu) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hcs1 2
  calc
    (∫ t, vFun t * f t ∂mu) ^ 4
      = ((∫ t, vFun t * f t ∂mu) ^ 2) ^ 2 := by ring
    _ ≤ (1 / 2 : ℝ) ^ 2 * (∫ t, vFun t * (f t) ^ 2 ∂mu) ^ 2 := by
        linarith [show ((1 / 2 : ℝ) * ∫ t, vFun t * (f t) ^ 2 ∂mu) ^ 2 =
          (1 / 2 : ℝ) ^ 2 * (∫ t, vFun t * (f t) ^ 2 ∂mu) ^ 2 by ring]
    _ ≤ (1 / 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) * ∫ t, vFun t * (f t) ^ 4 ∂mu) :=
        mul_le_mul_of_nonneg_left hcs2 (by positivity)
    _ = (1 / 2 : ℝ) ^ 3 * ∫ t, vFun t * (f t) ^ 4 ∂mu := by ring

lemma capVal_ge : (4 / 100 : ℝ) ≤ capVal := by
  dsimp only [capVal]
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) (by positivity)]
  have hnat : 4 * 2 ^ 192 ≤ 277719101830822407068413473217364339758390514616179200088 * 100 := by decide
  exact_mod_cast hnat

lemma conjunct2_holder {cap : ℝ} (hcap : (4 / 100 : ℝ) ≤ cap)
    {e : ℝ} (he1 : 1 / 5 ≤ e) (he2 : e ≤ 1 / 4) (m : ℕ) (p : Fin m → ℝ) :
    let x := fun i : ℕ => if i = 0 then (5 / 2 : ℝ) * e ^ 3 else if i = 1 then (5 / 8 : ℝ) * e ^ 3 else 0
    let P := fun t : ISet => ∑ i : Fin m, p i * UFun i t
    (∑ i : Fin m, p i * ((i : ℝ) + 1) * x i) ≤
      5 * cap ^ (3 / 4 : ℝ) * (∫ t, vFun t * (max (P t) 0) ^ 4 ∂mu) ^ (1 / 4 : ℝ) := by
  intro x P
  have hUcont : ∀ l : ℕ, Continuous (UFun l) := continuous_U
  have hPcont : Continuous P := continuous_finsetSum _ (fun i _ => continuous_const.mul (hUcont i.val))
  have hsum_eq : (∑ i : Fin m, p i * ((i : ℝ) + 1) * x i) =
      5 * e ^ 3 * ∫ t, vFun t * P t ∂mu := by
    have hmul : (fun t => vFun t * P t) = fun t => ∑ i : Fin m, p i * (vFun t * UFun i t) := by
      ext t; dsimp only [P]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    have hint_t : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        Integrable (fun t : ISet => p i * (vFun t * UFun i.val t)) mu :=
      fun i _ => integrable_mu_of_continuous (continuous_const.mul (continuous_vFun.mul (hUcont i.val)))
    rw [hmul, integral_finsetSum Finset.univ hint_t, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul, integral_vFun_mul_U i.val]
    dsimp only [x]
    by_cases h0 : i.val = 0
    · rw [h0]; simp; ring
    · by_cases h1 : i.val = 1
      · rw [h1]; simp; ring
      · simp [h0, h1]
  have hpos_le : ∫ t, vFun t * P t ∂mu ≤ ∫ t, vFun t * max (P t) 0 ∂mu := by
    refine integral_mono
      (integrable_mu_of_continuous (continuous_vFun.mul hPcont))
      (integrable_mu_of_continuous (continuous_vFun.mul (hPcont.max continuous_const)))
      (fun t => mul_le_mul_of_nonneg_left (le_max_left _ _) (vFun_nonneg t))
  have he_nn : 0 ≤ e := by linarith
  have h4 := weighted_holder4 (hPcont.max continuous_const) (fun t => le_max_right _ _)
  set J := ∫ t, vFun t * max (P t) 0 ∂mu
  set Q := ∫ t, vFun t * (max (P t) 0) ^ 4 ∂mu
  have hJ_nn : 0 ≤ J := integral_nonneg (fun t => mul_nonneg (vFun_nonneg t) (le_max_right _ _))
  have hQ_nn : 0 ≤ Q := integral_nonneg (fun t => mul_nonneg (vFun_nonneg t) (by positivity))
  have hcap_pos : 0 < cap := by linarith
  have he4_le : (1 / 2 : ℝ) ^ 3 * (e ^ 3) ^ 4 ≤ cap ^ 3 := by
    have h1 : e ^ 12 ≤ (1 / 4 : ℝ) ^ 12 := pow_le_pow_left₀ he_nn he2 12
    have h2 : (1 / 2 : ℝ) ^ 3 * (1 / 4 : ℝ) ^ 12 ≤ (4 / 100 : ℝ) ^ 3 := by norm_num
    have h3 : (4 / 100 : ℝ) ^ 3 ≤ cap ^ 3 := pow_le_pow_left₀ (by norm_num) hcap 3
    linarith [show (e ^ 3) ^ 4 = e ^ 12 by ring]
  have hJ4_le : (5 * e ^ 3 * J) ^ 4 ≤
      (5 * cap ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ)) ^ 4 := by
    have hrhs_pow : (5 * cap ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ)) ^ 4 =
        5 ^ 4 * cap ^ 3 * Q := by
      have hcap4 : (cap ^ (3 / 4 : ℝ)) ^ 4 = cap ^ 3 := by
        rw [← Real.rpow_natCast (cap ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hcap_pos.le]
        norm_num
      have hQ4 : (Q ^ (1 / 4 : ℝ)) ^ 4 = Q := by
        rw [← Real.rpow_natCast (Q ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hQ_nn]
        norm_num
      calc
        (5 * cap ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ)) ^ 4
          = 5 ^ 4 * (cap ^ (3 / 4 : ℝ)) ^ 4 * (Q ^ (1 / 4 : ℝ)) ^ 4 := by ring
        _ = 5 ^ 4 * cap ^ 3 * Q := by rw [hcap4, hQ4]
    rw [hrhs_pow]
    calc
      (5 * e ^ 3 * J) ^ 4
        = 5 ^ 4 * (e ^ 3) ^ 4 * J ^ 4 := by ring
      _ ≤ 5 ^ 4 * (e ^ 3) ^ 4 * ((1 / 2 : ℝ) ^ 3 * Q) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 5 ^ 4 * ((1 / 2 : ℝ) ^ 3 * (e ^ 3) ^ 4) * Q := by ring
      _ ≤ 5 ^ 4 * cap ^ 3 * Q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he4_le (by positivity)) hQ_nn
  have hfinal : 5 * e ^ 3 * J ≤ 5 * cap ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) := by
    have hL_nn : 0 ≤ 5 * e ^ 3 * J := by positivity
    have hR_nn : 0 ≤ 5 * cap ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) := by positivity
    by_contra hlt
    push Not at hlt
    have : (5 * cap ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ)) ^ 4 < (5 * e ^ 3 * J) ^ 4 :=
      pow_lt_pow_left₀ hlt hR_nn (by decide)
    linarith
  calc
    (∑ i : Fin m, p i * ((i : ℝ) + 1) * x i)
      = 5 * e ^ 3 * ∫ t, vFun t * P t ∂mu := hsum_eq
    _ ≤ 5 * e ^ 3 * J := mul_le_mul_of_nonneg_left hpos_le (by positivity)
    _ ≤ 5 * cap ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) := hfinal

lemma conjunct2_residual_neg {k : ℕ} (hk5 : 5 ≤ k) (hk7 : k ≤ 7)
    {e : ℝ} (he1 : 1 / 5 ≤ e) (he2 : e ≤ 1 / 4) :
    let x := fun i : ℕ => if i = 0 then (5 / 2 : ℝ) * e ^ 3 else if i = 1 then (5 / 8 : ℝ) * e ^ 3 else 0
    residualK k (fun i : Fin k => x i.val) ⟨0, by omega⟩ < 0 := by
  intro x
  set c : Fin k → ℝ := fun i => x i.val
  set W : FieldT := fieldK k c
  have hG : graphK k c W := fieldK_spec hk5 hk7 c
  have hP := parseval_field W
  have hns_cont : Continuous (nsFun W) := continuous_ns W
  -- Bound ∑_{l < k} (cf W l)^2 = (425/64) * e^6
  have hlow : ∑ l ∈ Finset.range k, (cfFun W l) ^ 2 = (425 / 64 : ℝ) * e ^ 6 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h01 : ∀ i : Fin k, (cfFun W i.val) ^ 2 =
        if i.val = 0 then ((5 / 2 : ℝ) * e ^ 3) ^ 2 else if i.val = 1 then ((5 / 8 : ℝ) * e ^ 3) ^ 2 else 0 := by
      intro i
      rw [hG.1 i]
      dsimp only [c, x]
      split_ifs <;> norm_num
    simp_rw [h01]
    have hk2 : 2 ≤ k := by omega
    rw [Fin.sum_univ_eq_sum_range (fun l =>
      if l = 0 then ((5 / 2 : ℝ) * e ^ 3) ^ 2 else if l = 1 then ((5 / 8 : ℝ) * e ^ 3) ^ 2 else 0)]
    have hsplit : Finset.range k = insert 0 (insert 1 ((Finset.range k).erase 0 |>.erase 1)) := by
      ext l
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
      constructor
      · intro hl
        by_cases h0 : l = 0
        · exact Or.inl h0
        · by_cases h1 : l = 1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨h1, h0, hl⟩)
      · rintro (rfl | rfl | ⟨_, _, hl⟩) <;> omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest : ∑ l ∈ ((Finset.range k).erase 0).erase 1,
        (if l = 0 then ((5 / 2 : ℝ) * e ^ 3) ^ 2 else if l = 1 then ((5 / 8 : ℝ) * e ^ 3) ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun l hl => ?_)
      simp only [Finset.mem_erase] at hl
      rw [if_neg hl.2.1, if_neg hl.1]
    rw [hrest]
    simp only [↓reduceIte, one_ne_zero, add_zero]
    ring
  -- Bound tail ∑_{l ≥ k} (cf W l)^2 <= (289/324) * ∫ W^2 dmu
  have htail_le : ∀ M : ℕ, k ≤ M →
      ∑ l ∈ Finset.Ico k M, (cfFun W l) ^ 2 ≤ (289 / 324 : ℝ) * ∫ t, (W t) ^ 2 ∂mu := by
    intro M hM
    have hstep1 : ∑ l ∈ Finset.Ico k M, (cfFun W l) ^ 2 ≤
        (1 / 36 : ℝ) * ∑ l ∈ Finset.range M, (cfFun (nsFun W) l) ^ 2 := by
      have h1 : ∑ l ∈ Finset.Ico k M, (cfFun W l) ^ 2 ≤
          ∑ l ∈ Finset.Ico k M, (1 / 36 : ℝ) * (cfFun (nsFun W) l) ^ 2 := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        have hlk : k ≤ l := (Finset.mem_Ico.mp hl).1
        have heq := hG.2 l hlk
        have hge : (6 : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ l + 1)
        have hsq : (36 : ℝ) * (cfFun W l) ^ 2 ≤ (cfFun (nsFun W) l) ^ 2 := by
          rw [← heq, mul_pow]
          have h36 : (36 : ℝ) ≤ ((l : ℝ) + 1) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (cfFun W l)]
        linarith
      rw [← Finset.mul_sum] at h1
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun l hl => Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2) (fun _ _ _ => sq_nonneg _)
    have hbes := bessel_cf (nsFun W) hns_cont M
    have hns_l2 : ∫ t, (nsFun W t) ^ 2 ∂mu ≤ (289 / 9 : ℝ) * ∫ t, (W t) ^ 2 ∂mu := by
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_mu_of_continuous (hns_cont.pow 2))
        (integrable_mu_of_continuous (continuous_const.mul (W.continuous.pow 2)))
        (fun t => ?_)
      have h := abs_src_le t (W t)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      linarith
    linarith
  have hsum_le : ∀ M : ℕ, k ≤ M →
      ∑ l ∈ Finset.range M, (cfFun W l) ^ 2 ≤
        (425 / 64 : ℝ) * e ^ 6 + (289 / 324 : ℝ) * ∫ t, (W t) ^ 2 ∂mu := by
    intro M hM
    rw [← Finset.sum_range_add_sum_Ico _ hM, hlow]
    linarith [htail_le M hM]
  have htsum_le : (∑' l : ℕ, (cfFun W l) ^ 2) ≤
      (425 / 64 : ℝ) * e ^ 6 + (289 / 324 : ℝ) * ∫ t, (W t) ^ 2 ∂mu := by
    refine le_of_tendsto hP.1.hasSum.tendsto_sum_nat ?_
    filter_upwards [eventually_ge_atTop k] with M hM
    exact hsum_le M hM
  rw [hP.2] at htsum_le
  have hl2_bd : ∫ t, (W t) ^ 2 ∂mu ≤ (324 / 35 : ℝ) * ((425 / 64 : ℝ) * e ^ 6) := by
    linarith
  -- Now bound cfFun (nsFun W) 0 <= (5/2) * ∫ W^2 dmu < (5/2) * e^3 = c 0
  have hcf0_le : cfFun (nsFun W) 0 ≤ (5 / 2 : ℝ) * ∫ t, (W t) ^ 2 ∂mu := by
    dsimp only [cfFun]
    simp_rw [UFun_zero, mul_one]
    rw [← integral_const_mul]
    refine integral_mono
      (integrable_mu_of_continuous hns_cont)
      (integrable_mu_of_continuous (continuous_const.mul (W.continuous.pow 2)))
      (fun t => le_trans (le_abs_self _) (abs_src_le_five_halves_sq t (W t)))
  have hfinal : cfFun (nsFun W) 0 < (5 / 2 : ℝ) * e ^ 3 := by
    have he_pos : 0 < e := by linarith
    have he3_pos : 0 < e ^ 3 := pow_pos he_pos 3
    have he3_le : e ^ 3 ≤ 1 / 64 := by
      calc e ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ he_pos.le he2 3
        _ = 1 / 64 := by norm_num
    have hprod : (5 / 2 : ℝ) * ((324 / 35 : ℝ) * ((425 / 64 : ℝ) * e ^ 6)) < (5 / 2 : ℝ) * e ^ 3 := by
      have hfac : (324 / 35 : ℝ) * (425 / 64 : ℝ) * e ^ 3 < 1 := by nlinarith
      have hrew : (5 / 2 : ℝ) * ((324 / 35 : ℝ) * ((425 / 64 : ℝ) * e ^ 6)) =
          ((5 / 2 : ℝ) * e ^ 3) * ((324 / 35 : ℝ) * (425 / 64 : ℝ) * e ^ 3) := by ring
      rw [hrew]
      nlinarith
    linarith
  dsimp only [residualK]
  change cfFun (nsFun W) 0 / ((0 : ℝ) + 1) - c ⟨0, by omega⟩ < 0
  have hc0 : c ⟨0, by omega⟩ = (5 / 2 : ℝ) * e ^ 3 := by dsimp only [c, x]; simp
  rw [hc0]
  linarith

theorem route254_conjunct2 :
    ∀ e : ℝ, 1 / 5 ≤ e → e ≤ 1 / 4 →
      let x := fun i : ℕ => if i = 0 then (5 / 2 : ℝ) * e ^ 3 else if i = 1 then (5 / 8 : ℝ) * e ^ 3 else 0
      (∀ (m : ℕ) (p : Fin m → ℝ), let P := fun t : ISet => ∑ i : Fin m, p i * UFun i t
        (∑ i : Fin m, p i * ((i : ℝ) + 1) * x i) ≤
          5 * capVal ^ (3 / 4 : ℝ) * (∫ t, vFun t * (max (P t) 0) ^ 4 ∂mu) ^ (1 / 4 : ℝ)) ∧
      residualK 7 (fun i : Fin 7 => x i.val) 0 < 0 ∧
      residualK 5 (fun i : Fin 5 => x i.val) 0 < 0 := by
  intro e he1 he2
  refine ⟨fun m p => conjunct2_holder capVal_ge he1 he2 m p,
    conjunct2_residual_neg (k := 7) (by omega) (by omega) he1 he2,
    conjunct2_residual_neg (k := 5) (by omega) (by omega) he1 he2⟩

end Route254Helpers
