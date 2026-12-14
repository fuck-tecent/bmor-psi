import Conjectures.Tfc.Route251.Part3Kzonal
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace TfcRoute251

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

section GraphAndSmooth

def graph (k : ℕ) (c : Fin k → ℝ) (W : Field) : Prop :=
  (∀ i : Fin k, cf W i = c i) ∧ (∀ j : ℕ, k ≤ j → ((j : ℝ) + 1) * cf W j = cf (ns W) j)

def field (k : ℕ) (c : Fin k → ℝ) : Field :=
  Classical.epsilon (graph k c)

def residual (k : ℕ) (c : Fin k → ℝ) (i : Fin k) : ℝ :=
  cf (ns (field k c)) i / ((i : ℝ) + 1) - c i

def nsC (W : Field) : Field :=
  ⟨fun t => src t (W t), continuous_src.comp (continuous_id.prodMk W.continuous)⟩

lemma chebBasis_apply_toLp (j : ℕ) :
    chebBasis j = ContinuousMap.toLp 2 μI ℝ (UCont j) := by
  rw [chebBasis_apply]
  rfl

lemma norm_toLp_le (f : Field) : ‖ContinuousMap.toLp 2 μI ℝ f‖ ≤ ‖f‖ := by
  have hle := Lp.norm_le_of_ae_bound (μ := μI) (p := 2) (norm_nonneg f)
    (by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) f] with t ht
      rw [ht]; exact ContinuousMap.norm_coe_le_norm f t)
  simp only [measureUnivNNReal, μI_univ, ENNReal.toNNReal_one, NNReal.coe_one,
    Real.one_rpow, one_mul] at hle
  exact hle

lemma continuous_toLp : Continuous (ContinuousMap.toLp 2 μI ℝ : Field → Lp ℝ 2 μI) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  exact norm_toLp_le (f - g)

lemma cheb_sq_sum_eq_norm_sq (w : Lp ℝ 2 μI) :
    Summable (fun j : ℕ => (chebBasis.repr w j) ^ 2) ∧
    ∑' j : ℕ, (chebBasis.repr w j) ^ 2 = ‖w‖ ^ 2 := by
  have hsumm : Summable (fun j : ℕ => (chebBasis.repr w j) ^ 2) := by
    have h : Memℓp (chebBasis.repr w) 2 := (chebBasis.repr w).property
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
  refine ⟨hsumm, ?_⟩
  have hpar := chebBasis.repr.norm_map w
  rw [← hpar, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
  have hnn : 0 ≤ ∑' j : ℕ, (chebBasis.repr w j) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num

lemma toLp_nsC (W : Field) :
    ContinuousMap.toLp 2 μI ℝ (nsC W) = nsLp (ContinuousMap.toLp 2 μI ℝ W) := by
  apply Lp.ext
  have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) (nsC W)
  have h2 := ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) W
  have h3 := (memLp_src_comp (g := ContinuousMap.toLp 2 μI ℝ W)).coeFn_toLp
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
  change (ContinuousMap.toLp 2 μI ℝ (nsC W) : I → ℝ) t =
    (memLp_src_comp.toLp (fun s : I => src s ((ContinuousMap.toLp 2 μI ℝ W : I → ℝ) s)) : I → ℝ) t
  rw [ht1, ht3, ht2]; rfl

def lowPolyC (c : Fin 5 → ℝ) : Field :=
  ∑ i : Fin 5, c i • UCont i.val

def lowPolyCLM : (Fin 5 → ℝ) →L[ℝ] Field :=
  LinearMap.toContinuousLinearMap
    { toFun := lowPolyC
      map_add' := fun c₁ c₂ => by
        ext t; simp [lowPolyC, Finset.sum_add_distrib, add_smul]
      map_smul' := fun a c => by
        ext t; simp [lowPolyC, Finset.mul_sum, mul_assoc] }

lemma toLp_lowPolyC (c : Fin 5 → ℝ) :
    ContinuousMap.toLp 2 μI ℝ (lowPolyC c) = lowPolyLp c := by
  dsimp only [lowPolyC, lowPolyLp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]; rfl

def cfCLM (l : ℕ) : Field →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => cf g l
      map_add' := fun g₁ g₂ => by
        unfold cf
        have heq : (fun t : I => (g₁ + g₂) t * UFun l t) = fun t => g₁ t * UFun l t + g₂ t * UFun l t := by
          funext t; rw [ContinuousMap.add_apply, add_mul]
        rw [heq]
        exact integral_add
          ((g₁.continuous.mul (UCont l).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((g₂.continuous.mul (UCont l).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun a g => by
        unfold cf
        have heq : (fun t : I => (a • g) t * UFun l t) = fun t => a * (g t * UFun l t) := by
          funext t; rw [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
        rw [heq, integral_const_mul]; rfl }
    ‖UCont l‖
    (fun g => by
      rw [Real.norm_eq_abs]; unfold cf
      calc |∫ t : I, g t * UFun l t ∂μI|
          ≤ ∫ t : I, |g t * UFun l t| ∂μI := abs_integral_le_integral_abs
        _ ≤ ∫ _ : I, ‖UCont l‖ * ‖g‖ ∂μI := by
            refine integral_mono
              ((g.continuous.mul (UCont l).continuous).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun t => ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul (ContinuousMap.norm_coe_le_norm (UCont l) t)
              (ContinuousMap.norm_coe_le_norm g t) (abs_nonneg _) (norm_nonneg _)
        _ = ‖UCont l‖ * ‖g‖ := by simp)

lemma cfCLM_apply (l : ℕ) (g : Field) : cfCLM l g = cf g l := rfl

lemma cf_lowPolyC (c : Fin 5 → ℝ) (j : ℕ) :
    cf (lowPolyC c) j = if h : j < 5 then c ⟨j, h⟩ else 0 := by
  rw [← cfCLM_apply]
  dsimp only [lowPolyC]
  rw [map_sum]
  have hterm : ∀ i : Fin 5, cfCLM j (c i • UCont i.val) = if i.val = j then c i else 0 := by
    intro i
    rw [map_smul, smul_eq_mul, cfCLM_apply]
    change c i * cf (UCont i.val) j = _
    have hU : cf (UCont i.val) j = if i.val = j then 1 else 0 := integral_U_mul_U i.val j
    rw [hU]; split_ifs <;> ring
  simp_rw [hterm]
  by_cases hj : j < 5
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hne
      have : i.val ≠ j := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [show i.val ≠ j by omega]

def projLow5C : Field →L[ℝ] Field :=
  ∑ i : Fin 5, ((1 / ((i.val : ℝ) + 1)) • cfCLM i.val).smulRight (UCont i.val)

def T5C : Field →L[ℝ] Field :=
  KzonalCLM - projLow5C

lemma cf_T5C_lt (g : Field) {j : ℕ} (hj : j < 5) : cf (T5C g) j = 0 := by
  rw [← cfCLM_apply]
  change cfCLM j (KzonalCLM g - projLow5C g) = 0
  rw [map_sub, cfCLM_apply, cf_Kzonal g j]
  have h3 : cfCLM j (projLow5C g) = cf g j / ((j : ℝ) + 1) := by
    dsimp only [projLow5C]
    rw [ContinuousLinearMap.sum_apply, map_sum]
    have hterm : ∀ i : Fin 5,
        cfCLM j ((((1 / ((i.val : ℝ) + 1)) • cfCLM i.val).smulRight (UCont i.val)) g) =
          if i.val = j then cf g j / ((j : ℝ) + 1) else 0 := by
      intro i
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        map_smul, cfCLM_apply]
      have hU : cf (UCont i.val) j = if i.val = j then 1 else 0 := integral_U_mul_U i.val j
      rw [hU]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hterm]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hne
      have : i.val ≠ j := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h3, sub_self]

lemma cf_T5C_ge (g : Field) {j : ℕ} (hj : 5 ≤ j) : cf (T5C g) j = cf g j / ((j : ℝ) + 1) := by
  rw [← cfCLM_apply]
  change cfCLM j (KzonalCLM g - projLow5C g) = _
  rw [map_sub, cfCLM_apply, cf_Kzonal g j]
  have h3 : cfCLM j (projLow5C g) = 0 := by
    dsimp only [projLow5C]
    rw [ContinuousLinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      map_smul, cfCLM_apply]
    have hU : cf (UCont i.val) j = 0 := by
      change ∫ t : I, UFun i.val t * UFun j t ∂μI = 0
      rw [integral_U_mul_U]; simp [show i.val ≠ j by omega]
    rw [hU, mul_zero]
  rw [h3, sub_zero]

lemma toLp_T5C (g : Field) :
    ContinuousMap.toLp 2 μI ℝ (T5C g) = T5 (ContinuousMap.toLp 2 μI ℝ g) := by
  apply chebBasis.repr.injective
  ext j
  rw [← cf_cont_eq_repr (T5C g) j, T5_repr]
  by_cases hj : j < 5
  · simp only [hj, ↓reduceIte]
    exact cf_T5C_lt g hj
  · have hge : 5 ≤ j := by omega
    simp only [hj, ↓reduceIte]
    rw [cf_T5C_ge g hge, ← cf_cont_eq_repr g j]

lemma L1_le_L4_μI (g : Field) :
    ∫ x : I, |g x| ∂μI ≤ (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) := by
  have hpq : Real.HolderConjugate ((4 : ℝ) / 3) 4 := by constructor <;> norm_num
  have h1 : AEMeasurable (fun _ : I => (1 : ℝ≥0∞)) μI := measurable_const.aemeasurable
  have h2 : AEMeasurable (fun x : I => ENNReal.ofReal |g x|) μI :=
    (ENNReal.measurable_ofReal.comp g.continuous.abs.measurable).aemeasurable
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μI hpq h1 h2
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, μI_univ] at hhold
  have hpow : (fun x : I => (ENNReal.ofReal |g x|) ^ (4 : ℝ)) = fun x => ENNReal.ofReal (|g x| ^ 4) := by
    funext x
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg _)]
  rw [hpow] at hhold
  have hint1 : Integrable (fun x : I => |g x|) μI :=
    g.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint4 : Integrable (fun x : I => |g x| ^ 4) μI :=
    (g.continuous.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun _ => abs_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hint4 (ae_of_all _ fun _ => by positivity),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)] at hhold
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hhold

lemma T5C_L4_bound :
    ∃ CT5 : ℝ, 0 < CT5 ∧ ∀ g : Field,
      ‖T5C g‖ ≤ CT5 * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) := by
  obtain ⟨C4, hC4_pos, hC4⟩ := Kzonal_L4_bound
  let C_low : ℝ := ∑ i : Fin 5, ‖UCont i.val‖ ^ 2
  refine ⟨C4 + C_low, by positivity, fun g => ?_⟩
  have hK : ‖KzonalCLM g‖ ≤ C4 * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    change |Kzonal g t| ≤ _
    exact hC4 g t
  have hP : ‖projLow5C g‖ ≤ C_low * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) := by
    dsimp only [projLow5C]
    rw [ContinuousLinearMap.sum_apply]
    calc ‖∑ i : Fin 5, (((1 / ((i.val : ℝ) + 1)) • cfCLM i.val).smulRight (UCont i.val)) g‖
        ≤ ∑ i : Fin 5, ‖(((1 / ((i.val : ℝ) + 1)) • cfCLM i.val).smulRight (UCont i.val)) g‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin 5, ‖UCont i.val‖ ^ 2 * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
            smul_eq_mul, norm_smul, Real.norm_eq_abs, cfCLM_apply]
          have hcf_le : |cf g i.val| ≤ ‖UCont i.val‖ * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) := by
            unfold cf
            calc |∫ t : I, g t * UFun i.val t ∂μI|
                ≤ ∫ t : I, |g t * UFun i.val t| ∂μI := abs_integral_le_integral_abs
              _ ≤ ∫ t : I, ‖UCont i.val‖ * |g t| ∂μI := by
                  refine integral_mono
                    ((g.continuous.mul (UCont i.val).continuous).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                    (g.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) |>.const_mul _) fun t => ?_
                  rw [abs_mul, mul_comm]
                  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (UCont i.val) t) (abs_nonneg _)
              _ = ‖UCont i.val‖ * ∫ t : I, |g t| ∂μI := integral_const_mul _ _
              _ ≤ ‖UCont i.val‖ * (∫ t : I, |g t| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) :=
                  mul_le_mul_of_nonneg_left (L1_le_L4_μI g) (norm_nonneg _)
          have hinv_le : |1 / ((i.val : ℝ) + 1)| ≤ 1 := by
            rw [abs_of_pos (by positivity)]
            exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i.val]) (by positivity)
          rw [abs_mul]
          have h1 : |1 / ((i.val : ℝ) + 1)| * |cf g i.val| ≤ |cf g i.val| := by
            nlinarith [abs_nonneg (cf g i.val)]
          have h2 : |1 / ((i.val : ℝ) + 1)| * |cf g i.val| * ‖UCont i.val‖ ≤
              ‖UCont i.val‖ * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) * ‖UCont i.val‖ :=
            mul_le_mul_of_nonneg_right (h1.trans hcf_le) (norm_nonneg _)
          linarith [show ‖UCont i.val‖ * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) * ‖UCont i.val‖ =
            ‖UCont i.val‖ ^ 2 * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) by ring]
      _ = C_low * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) := by rw [← Finset.sum_mul]
  have hsub : ‖T5C g‖ ≤ ‖KzonalCLM g‖ + ‖projLow5C g‖ := norm_sub_le _ _
  linarith [show (C4 + C_low) * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) =
    C4 * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) + C_low * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) by ring]

lemma eq_of_toLp_eq {W₁ W₂ : Field}
    (h : ContinuousMap.toLp 2 μI ℝ W₁ = ContinuousMap.toLp 2 μI ℝ W₂) : W₁ = W₂ := by
  have hae : (fun t : I => W₁ t) =ᵐ[μI] (fun t : I => W₂ t) := by
    have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) W₁
    have h2 := ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) W₂
    filter_upwards [h1, h2] with t ht1 ht2
    rw [← ht1, ← ht2, h]
  by_contra hne
  have hne_pt : ∃ t₀ : I, W₁ t₀ ≠ W₂ t₀ := by
    by_contra hall; push Not at hall; exact hne (ContinuousMap.ext hall)
  obtain ⟨t₀, ht₀⟩ := hne_pt
  have hopen : IsOpen {t : I | W₁ t ≠ W₂ t} := isOpen_ne_fun W₁.continuous W₂.continuous
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨ε, hε, hball⟩ := hopen t₀ ht₀
  have hex : ∃ a b : ℝ, -1 < a ∧ a < b ∧ b < 1 ∧
      ∀ t : I, t.val ∈ Set.Icc a b → W₁ t ≠ W₂ t := by
    by_cases hpos : t₀.val ≤ 0
    · let δ := min (ε / 2) (1 / 2)
      have hδ : 0 < δ := by positivity
      refine ⟨t₀.val + δ / 4, t₀.val + δ / 2, by linarith [t₀.property.1], by linarith,
        by linarith [min_le_right (ε / 2) (1 / 2)], fun t ht => ?_⟩
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hδe : δ ≤ ε / 2 := min_le_left _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · push Not at hpos
      let δ := min (ε / 2) (1 / 2)
      have hδ : 0 < δ := by positivity
      refine ⟨t₀.val - δ / 2, t₀.val - δ / 4, by linarith [min_le_right (ε / 2) (1 / 2)],
        by linarith, by linarith [t₀.property.2], fun t ht => ?_⟩
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hδe : δ ≤ ε / 2 := min_le_left _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨a, b, ha1, hab, hb1, hne_ab⟩ := hex
  have hzero : μI {t : I | W₁ t ≠ W₂ t} = 0 := ae_iff.mp hae
  have hsub : {t : I | t.val ∈ Set.Icc a b} ⊆ {t : I | W₁ t ≠ W₂ t} := fun t ht => hne_ab t ht
  have hab_zero : μI {t : I | t.val ∈ Set.Icc a b} = 0 := measure_mono_null hsub hzero
  let S : Set I := {t : I | t.val ∈ Set.Icc a b}
  have hS_meas : MeasurableSet S := measurableSet_Icc.preimage measurable_subtype_coe
  have hdens_lb : ∃ c0 : ℝ, 0 < c0 ∧ ∀ t ∈ S, c0 ≤ (2 / Real.pi) * Real.sqrt (1 - t.val ^ 2) := by
    let m : ℝ := max (|a|) (|b|)
    have hm_lt : m < 1 := by
      simp only [m, max_lt_iff, abs_lt]
      exact ⟨⟨ha1, by linarith⟩, ⟨by linarith, hb1⟩⟩
    have h1m : 0 < 1 - m ^ 2 := by
      have hm_nn : 0 ≤ m := le_trans (abs_nonneg a) (le_max_left _ _)
      nlinarith
    refine ⟨(2 / Real.pi) * Real.sqrt (1 - m ^ 2), by positivity, fun t ht => ?_⟩
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    have ht_abs : |t.val| ≤ m := by
      rw [abs_le]
      have ha_le : -m ≤ a := by have := le_max_left |a| |b|; have := neg_abs_le a; linarith
      have hb_le : b ≤ m := by have := le_max_right |a| |b|; have := le_abs_self b; linarith
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsq : t.val ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs t.val]; exact pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
    linarith
  obtain ⟨c0, hc0_pos, hc0⟩ := hdens_lb
  have hpos_meas : 0 < μI S := by
    unfold μI
    rw [withDensity_apply _ hS_meas]
    have hmono : ∫⁻ _ in S, ENNReal.ofReal c0 ∂((volume : Measure ℝ).comap Subtype.val) ≤
        ∫⁻ t in S, ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - t.val ^ 2)) ∂((volume : Measure ℝ).comap Subtype.val) :=
      setLIntegral_mono_ae' hS_meas (ae_of_all _ fun t ht => ENNReal.ofReal_le_ofReal (hc0 t ht))
    rw [setLIntegral_const] at hmono
    have hvol_S : ((volume : Measure ℝ).comap Subtype.val) S = ENNReal.ofReal (b - a) := by
      rw [Measure.comap_apply Subtype.val Subtype.val_injective (fun s hs => measurableSet_Icc.subtype_image hs) _ hS_meas]
      have himg : Subtype.val '' S = Set.Icc a b := by
        ext x; constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hx; exact ⟨⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩, hx, rfl⟩
      rw [himg, Real.volume_Icc]
    rw [hvol_S, ← ENNReal.ofReal_mul hc0_pos.le] at hmono
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hc0_pos (sub_pos.mpr hab))) hmono
  rw [hab_zero] at hpos_meas
  exact lt_irrefl 0 hpos_meas

lemma continuous_L4_le_of_cheb_tail (W : Field) {S : ℝ} (hS_nn : 0 ≤ S)
    (hS : ∀ N : ℕ, ∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℝ) * cf W j) ^ 2 ≤ S) :
    ∫ x : I, |W x| ^ 4 ∂μI ≤ (Real.pi ^ 4 / 8) * S ^ 2 := by
  let a : ℕ → ℝ := fun j => cf W j
  let WN : ℕ → Field := fun N => ∑ j ∈ Finset.range N, a j • UCont j
  have hL2_lim : Tendsto (fun N => ContinuousMap.toLp 2 μI ℝ (WN N)) atTop
      (𝓝 (ContinuousMap.toLp 2 μI ℝ W)) := by
    have hseq := (chebBasis.hasSum_repr (ContinuousMap.toLp 2 μI ℝ W)).tendsto_sum_nat
    have heq : (fun N => ∑ j ∈ Finset.range N, chebBasis.repr (ContinuousMap.toLp 2 μI ℝ W) j • chebBasis j) =
        fun N => ContinuousMap.toLp 2 μI ℝ (WN N) := by
      funext N; dsimp only [WN, a]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← cf_cont_eq_repr W j, chebBasis_apply_toLp]
    rwa [heq] at hseq
  have hex_sub : ∃ φ : ℕ → ℕ, ∀ k : ℕ,
      ‖ContinuousMap.toLp 2 μI ℝ (WN (φ k)) - ContinuousMap.toLp 2 μI ℝ W‖ ≤ (1 / 2 : ℝ) ^ k := by
    have hconv : ∀ k : ℕ, ∃ N : ℕ,
        ‖ContinuousMap.toLp 2 μI ℝ (WN N) - ContinuousMap.toLp 2 μI ℝ W‖ ≤ (1 / 2 : ℝ) ^ k := by
      intro k
      rw [Metric.tendsto_atTop] at hL2_lim
      obtain ⟨N, hN⟩ := hL2_lim ((1 / 2 : ℝ) ^ k) (by positivity)
      exact ⟨N, by rw [← dist_eq_norm]; exact (hN N le_rfl).le⟩
    exact ⟨fun k => Classical.choose (hconv k), fun k => Classical.choose_spec (hconv k)⟩
  obtain ⟨φ, hφ⟩ := hex_sub
  have hae_tendsto : ∀ᵐ t ∂μI, Tendsto (fun k => WN (φ k) t) atTop (𝓝 (W t)) := by
    have hterm_le : ∀ k : ℕ,
        ∫⁻ t : I, ENNReal.ofReal ((WN (φ k) t - W t) ^ 2) ∂μI ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
      intro k
      have hsub : ContinuousMap.toLp 2 μI ℝ (WN (φ k) - W) =
          ContinuousMap.toLp 2 μI ℝ (WN (φ k)) - ContinuousMap.toLp 2 μI ℝ W := map_sub _ _ _
      have heLp : ∫⁻ t : I, ENNReal.ofReal ((WN (φ k) t - W t) ^ 2) ∂μI =
          (eLpNorm (ContinuousMap.toLp 2 μI ℝ (WN (φ k) - W) : I → ℝ) 2 μI) ^ (2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable _)]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
        refine lintegral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) (WN (φ k) - W)] with t ht
        rw [ht, ContinuousMap.sub_apply, Real.eNorm_eq_ofReal_abs,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [heLp]
      have hnorm_def : eLpNorm (ContinuousMap.toLp 2 μI ℝ (WN (φ k) - W) : I → ℝ) 2 μI =
          ENNReal.ofReal ‖ContinuousMap.toLp 2 μI ℝ (WN (φ k) - W)‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      rw [hnorm_def, hsub, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖ContinuousMap.toLp 2 μI ℝ (WN (φ k)) - ContinuousMap.toLp 2 μI ℝ W‖ ^ 2
          ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hφ k) 2
        _ = (1 / 4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hmeas_k : ∀ k : ℕ, Measurable (fun t : I => ENNReal.ofReal ((WN (φ k) t - W t) ^ 2)) :=
      fun k => ENNReal.measurable_ofReal.comp (((WN (φ k)).continuous.sub W.continuous).pow 2).measurable
    have htsum_lt : ∫⁻ t : I, ∑' k : ℕ, ENNReal.ofReal ((WN (φ k) t - W t) ^ 2) ∂μI < ⊤ := by
      rw [lintegral_tsum fun k => (hmeas_k k).aemeasurable]
      calc ∑' k : ℕ, ∫⁻ t : I, ENNReal.ofReal ((WN (φ k) t - W t) ^ 2) ∂μI
          ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := ENNReal.tsum_le_tsum hterm_le
        _ = ENNReal.ofReal (∑' k : ℕ, (1 / 4 : ℝ) ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ t ∂μI, ∑' k : ℕ, ENNReal.ofReal ((WN (φ k) t - W t) ^ 2) < ⊤ := by
      have hm_tsum : Measurable (fun t : I => ∑' k : ℕ, ENNReal.ofReal ((WN (φ k) t - W t) ^ 2)) := by
        have hsup_eq : (fun t : I => ∑' k : ℕ, ENNReal.ofReal ((WN (φ k) t - W t) ^ 2)) =
            fun t => ⨆ n : ℕ, ∑ k ∈ Finset.range n, ENNReal.ofReal ((WN (φ k) t - W t) ^ 2) := by
          funext t; exact ENNReal.tsum_eq_iSup_nat
        rw [hsup_eq]
        exact Measurable.iSup fun n => Finset.measurable_sum _ fun k _ => hmeas_k k
      exact ae_lt_top' hm_tsum.aemeasurable htsum_lt.ne
    filter_upwards [hae_fin] with t ht
    have hsum_real : Summable (fun k : ℕ => (WN (φ k) t - W t) ^ 2) := by
      have h1 := ENNReal.summable_toReal ht.ne
      refine h1.congr fun k => ENNReal.toReal_ofReal (sq_nonneg _)
    have hsq0 : Tendsto (fun k => (WN (φ k) t - W t) ^ 2) atTop (𝓝 0) := hsum_real.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hsq0 ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hsq0 (ε ^ 2) (by positivity)
    refine ⟨K, fun k hk => ?_⟩
    have h1 := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq]
    nlinarith [abs_nonneg (WN (φ k) t - W t), sq_abs (WN (φ k) t - W t)]
  have hfatou : ∫⁻ t : I, ENNReal.ofReal (|W t| ^ 4) ∂μI ≤
      ENNReal.ofReal ((Real.pi ^ 4 / 8) * S ^ 2) := by
    have hlim_ae : ∀ᵐ t ∂μI, ENNReal.ofReal (|W t| ^ 4) =
        liminf (fun k => ENNReal.ofReal (|WN (φ k) t| ^ 4)) atTop := by
      filter_upwards [hae_tendsto] with t ht
      have h4 : Tendsto (fun k => ENNReal.ofReal (|WN (φ k) t| ^ 4)) atTop (𝓝 (ENNReal.ofReal (|W t| ^ 4))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp ((ht.abs).pow 4)
      exact h4.liminf_eq.symm
    rw [lintegral_congr_ae hlim_ae]
    have hm4k : ∀ k : ℕ, Measurable (fun t : I => ENNReal.ofReal (|WN (φ k) t| ^ 4)) :=
      fun k => ENNReal.measurable_ofReal.comp ((WN (φ k)).continuous.abs.pow 4).measurable
    refine (lintegral_liminf_le hm4k).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
    have hint_k : Integrable (fun t : I => |WN (φ k) t| ^ 4) μI :=
      ((WN (φ k)).continuous.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hof_k := ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun _ => by positivity)
    rw [← hof_k]
    refine ENNReal.ofReal_le_ofReal ?_
    have heval : (fun t : I => |WN (φ k) t| ^ 4) =
        fun t => (∑ j ∈ Finset.range (φ k), a j * UFun j t) ^ 4 := by
      funext t
      have h1 : WN (φ k) t = ∑ j ∈ Finset.range (φ k), a j * UFun j t := by
        dsimp only [WN]
        simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => rfl
      rw [h1]
      have h4 : |∑ j ∈ Finset.range (φ k), a j * UFun j t| ^ 4 =
          ((|∑ j ∈ Finset.range (φ k), a j * UFun j t| ^ 2) ^ 2) := by ring
      rw [h4, sq_abs]; ring
    rw [heval]
    have hcb := cheb_sum_L4_bound (Finset.range (φ k)) a
    have hS_le : ∑ j ∈ Finset.range (φ k), (((j + 1 : ℕ) : ℝ) * a j) ^ 2 ≤ S := hS (φ k)
    have hS_nn' : 0 ≤ ∑ j ∈ Finset.range (φ k), (((j + 1 : ℕ) : ℝ) * a j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hcb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS_nn' hS_le 2) (by positivity))
  have hintW : Integrable (fun x : I => |W x| ^ 4) μI :=
    (W.continuous.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hintW (ae_of_all _ fun _ => by positivity)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfatou

lemma graph_iff_fixed_Field (c : Fin 5 → ℝ) (W : Field) :
    graph 5 c W ↔ W = lowPolyC c + T5C (nsC W) := by
  constructor
  · rintro ⟨hlow, hhigh⟩
    apply eq_of_toLp_eq
    apply chebBasis.repr.injective
    ext j
    rw [map_add, toLp_lowPolyC, toLp_T5C, toLp_nsC, ← cf_cont_eq_repr W j,
        map_add, lp.coeFn_add, Pi.add_apply, lowPolyLp_repr, T5_repr]
    by_cases hj : 5 ≤ j
    · have hnot : ¬ j < 5 := by omega
      simp only [hj, hnot, ↓reduceDIte, ↓reduceIte, zero_add]
      have hjeq := hhigh j hj
      have hjpos : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hns_eq : chebBasis.repr (nsLp (ContinuousMap.toLp 2 μI ℝ W)) j = cf (ns W) j := by
        rw [← toLp_nsC, ← cf_cont_eq_repr (nsC W) j]; rfl
      rw [hns_eq]
      exact (eq_div_iff hjpos).mpr (by rw [mul_comm]; exact hjeq)
    · have hlt : j < 5 := by omega
      simp only [hj, hlt, ↓reduceDIte, ↓reduceIte, add_zero]
      exact hlow ⟨j, hlt⟩
  · intro hW
    constructor
    · intro i
      rw [← cfCLM_apply, hW, map_add, cfCLM_apply, cfCLM_apply, cf_lowPolyC, cf_T5C_lt _ i.isLt]
      simp [i.isLt]
    · intro j hj
      have hnot : ¬ j < 5 := by omega
      have hcf : cf W j = cf (ns W) j / ((j : ℝ) + 1) := by
        conv_lhs => rw [← cfCLM_apply, hW]
        rw [map_add, cfCLM_apply, cfCLM_apply, cf_lowPolyC, cf_T5C_ge _ hj]
        simp [hnot]; rfl
      rw [hcf]
      have hjpos : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hjpos]

theorem conjunct3 : ∀ c : Fin 5 → ℝ, ∃! W : Field, graph 5 c W := by
  intro c
  let w : Lp ℝ 2 μI := W_L2 c
  have hw_fix : stepMap c w = w := W_L2_fixed c
  let a : ℕ → ℝ := fun j => chebBasis.repr w j
  have htail_sum : Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) * a j) ^ 2) := by
    have hns_sum : Summable (fun j : ℕ => (chebBasis.repr (nsLp w) j) ^ 2) :=
      (cheb_sq_sum_eq_norm_sq (nsLp w)).1
    rw [← summable_nat_add_iff 5]
    have hns5 : Summable (fun j : ℕ => (chebBasis.repr (nsLp w) (j + 5)) ^ 2) :=
      (summable_nat_add_iff 5).mpr hns_sum
    refine hns5.congr fun j => ?_
    have hrep : a (j + 5) = chebBasis.repr (nsLp w) (j + 5) / (((j + 5 : ℕ) : ℝ) + 1) := by
      dsimp only [a]
      conv_lhs => rw [← hw_fix]
      unfold stepMap
      rw [map_add, lp.coeFn_add, Pi.add_apply, lowPolyLp_repr, T5_repr]
      have hnot : ¬ j + 5 < 5 := by omega
      simp only [hnot, ↓reduceDIte, ↓reduceIte, zero_add]
    rw [hrep]
    have hpos : (((j + 5 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hpos]
  let WN : ℕ → Field := fun N => ∑ j ∈ Finset.range N, a j • UCont j
  let HN : ℕ → Field := fun N => lowPolyC c + T5C (nsC (WN N))
  obtain ⟨CT5, hCT5_pos, hCT5⟩ := T5C_L4_bound
  have hCauchy : CauchySeq HN := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := (ε / (CT5 * (17 / 3) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4))) ^ 2
    have hδ : 0 < δ := by positivity
    have hts := htail_sum.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at hts
    obtain ⟨N₀, hN₀⟩ := hts (δ / 2) (by positivity)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm, norm_sub_rev]
    have hHdiff : HN n - HN m = T5C (nsC (WN n) - nsC (WN m)) := by
      dsimp only [HN]; rw [map_sub]; abel
    rw [hHdiff]
    have hWdiff_L4 : ∫ x : I, |(WN n - WN m) x| ^ 4 ∂μI ≤
        (Real.pi ^ 4 / 8) * (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2) ^ 2 := by
      have heval : (fun x : I => |(WN n - WN m) x| ^ 4) =
          fun x => (∑ j ∈ Finset.Ico m n, a j * UFun j x) ^ 4 := by
        funext x
        have hsub : (WN n - WN m) x = ∑ j ∈ Finset.Ico m n, a j * UFun j x := by
          rw [ContinuousMap.sub_apply]
          dsimp only [WN]
          simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
          have hUc : ∀ j : ℕ, (UCont j) x = UFun j x := fun _ => rfl
          simp_rw [hUc]
          have hsplit := Finset.sum_range_add_sum_Ico (fun j => a j * UFun j x) hmn
          linarith
        rw [hsub]
        have h4 : |∑ j ∈ Finset.Ico m n, a j * UFun j x| ^ 4 =
            (|∑ j ∈ Finset.Ico m n, a j * UFun j x| ^ 2) ^ 2 := by ring
        rw [h4, sq_abs]; ring
      rw [heval]
      exact cheb_sum_L4_bound (Finset.Ico m n) a
    have hns_L4 : ∫ x : I, |(nsC (WN n) - nsC (WN m)) x| ^ 4 ∂μI ≤
        (17 / 3 : ℝ) ^ 4 * ∫ x : I, |(WN n - WN m) x| ^ 4 ∂μI := by
      rw [← integral_const_mul]
      refine integral_mono
        (((nsC (WN n) - nsC (WN m)).continuous.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((((WN n - WN m).continuous.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
        fun x => ?_
      have hlip := src_lip x (WN n x) (WN m x)
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hlip 4
      rw [mul_pow] at hpow
      exact hpow
    have hIco_lt : ∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2 < δ := by
      have h1 := hN₀ m hm
      have h2 := hN₀ n hn
      rw [Real.dist_eq] at h1 h2
      have hsplit := Finset.sum_range_add_sum_Ico (fun j => (((j + 1 : ℕ) : ℝ) * a j) ^ 2) hmn
      have hdiff : ∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2 =
          (∑ j ∈ Finset.range n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2) -
          (∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) * a j) ^ 2) := by linarith
      rw [hdiff]
      linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2]
    have hIco_nn : 0 ≤ ∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hL4_all : ∫ x : I, |(nsC (WN n) - nsC (WN m)) x| ^ 4 ∂μI ≤
        ((17 / 3 : ℝ) ^ 4 * (Real.pi ^ 4 / 8)) * (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2) ^ 2 := by
      calc ∫ x : I, |(nsC (WN n) - nsC (WN m)) x| ^ 4 ∂μI
          ≤ (17 / 3 : ℝ) ^ 4 * ∫ x : I, |(WN n - WN m) x| ^ 4 ∂μI := hns_L4
        _ ≤ (17 / 3 : ℝ) ^ 4 * ((Real.pi ^ 4 / 8) * (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hWdiff_L4 (by positivity)
        _ = ((17 / 3 : ℝ) ^ 4 * (Real.pi ^ 4 / 8)) * (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2) ^ 2 := by ring
    have hrpow : (∫ x : I, |(nsC (WN n) - nsC (WN m)) x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) ≤
        (17 / 3 : ℝ) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4) *
          (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2) ^ ((1 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hL4_all (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow (by positivity) (by positivity)] at h1
      have h17 : ((17 / 3 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 17 / 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hsq : ((∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2) ^ 2) ^ ((1 : ℝ) / 4) =
          (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hIco_nn]; norm_num
      rw [h17, hsq] at h1; exact h1
    have hsqrt_lt : (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2) ^ ((1 : ℝ) / 2) <
        ε / (CT5 * (17 / 3) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4)) := by
      have h1 := Real.rpow_lt_rpow hIco_nn hIco_lt (by norm_num : (0 : ℝ) < 1 / 2)
      dsimp only [δ] at h1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    calc ‖T5C (nsC (WN n) - nsC (WN m))‖
        ≤ CT5 * (∫ x : I, |(nsC (WN n) - nsC (WN m)) x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) := hCT5 _
      _ ≤ CT5 * ((17 / 3 : ℝ) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4) *
            (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * a j) ^ 2) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hrpow hCT5_pos.le
      _ < CT5 * ((17 / 3 : ℝ) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4) *
            (ε / (CT5 * (17 / 3) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4)))) := by
          gcongr
      _ = ε := by
          have hden : CT5 * (17 / 3 : ℝ) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
          field_simp [hden]
  obtain ⟨W_inf, hW_inf⟩ := cauchySeq_tendsto_of_complete hCauchy
  have htoLp_eq : ContinuousMap.toLp 2 μI ℝ W_inf = w := by
    have h1 : Tendsto (fun N => ContinuousMap.toLp 2 μI ℝ (HN N)) atTop
        (𝓝 (ContinuousMap.toLp 2 μI ℝ W_inf)) :=
      (continuous_toLp.tendsto W_inf).comp hW_inf
    have hWN_lim : Tendsto (fun N => ContinuousMap.toLp 2 μI ℝ (WN N)) atTop (𝓝 w) := by
      have hseq := (chebBasis.hasSum_repr w).tendsto_sum_nat
      have heq : (fun N => ∑ j ∈ Finset.range N, chebBasis.repr w j • chebBasis j) =
          fun N => ContinuousMap.toLp 2 μI ℝ (WN N) := by
        funext N; dsimp only [WN, a]; rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, chebBasis_apply_toLp]
      rwa [heq] at hseq
    have h2 : Tendsto (fun N => ContinuousMap.toLp 2 μI ℝ (HN N)) atTop (𝓝 w) := by
      have hHN_step : ∀ N, ContinuousMap.toLp 2 μI ℝ (HN N) = stepMap c (ContinuousMap.toLp 2 μI ℝ (WN N)) := by
        intro N; dsimp only [HN, stepMap]
        rw [map_add, toLp_lowPolyC, toLp_T5C, toLp_nsC]
      simp_rw [hHN_step]
      rw [← hw_fix]
      exact ((stepMap_contracting c).2.continuous.tendsto w).comp hWN_lim
    exact tendsto_nhds_unique h1 h2
  refine ⟨W_inf, ?_, ?_⟩
  · change graph 5 c W_inf
    rw [graph_iff_fixed_Field]
    apply eq_of_toLp_eq
    rw [map_add, toLp_lowPolyC, toLp_T5C, toLp_nsC, htoLp_eq]
    exact hw_fix.symm
  · intro W' hW'
    rw [graph_iff_fixed_Field] at hW'
    apply eq_of_toLp_eq
    rw [htoLp_eq]
    apply W_L2_unique c
    unfold stepMap
    rw [← toLp_lowPolyC, ← toLp_nsC, ← toLp_T5C, ← map_add, ← hW']

lemma field_spec (c : Fin 5 → ℝ) : graph 5 c (field 5 c) := by
  obtain ⟨W, hW, _⟩ := conjunct3 c
  exact Classical.epsilon_spec (p := graph 5 c) ⟨W, hW⟩

lemma field_eq_of_graph {c : Fin 5 → ℝ} {W : Field} (hW : graph 5 c W) :
    field 5 c = W := by
  obtain ⟨W0, _, huniq⟩ := conjunct3 c
  exact (huniq (field 5 c) (field_spec c)).trans (huniq W hW).symm

lemma field_fixed (c : Fin 5 → ℝ) :
    field 5 c = lowPolyC c + T5C (nsC (field 5 c)) :=
  (graph_iff_fixed_Field c (field 5 c)).mp (field_spec c)

def srcDerivC (W : Field) : Field :=
  ⟨fun t => srcDeriv t (W t), continuous_srcDeriv.comp (continuous_id.prodMk W.continuous)⟩

def mulCLM (a : Field) : Field →L[ℝ] Field :=
  LinearMap.mkContinuous
    { toFun := fun h => a * h
      map_add' := fun h₁ h₂ => mul_add a h₁ h₂
      map_smul' := fun r h => by ext t; simp [mul_left_comm] }
    ‖a‖
    (fun h => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      change |a t * h t| ≤ ‖a‖ * ‖h‖
      rw [abs_mul]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm a t)
        (ContinuousMap.norm_coe_le_norm h t) (abs_nonneg _) (norm_nonneg a))

lemma norm_mulCLM_le (a : Field) : ‖mulCLM a‖ ≤ ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _

lemma continuous_mulCLM : Continuous mulCLM := by
  let M : Field →L[ℝ] (Field →L[ℝ] Field) :=
    LinearMap.mkContinuous
      { toFun := mulCLM
        map_add' := fun a b => by ext h t; simp [mulCLM, add_mul]
        map_smul' := fun r a => by ext h t; simp [mulCLM, mul_assoc] }
      1
      (fun a => by rw [one_mul]; exact norm_mulCLM_le a)
  exact M.continuous

lemma hasFDerivAt_nsC (W : Field) :
    HasFDerivAt nsC (mulCLM (srcDerivC W)) W := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let K : Set (I × ℝ) := Set.univ ×ˢ Set.Icc (-(‖W‖ + 1)) (‖W‖ + 1)
  have hK_comp : IsCompact K := isCompact_univ.prod isCompact_Icc
  have huc := hK_comp.uniformContinuousOn_of_continuous continuous_srcDeriv.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc c hc
  let η : ℝ := min (δ / 2) 1
  have hη_pos : 0 < η := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨η, hη_pos, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ < 1 := hh.trans_le (min_le_right _ _)
  have hhδ : ‖h‖ < δ := hh.trans_le ((min_le_left _ _).trans (by linarith))
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, Real.norm_eq_abs]
  change |src t (W t + h t) - src t (W t) - srcDeriv t (W t) * h t| ≤ c * ‖h‖
  by_cases hht : h t = 0
  · simp [hht]; positivity
  · have hdiff : ∀ s, HasDerivAt (src t) (srcDeriv t s) s := fun s => hasDerivAt_src t s
    have hex_ξ : ∃ ξ ∈ Set.uIcc (W t) (W t + h t),
        src t (W t + h t) - src t (W t) = srcDeriv t ξ * h t := by
      rcases lt_or_gt_of_ne hht with hlt | hgt
      · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (src t) (srcDeriv t)
          (by linarith : W t + h t < W t)
          (fun x _ => (hdiff x).continuousAt.continuousWithinAt)
          (fun x _ => hdiff x)
        refine ⟨ξ, ?_, ?_⟩
        · rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hξ.1.le, hξ.2.le⟩
        · have hne : W t - (W t + h t) ≠ 0 := by linarith
          have h1 := (div_eq_iff hne).mp hmv.symm
          linarith
      · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (src t) (srcDeriv t)
          (by linarith : W t < W t + h t)
          (fun x _ => (hdiff x).continuousAt.continuousWithinAt)
          (fun x _ => hdiff x)
        refine ⟨ξ, ?_, ?_⟩
        · rw [Set.uIcc_of_le (by linarith)]; exact ⟨hξ.1.le, hξ.2.le⟩
        · have hne : W t + h t - W t ≠ 0 := by linarith
          have h1 := (div_eq_iff hne).mp hmv.symm
          linarith
    obtain ⟨ξ, hξ, hmv⟩ := hex_ξ
    rw [hmv, ← sub_mul, abs_mul]
    have hξ_dist : |ξ - W t| ≤ |h t| := by
      rcases le_total (W t) (W t + h t) with hle | hge
      · rw [Set.uIcc_of_le hle] at hξ
        rw [abs_of_nonneg (by linarith [hξ.1]), abs_of_nonneg (by linarith)]; linarith [hξ.2]
      · rw [Set.uIcc_of_ge hge] at hξ
        rw [abs_of_nonpos (by linarith [hξ.2]), abs_of_nonpos (by linarith)]; linarith [hξ.1]
    have hht_le : |h t| ≤ ‖h‖ := ContinuousMap.norm_coe_le_norm h t
    have hWt_le : |W t| ≤ ‖W‖ := ContinuousMap.norm_coe_le_norm W t
    have hξK : (t, ξ) ∈ K := by
      refine ⟨Set.mem_univ _, ?_⟩
      have habs : |ξ| ≤ ‖W‖ + 1 := by
        calc |ξ| = |(ξ - W t) + W t| := by ring_nf
          _ ≤ |ξ - W t| + |W t| := abs_add_le _ _
          _ ≤ ‖h‖ + ‖W‖ := by linarith
          _ ≤ ‖W‖ + 1 := by linarith
      exact abs_le.mp habs
    have hWK : (t, W t) ∈ K := ⟨Set.mem_univ _, abs_le.mp (by linarith)⟩
    have hdist_pair : dist (t, ξ) (t, W t) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      linarith
    have hd_lt : |srcDeriv t ξ - srcDeriv t (W t)| < c := by
      simpa [Real.dist_eq] using hδ (t, ξ) hξK (t, W t) hWK hdist_pair
    calc |srcDeriv t ξ - srcDeriv t (W t)| * |h t|
        ≤ c * |h t| := mul_le_mul_of_nonneg_right hd_lt.le (abs_nonneg _)
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_left hht_le hc.le

lemma continuous_srcDerivC : Continuous srcDerivC := by
  rw [continuous_iff_continuousAt]
  intro W
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  let K : Set (I × ℝ) := Set.univ ×ˢ Set.Icc (-(‖W‖ + 1)) (‖W‖ + 1)
  have hK_comp : IsCompact K := isCompact_univ.prod isCompact_Icc
  have huc := hK_comp.uniformContinuousOn_of_continuous continuous_srcDeriv.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (δ / 2) 1, by positivity, fun W' hW' => ?_⟩
  rw [dist_eq_norm] at hW'
  have h1 : ‖W' - W‖ < 1 := hW'.trans_le (min_le_right _ _)
  have h2 : ‖W' - W‖ < δ := hW'.trans_le ((min_le_left _ _).trans (by linarith))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hle : ‖srcDerivC W' - srcDerivC W‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    have hW't : (t, W' t) ∈ K := by
      refine ⟨Set.mem_univ _, abs_le.mp ?_⟩
      have hdiff : |W' t - W t| ≤ ‖W' - W‖ := ContinuousMap.norm_coe_le_norm (W' - W) t
      have hWt : |W t| ≤ ‖W‖ := ContinuousMap.norm_coe_le_norm W t
      calc |W' t| = |(W' t - W t) + W t| := by ring_nf
        _ ≤ |W' t - W t| + |W t| := abs_add_le _ _
        _ ≤ ‖W‖ + 1 := by linarith
    have hWt : (t, W t) ∈ K := ⟨Set.mem_univ _, abs_le.mp (by
      have h1 : |W t| ≤ ‖W‖ := ContinuousMap.norm_coe_le_norm W t
      linarith)⟩
    have hdp : dist (t, W' t) (t, W t) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      exact (ContinuousMap.norm_coe_le_norm (W' - W) t).trans_lt h2
    exact (by simpa [Real.dist_eq] using hδ (t, W' t) hW't (t, W t) hWt hdp : |srcDeriv t (W' t) - srcDeriv t (W t)| < ε / 2).le
  linarith

lemma field5_lipschitz :
    ∃ C_lip : ℝ, 0 < C_lip ∧ ∀ c₁ c₂ : Fin 5 → ℝ,
      ‖field 5 c₁ - field 5 c₂‖ ≤ C_lip * ‖c₁ - c₂‖ := by
  obtain ⟨CT5, hCT5_pos, hCT5⟩ := T5C_L4_bound
  set Pnorm : ℝ := ‖lowPolyCLM‖ + 1
  set K_l2 : ℝ := 18 * Pnorm
  set K_s : ℝ := 25 * Pnorm ^ 2 + (17 / 3 : ℝ) ^ 2 * K_l2 ^ 2
  set K_l4 : ℝ := (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4) * K_s ^ ((1 : ℝ) / 2)
  set C_lip : ℝ := Pnorm + CT5 * (17 / 3) * K_l4
  have hPnorm_pos : 0 < Pnorm := by positivity
  have hKl2_pos : 0 < K_l2 := by positivity
  have hKs_pos : 0 < K_s := by positivity
  have hKl4_pos : 0 < K_l4 := by positivity
  refine ⟨C_lip, by positivity, fun c₁ c₂ => ?_⟩
  set W₁ := field 5 c₁; set W₂ := field 5 c₂; set ΔW := W₁ - W₂; set δc := c₁ - c₂
  have hΔ_fix : ΔW = lowPolyC δc + T5C (nsC W₁ - nsC W₂) := by
    have h1 := field_fixed c₁; have h2 := field_fixed c₂
    have hlow : lowPolyC c₁ - lowPolyC c₂ = lowPolyC δc := (map_sub lowPolyCLM c₁ c₂).symm
    change field 5 c₁ - field 5 c₂ = _
    conv_lhs => rw [h1, h2]
    rw [map_sub, ← hlow]; abel
  have hlow_norm : ‖lowPolyC δc‖ ≤ Pnorm * ‖δc‖ := by
    have hop : ‖lowPolyC δc‖ ≤ ‖lowPolyCLM‖ * ‖δc‖ := lowPolyCLM.le_opNorm δc
    have hP : ‖lowPolyCLM‖ ≤ Pnorm := by linarith
    nlinarith [norm_nonneg δc]
  have hL2_le : ‖ContinuousMap.toLp 2 μI ℝ ΔW‖ ≤ K_l2 * ‖δc‖ := by
    have h1 : ContinuousMap.toLp 2 μI ℝ ΔW =
        ContinuousMap.toLp 2 μI ℝ (lowPolyC δc) +
        T5 (nsLp (ContinuousMap.toLp 2 μI ℝ W₁) - nsLp (ContinuousMap.toLp 2 μI ℝ W₂)) := by
      have := congrArg (ContinuousMap.toLp 2 μI ℝ) hΔ_fix
      conv_rhs at this => rw [map_add, toLp_T5C, map_sub, toLp_nsC, toLp_nsC]
      exact this
    have htri : ‖ContinuousMap.toLp 2 μI ℝ ΔW‖ ≤
        ‖ContinuousMap.toLp 2 μI ℝ (lowPolyC δc)‖ +
        (17 / 18 : ℝ) * ‖ContinuousMap.toLp 2 μI ℝ ΔW‖ := by
      conv_lhs => rw [h1]
      refine (norm_add_le _ _).trans ?_
      gcongr
      calc ‖T5 (nsLp (ContinuousMap.toLp 2 μI ℝ W₁) - nsLp (ContinuousMap.toLp 2 μI ℝ W₂))‖
          ≤ (1 / 6 : ℝ) * ‖nsLp (ContinuousMap.toLp 2 μI ℝ W₁) - nsLp (ContinuousMap.toLp 2 μI ℝ W₂)‖ :=
            norm_T5_le _
        _ ≤ (1 / 6 : ℝ) * ((17 / 3 : ℝ) * ‖ContinuousMap.toLp 2 μI ℝ W₁ - ContinuousMap.toLp 2 μI ℝ W₂‖) :=
            mul_le_mul_of_nonneg_left (nsLp_lip _ _) (by norm_num)
        _ = (17 / 18 : ℝ) * ‖ContinuousMap.toLp 2 μI ℝ ΔW‖ := by
            rw [← map_sub]; ring
    have hlow_L2 : ‖ContinuousMap.toLp 2 μI ℝ (lowPolyC δc)‖ ≤ Pnorm * ‖δc‖ :=
      (norm_toLp_le _).trans hlow_norm
    have : K_l2 * ‖δc‖ = 18 * (Pnorm * ‖δc‖) := by ring
    linarith
  have htail_le : ∀ N : ℕ, ∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℝ) * cf ΔW j) ^ 2 ≤ K_s * ‖δc‖ ^ 2 := by
    intro N
    have hsplit : ∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℝ) * cf ΔW j) ^ 2 =
        (∑ j ∈ (Finset.range N).filter (· < 5), (((j + 1 : ℕ) : ℝ) * cf ΔW j) ^ 2) +
        (∑ j ∈ (Finset.range N).filter (5 ≤ ·), (((j + 1 : ℕ) : ℝ) * cf ΔW j) ^ 2) := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.range N) (· < 5)
        (fun j => (((j + 1 : ℕ) : ℝ) * cf ΔW j) ^ 2)
      have hflt : (Finset.range N).filter (fun j => ¬ j < 5) = (Finset.range N).filter (5 ≤ ·) := by
        ext j; simp
      rw [hflt] at h; exact h.symm
    have hlow_sum : ∑ j ∈ (Finset.range N).filter (· < 5), (((j + 1 : ℕ) : ℝ) * cf ΔW j) ^ 2 ≤
        25 * Pnorm ^ 2 * ‖δc‖ ^ 2 := by
      have hpar := cheb_sq_sum_eq_norm_sq (ContinuousMap.toLp 2 μI ℝ (lowPolyC δc))
      calc ∑ j ∈ (Finset.range N).filter (· < 5), (((j + 1 : ℕ) : ℝ) * cf ΔW j) ^ 2
          ≤ ∑ j ∈ (Finset.range N).filter (· < 5), 25 * (cf ΔW j) ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hlt : j < 5 := (Finset.mem_filter.mp hj).2
            have hj5 : ((j + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (show j + 1 ≤ 5 by omega)
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ ≤ 25 * ∑ j ∈ Finset.range 5, (chebBasis.repr (ContinuousMap.toLp 2 μI ℝ (lowPolyC δc)) j) ^ 2 := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hsub : (Finset.range N).filter (· < 5) ⊆ Finset.range 5 := fun j hj =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans_eq ?_
            refine Finset.sum_congr rfl fun j hj => ?_
            have hlt : j < 5 := Finset.mem_range.mp hj
            rw [← cf_cont_eq_repr (lowPolyC δc) j]
            have hcf : cf ΔW j = cf (lowPolyC δc) j := by
              rw [← cfCLM_apply, hΔ_fix, map_add, cfCLM_apply, cfCLM_apply, cf_T5C_lt _ hlt, add_zero]
            rw [hcf]
        _ ≤ 25 * ‖ContinuousMap.toLp 2 μI ℝ (lowPolyC δc)‖ ^ 2 := by
            rw [← hpar.2]
            exact mul_le_mul_of_nonneg_left (hpar.1.sum_le_tsum (Finset.range 5) (fun _ _ => sq_nonneg _)) (by norm_num)
        _ ≤ 25 * (Pnorm * ‖δc‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((norm_toLp_le _).trans hlow_norm) 2) (by norm_num)
        _ = 25 * Pnorm ^ 2 * ‖δc‖ ^ 2 := by ring
    have hhigh_sum : ∑ j ∈ (Finset.range N).filter (5 ≤ ·), (((j + 1 : ℕ) : ℝ) * cf ΔW j) ^ 2 ≤
        (17 / 3 : ℝ) ^ 2 * K_l2 ^ 2 * ‖δc‖ ^ 2 := by
      set gdiff : Field := nsC W₁ - nsC W₂
      have heq_cf : ∀ j ∈ (Finset.range N).filter (5 ≤ ·),
          (((j + 1 : ℕ) : ℝ) * cf ΔW j) ^ 2 =
            (chebBasis.repr (ContinuousMap.toLp 2 μI ℝ gdiff) j) ^ 2 := by
        intro j hj
        have hge : 5 ≤ j := (Finset.mem_filter.mp hj).2
        have hnot : ¬ j < 5 := by omega
        have h1 : cf ΔW j = cf gdiff j / ((j : ℝ) + 1) := by
          rw [← cfCLM_apply, hΔ_fix, map_add, cfCLM_apply, cfCLM_apply, cf_lowPolyC, cf_T5C_ge gdiff hge]
          simp [hnot]
        rw [h1, ← cf_cont_eq_repr gdiff j]
        have hjpos : ((j : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp [hjpos]
      rw [Finset.sum_congr rfl heq_cf]
      have hpar := cheb_sq_sum_eq_norm_sq (ContinuousMap.toLp 2 μI ℝ gdiff)
      have hg_lip : ‖ContinuousMap.toLp 2 μI ℝ gdiff‖ ≤ (17 / 3 : ℝ) * (K_l2 * ‖δc‖) := by
        have hsub : ContinuousMap.toLp 2 μI ℝ gdiff =
            nsLp (ContinuousMap.toLp 2 μI ℝ W₁) - nsLp (ContinuousMap.toLp 2 μI ℝ W₂) := by
          rw [map_sub, toLp_nsC, toLp_nsC]
        rw [hsub]
        calc ‖nsLp (ContinuousMap.toLp 2 μI ℝ W₁) - nsLp (ContinuousMap.toLp 2 μI ℝ W₂)‖
            ≤ (17 / 3 : ℝ) * ‖ContinuousMap.toLp 2 μI ℝ W₁ - ContinuousMap.toLp 2 μI ℝ W₂‖ := nsLp_lip _ _
          _ = (17 / 3 : ℝ) * ‖ContinuousMap.toLp 2 μI ℝ ΔW‖ := by rw [← map_sub]
          _ ≤ (17 / 3 : ℝ) * (K_l2 * ‖δc‖) := mul_le_mul_of_nonneg_left hL2_le (by norm_num)
      calc ∑ j ∈ (Finset.range N).filter (5 ≤ ·), (chebBasis.repr (ContinuousMap.toLp 2 μI ℝ gdiff) j) ^ 2
          ≤ ‖ContinuousMap.toLp 2 μI ℝ gdiff‖ ^ 2 := by
            rw [← hpar.2]; exact hpar.1.sum_le_tsum _ (fun _ _ => sq_nonneg _)
        _ ≤ ((17 / 3 : ℝ) * (K_l2 * ‖δc‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_lip 2
        _ = (17 / 3 : ℝ) ^ 2 * K_l2 ^ 2 * ‖δc‖ ^ 2 := by ring
    have hKs_eq : K_s * ‖δc‖ ^ 2 = 25 * Pnorm ^ 2 * ‖δc‖ ^ 2 + (17 / 3 : ℝ) ^ 2 * K_l2 ^ 2 * ‖δc‖ ^ 2 := by ring
    linarith
  have hΔ_L4 := continuous_L4_le_of_cheb_tail ΔW (by positivity) htail_le
  have hns_L4 : ∫ x : I, |(nsC W₁ - nsC W₂) x| ^ 4 ∂μI ≤
      (17 / 3 : ℝ) ^ 4 * ((Real.pi ^ 4 / 8) * (K_s * ‖δc‖ ^ 2) ^ 2) := by
    have h1 : ∫ x : I, |(nsC W₁ - nsC W₂) x| ^ 4 ∂μI ≤ (17 / 3 : ℝ) ^ 4 * ∫ x : I, |ΔW x| ^ 4 ∂μI := by
      rw [← integral_const_mul]
      refine integral_mono
        (((nsC W₁ - nsC W₂).continuous.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (((ΔW.continuous.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
        fun x => ?_
      have hpow := pow_le_pow_left₀ (abs_nonneg _) (src_lip x (W₁ x) (W₂ x)) 4
      rw [mul_pow] at hpow; exact hpow
    exact h1.trans (mul_le_mul_of_nonneg_left hΔ_L4 (by positivity))
  have hns_rpow : (∫ x : I, |(nsC W₁ - nsC W₂) x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) ≤ (17 / 3 : ℝ) * K_l4 * ‖δc‖ := by
    have h1 := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hns_L4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hrearr : (17 / 3 : ℝ) ^ 4 * ((Real.pi ^ 4 / 8) * (K_s * ‖δc‖ ^ 2) ^ 2) =
        ((17 / 3 : ℝ) ^ 4 * (Real.pi ^ 4 / 8)) * (K_s ^ 2 * ‖δc‖ ^ 4) := by ring
    rw [hrearr, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)] at h1
    have h17 : ((17 / 3 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 17 / 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hK : (K_s ^ 2) ^ ((1 : ℝ) / 4) = K_s ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hKs_pos.le]; norm_num
    have hδ4 : (‖δc‖ ^ 4) ^ ((1 : ℝ) / 4) = ‖δc‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [h17, hK, hδ4] at h1
    have hEq : (17 / 3 : ℝ) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4) * (K_s ^ ((1 : ℝ) / 2) * ‖δc‖) =
        (17 / 3 : ℝ) * K_l4 * ‖δc‖ := by ring
    linarith
  calc ‖ΔW‖ = ‖lowPolyC δc + T5C (nsC W₁ - nsC W₂)‖ := by rw [hΔ_fix]
    _ ≤ ‖lowPolyC δc‖ + ‖T5C (nsC W₁ - nsC W₂)‖ := norm_add_le _ _
    _ ≤ Pnorm * ‖δc‖ + CT5 * ((17 / 3 : ℝ) * K_l4 * ‖δc‖) := by
        have hT := (hCT5 (nsC W₁ - nsC W₂)).trans (mul_le_mul_of_nonneg_left hns_rpow hCT5_pos.le)
        linarith
    _ = C_lip * ‖δc‖ := by ring

lemma linear_inv_exists :
    ∃ C_inv : ℝ, 0 < C_inv ∧
      ∀ (a : Field), (∀ t : I, 0 ≤ a t ∧ a t ≤ 17 / 3) →
        ∃ Linv : Field →L[ℝ] Field, ‖Linv‖ ≤ C_inv ∧
          (∀ h : Field, Linv (h - T5C (a * h)) = h) ∧
          (∀ f : Field, Linv f - T5C (a * Linv f) = f) := by
  obtain ⟨CT5, hCT5_pos, hCT5⟩ := T5C_L4_bound
  set K_u4 : ℝ := (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4) * (102 : ℝ)
  set C_inv : ℝ := 1 + CT5 * (17 / 3) * (2 * (K_u4 + 1))
  have hKu4_pos : 0 < K_u4 := by positivity
  refine ⟨C_inv, by positivity, fun a ha => ?_⟩
  have hmulLp : ∀ g : Lp ℝ 2 μI, MemLp (fun t : I => a t * (g : I → ℝ) t) 2 μI := by
    intro g
    refine MemLp.mono' ((Lp.memLp g).norm.const_mul (17 / 3 : ℝ)) ?_ ?_
    · exact a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha t).1, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ha t).2 (abs_nonneg _)
  let mulLp : Lp ℝ 2 μI → Lp ℝ 2 μI := fun g => (hmulLp g).toLp (fun t => a t * (g : I → ℝ) t)
  have hmulLp_lip : ∀ g₁ g₂ : Lp ℝ 2 μI, ‖mulLp g₁ - mulLp g₂‖ ≤ (17 / 3 : ℝ) * ‖g₁ - g₂‖ := by
    intro g₁ g₂
    let hR : Lp ℝ 2 μI := (17 / 3 : ℝ) • (g₁ - g₂)
    have hdiff : ∀ᵐ t ∂μI, ‖((mulLp g₁ - mulLp g₂ : Lp ℝ 2 μI) : I → ℝ) t‖ ≤ ‖(hR : I → ℝ) t‖ := by
      filter_upwards [Lp.coeFn_sub (mulLp g₁) (mulLp g₂), Lp.coeFn_sub g₁ g₂,
        Lp.coeFn_smul (17 / 3 : ℝ) (g₁ - g₂),
        MemLp.coeFn_toLp (hmulLp g₁), MemLp.coeFn_toLp (hmulLp g₂)] with t hsub hsubg hsm h1 h2
      change ‖(mulLp g₁ - mulLp g₂ : Lp ℝ 2 μI) t‖ ≤ ‖((17 / 3 : ℝ) • (g₁ - g₂) : Lp ℝ 2 μI) t‖
      rw [hsub, hsm, Pi.sub_apply, Pi.smul_apply, hsubg, Pi.sub_apply]
      change ‖(mulLp g₁ : I → ℝ) t - (mulLp g₂ : I → ℝ) t‖ ≤
        ‖(17 / 3 : ℝ) * ((g₁ : I → ℝ) t - (g₂ : I → ℝ) t)‖
      rw [show (mulLp g₁ : I → ℝ) t = a t * (g₁ : I → ℝ) t from h1,
          show (mulLp g₂ : I → ℝ) t = a t * (g₂ : I → ℝ) t from h2,
          ← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (ha t).1, abs_of_pos (by norm_num : (0 : ℝ) < 17 / 3)]
      exact mul_le_mul_of_nonneg_right (ha t).2 (abs_nonneg _)
    have he := eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable _) hdiff
    rw [Lp.norm_def, Lp.norm_def]
    have hto := ENNReal.toReal_mono (Lp.memLp hR).eLpNorm_ne_top he
    change ‖mulLp g₁ - mulLp g₂‖ ≤ ‖hR‖ at hto
    dsimp only [hR] at hto
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 17 / 3)] at hto
  have hmulLp_toLp : ∀ h : Field, mulLp (ContinuousMap.toLp 2 μI ℝ h) = ContinuousMap.toLp 2 μI ℝ (a * h) := by
    intro h; apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (hmulLp (ContinuousMap.toLp 2 μI ℝ h)),
      ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) h,
      ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) (a * h)] with t h1 h2 h3
    change (mulLp (ContinuousMap.toLp 2 μI ℝ h) : I → ℝ) t = (ContinuousMap.toLp 2 μI ℝ (a * h) : I → ℝ) t
    rw [show (mulLp (ContinuousMap.toLp 2 μI ℝ h) : I → ℝ) t = a t * (ContinuousMap.toLp 2 μI ℝ h : I → ℝ) t from h1,
        h2, h3]; rfl
  have hmul0 : mulLp 0 = 0 := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (hmulLp 0), Lp.coeFn_zero ℝ 2 μI] with t h1 h2
    change (mulLp 0 : I → ℝ) t = ((0 : Lp ℝ 2 μI) : I → ℝ) t
    rw [show (mulLp 0 : I → ℝ) t = a t * ((0 : Lp ℝ 2 μI) : I → ℝ) t from h1, h2, Pi.zero_apply, mul_zero]
  have hex_sol : ∀ f : Field, ∃! h : Field, h - T5C (a * h) = f := by
    intro f
    let Φ : Lp ℝ 2 μI → Lp ℝ 2 μI := fun g => ContinuousMap.toLp 2 μI ℝ f + T5 (mulLp g)
    have hΦ_contr : ContractingWith ⟨17 / 18, by norm_num⟩ Φ := by
      refine ⟨by exact_mod_cast (by norm_num : (17 / 18 : ℝ) < 1), LipschitzWith.of_dist_le_mul fun g₁ g₂ => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : Φ g₁ - Φ g₂ = T5 (mulLp g₁ - mulLp g₂) := by dsimp only [Φ]; rw [map_sub]; abel
      rw [hsub]
      calc ‖T5 (mulLp g₁ - mulLp g₂)‖ ≤ (1 / 6 : ℝ) * ‖mulLp g₁ - mulLp g₂‖ := norm_T5_le _
        _ ≤ (1 / 6 : ℝ) * ((17 / 3 : ℝ) * ‖g₁ - g₂‖) := mul_le_mul_of_nonneg_left (hmulLp_lip g₁ g₂) (by norm_num)
        _ = (17 / 18 : ℝ) * ‖g₁ - g₂‖ := by ring
    let g_fix : Lp ℝ 2 μI := hΦ_contr.fixedPoint Φ
    have hg_fix : Φ g_fix = g_fix := hΦ_contr.fixedPoint_isFixedPt
    let u_fix : Lp ℝ 2 μI := g_fix - ContinuousMap.toLp 2 μI ℝ f
    have hu_eq : u_fix = T5 (mulLp g_fix) := by
      dsimp only [u_fix]; conv_lhs => rw [← hg_fix]
      dsimp only [Φ]; abel
    let b : ℕ → ℝ := fun j => chebBasis.repr u_fix j
    have hb_sum : Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) * b j) ^ 2) := by
      have hm_sum := (cheb_sq_sum_eq_norm_sq (mulLp g_fix)).1
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) hm_sum
      dsimp only [b]; rw [hu_eq, T5_repr]
      by_cases hj : j < 5
      · simp only [hj, ↓reduceIte, mul_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      · simp only [hj, ↓reduceIte]
        have hjpos : ((j : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp [hjpos]; exact le_rfl
    let UN : ℕ → Field := fun N => ∑ j ∈ Finset.range N, b j • UCont j
    let HN : ℕ → Field := fun N => f + T5C (a * (f + UN N))
    have hCauchy : CauchySeq HN := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let δ : ℝ := (ε / (CT5 * (17 / 3) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4))) ^ 2
      have hδ : 0 < δ := by positivity
      have hts := hb_sum.hasSum.tendsto_sum_nat
      rw [Metric.tendsto_atTop] at hts
      obtain ⟨N₀, hN₀⟩ := hts (δ / 2) (by positivity)
      refine ⟨N₀, fun m hm n hn => ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
      rw [dist_eq_norm, norm_sub_rev]
      have hHdiff : HN n - HN m = T5C (a * (UN n - UN m)) := by
        dsimp only [HN]
        have h1 : f + T5C (a * (f + UN n)) - (f + T5C (a * (f + UN m))) =
            T5C (a * (f + UN n)) - T5C (a * (f + UN m)) := by abel
        rw [h1, ← map_sub]; congr 1
        ext t; simp [mul_add, mul_sub]
      rw [hHdiff]
      have hU_L4 : ∫ x : I, |(UN n - UN m) x| ^ 4 ∂μI ≤
          (Real.pi ^ 4 / 8) * (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * b j) ^ 2) ^ 2 := by
        have heval : (fun x : I => |(UN n - UN m) x| ^ 4) =
            fun x => (∑ j ∈ Finset.Ico m n, b j * UFun j x) ^ 4 := by
          funext x
          have hsub : (UN n - UN m) x = ∑ j ∈ Finset.Ico m n, b j * UFun j x := by
            rw [ContinuousMap.sub_apply]; dsimp only [UN]
            simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
            have hUc : ∀ j : ℕ, (UCont j) x = UFun j x := fun _ => rfl
            simp_rw [hUc]
            linarith [Finset.sum_range_add_sum_Ico (fun j => b j * UFun j x) hmn]
          rw [hsub]
          have h4 : |∑ j ∈ Finset.Ico m n, b j * UFun j x| ^ 4 =
              (|∑ j ∈ Finset.Ico m n, b j * UFun j x| ^ 2) ^ 2 := by ring
          rw [h4, sq_abs]; ring
        rw [heval]; exact cheb_sum_L4_bound (Finset.Ico m n) b
      have haU_L4 : ∫ x : I, |(a * (UN n - UN m)) x| ^ 4 ∂μI ≤
          (17 / 3 : ℝ) ^ 4 * ∫ x : I, |(UN n - UN m) x| ^ 4 ∂μI := by
        rw [← integral_const_mul]
        refine integral_mono
          ((((a * (UN n - UN m)).continuous.abs).pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (((((UN n - UN m).continuous.abs).pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
          fun x => ?_
        rw [ContinuousMap.mul_apply, abs_mul, abs_of_nonneg (ha x).1]
        have hle : a x * |(UN n - UN m) x| ≤ (17 / 3) * |(UN n - UN m) x| :=
          mul_le_mul_of_nonneg_right (ha x).2 (abs_nonneg _)
        have hpow := pow_le_pow_left₀ (mul_nonneg (ha x).1 (abs_nonneg _)) hle 4
        rw [← mul_pow]; exact hpow
      have hIco_lt : ∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * b j) ^ 2 < δ := by
        have h1 := hN₀ m hm; have h2 := hN₀ n hn
        rw [Real.dist_eq] at h1 h2
        have hsplit := Finset.sum_range_add_sum_Ico (fun j => (((j + 1 : ℕ) : ℝ) * b j) ^ 2) hmn
        linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2]
      have hIco_nn : 0 ≤ ∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * b j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hrpow : (∫ x : I, |(a * (UN n - UN m)) x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) ≤
          (17 / 3 : ℝ) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4) *
            (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * b j) ^ 2) ^ ((1 : ℝ) / 2) := by
        have hall : ∫ x : I, |(a * (UN n - UN m)) x| ^ 4 ∂μI ≤
            ((17 / 3 : ℝ) ^ 4 * (Real.pi ^ 4 / 8)) * (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * b j) ^ 2) ^ 2 := by
          have := haU_L4.trans (mul_le_mul_of_nonneg_left hU_L4 (by positivity)); linarith
        have h1 := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hall (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow (by positivity) (by positivity)] at h1
        have h17 : ((17 / 3 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 17 / 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have hsq : ((∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * b j) ^ 2) ^ 2) ^ ((1 : ℝ) / 4) =
            (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * b j) ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hIco_nn]; norm_num
        rw [h17, hsq] at h1; exact h1
      have hsqrt_lt : (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * b j) ^ 2) ^ ((1 : ℝ) / 2) <
          ε / (CT5 * (17 / 3) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4)) := by
        have h1 := Real.rpow_lt_rpow hIco_nn hIco_lt (by norm_num : (0 : ℝ) < 1 / 2)
        dsimp only [δ] at h1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
        exact h1
      calc ‖T5C (a * (UN n - UN m))‖
          ≤ CT5 * (∫ x : I, |(a * (UN n - UN m)) x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) := hCT5 _
        _ ≤ CT5 * ((17 / 3 : ℝ) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4) *
              (∑ j ∈ Finset.Ico m n, (((j + 1 : ℕ) : ℝ) * b j) ^ 2) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hrpow hCT5_pos.le
        _ < CT5 * ((17 / 3 : ℝ) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4) *
              (ε / (CT5 * (17 / 3) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4)))) := by gcongr
        _ = ε := by
            have hden : CT5 * (17 / 3 : ℝ) * (Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
            field_simp [hden]
    obtain ⟨h_inf, hh_inf⟩ := cauchySeq_tendsto_of_complete hCauchy
    have htoLp_eq : ContinuousMap.toLp 2 μI ℝ h_inf = g_fix := by
      have h1 : Tendsto (fun N => ContinuousMap.toLp 2 μI ℝ (HN N)) atTop
          (𝓝 (ContinuousMap.toLp 2 μI ℝ h_inf)) :=
        (continuous_toLp.tendsto h_inf).comp hh_inf
      have hUN_lim : Tendsto (fun N => ContinuousMap.toLp 2 μI ℝ (UN N)) atTop (𝓝 u_fix) := by
        have hseq := (chebBasis.hasSum_repr u_fix).tendsto_sum_nat
        have heq : (fun N => ∑ j ∈ Finset.range N, chebBasis.repr u_fix j • chebBasis j) =
            fun N => ContinuousMap.toLp 2 μI ℝ (UN N) := by
          funext N; dsimp only [UN, b]; rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_; rw [map_smul, chebBasis_apply_toLp]
        rwa [heq] at hseq
      have h2 : Tendsto (fun N => ContinuousMap.toLp 2 μI ℝ (HN N)) atTop (𝓝 g_fix) := by
        have hHN_step : ∀ N, ContinuousMap.toLp 2 μI ℝ (HN N) =
            Φ (ContinuousMap.toLp 2 μI ℝ f + ContinuousMap.toLp 2 μI ℝ (UN N)) := by
          intro N; dsimp only [HN, Φ]
          rw [map_add, toLp_T5C, ← hmulLp_toLp, map_add]
        simp_rw [hHN_step]
        have hsum_lim : Tendsto (fun N => ContinuousMap.toLp 2 μI ℝ f + ContinuousMap.toLp 2 μI ℝ (UN N))
            atTop (𝓝 g_fix) := by
          have : ContinuousMap.toLp 2 μI ℝ f + u_fix = g_fix := by dsimp only [u_fix]; abel
          rw [← this]
          exact tendsto_const_nhds.add hUN_lim
        rw [← hg_fix]
        exact (hΦ_contr.2.continuous.tendsto g_fix).comp hsum_lim
      exact tendsto_nhds_unique h1 h2
    refine ⟨h_inf, ?_, ?_⟩
    · apply eq_of_toLp_eq
      rw [map_sub, toLp_T5C, ← hmulLp_toLp, htoLp_eq]
      exact sub_eq_of_eq_add hg_fix.symm
    · intro h' hh'
      apply eq_of_toLp_eq
      rw [htoLp_eq]
      have hfix' : Φ (ContinuousMap.toLp 2 μI ℝ h') = ContinuousMap.toLp 2 μI ℝ h' := by
        dsimp only [Φ]; rw [hmulLp_toLp, ← toLp_T5C, ← map_add]
        congr 1; rw [← hh']; abel
      exact hΦ_contr.fixedPoint_unique hfix'
  have hnorm_bound : ∀ (f h : Field), h - T5C (a * h) = f → ‖h‖ ≤ C_inv * ‖f‖ := by
    intro f h hh
    let u : Field := T5C (a * h)
    have hhu : h = f + u := by rw [← hh]; dsimp only [u]; abel
    have hL2_f : ‖ContinuousMap.toLp 2 μI ℝ f‖ ≤ ‖f‖ := norm_toLp_le f
    have hL2_h : ‖ContinuousMap.toLp 2 μI ℝ h‖ ≤ 18 * ‖f‖ := by
      have h1 : ContinuousMap.toLp 2 μI ℝ h =
          ContinuousMap.toLp 2 μI ℝ f + T5 (mulLp (ContinuousMap.toLp 2 μI ℝ h)) := by
        conv_lhs => rw [hhu]
        rw [map_add]; dsimp only [u]; rw [toLp_T5C, ← hmulLp_toLp]
      have htri : ‖ContinuousMap.toLp 2 μI ℝ h‖ ≤ ‖f‖ + (17 / 18 : ℝ) * ‖ContinuousMap.toLp 2 μI ℝ h‖ := by
        conv_lhs => rw [h1]
        refine (norm_add_le _ _).trans (add_le_add hL2_f ?_)
        calc ‖T5 (mulLp (ContinuousMap.toLp 2 μI ℝ h))‖
            ≤ (1 / 6 : ℝ) * ‖mulLp (ContinuousMap.toLp 2 μI ℝ h) - mulLp 0‖ := by
              rw [hmul0, sub_zero]; exact norm_T5_le _
          _ ≤ (1 / 6 : ℝ) * ((17 / 3 : ℝ) * ‖ContinuousMap.toLp 2 μI ℝ h - 0‖) :=
              mul_le_mul_of_nonneg_left (hmulLp_lip _ _) (by norm_num)
          _ = (17 / 18 : ℝ) * ‖ContinuousMap.toLp 2 μI ℝ h‖ := by rw [sub_zero]; ring
      linarith
    have hu_tail : ∀ N : ℕ, ∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℝ) * cf u j) ^ 2 ≤ (102 * ‖f‖) ^ 2 := by
      intro N
      have hpar := cheb_sq_sum_eq_norm_sq (ContinuousMap.toLp 2 μI ℝ (a * h))
      have hterm : ∀ j ∈ Finset.range N,
          (((j + 1 : ℕ) : ℝ) * cf u j) ^ 2 ≤ (chebBasis.repr (ContinuousMap.toLp 2 μI ℝ (a * h)) j) ^ 2 := by
        intro j _; dsimp only [u]
        by_cases hj : 5 ≤ j
        · rw [cf_T5C_ge (a * h) hj, ← cf_cont_eq_repr (a * h) j]
          have hjpos : ((j : ℝ) + 1) ≠ 0 := by positivity
          push_cast; field_simp [hjpos]; exact le_rfl
        · rw [cf_T5C_lt (a * h) (by omega), mul_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      have hah_L2 : ‖ContinuousMap.toLp 2 μI ℝ (a * h)‖ ≤ 102 * ‖f‖ := by
        rw [← hmulLp_toLp]
        have h1 := hmulLp_lip (ContinuousMap.toLp 2 μI ℝ h) 0
        rw [hmul0, sub_zero, sub_zero] at h1
        linarith
      calc ∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℝ) * cf u j) ^ 2
          ≤ ∑ j ∈ Finset.range N, (chebBasis.repr (ContinuousMap.toLp 2 μI ℝ (a * h)) j) ^ 2 :=
            Finset.sum_le_sum hterm
        _ ≤ ‖ContinuousMap.toLp 2 μI ℝ (a * h)‖ ^ 2 := by
            rw [← hpar.2]; exact hpar.1.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
        _ ≤ (102 * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hah_L2 2
    have hu_L4 := continuous_L4_le_of_cheb_tail u (sq_nonneg _) hu_tail
    have hu_L4_le : ∫ x : I, |u x| ^ 4 ∂μI ≤ (K_u4 * ‖f‖) ^ 4 := by
      have hrearr : (Real.pi ^ 4 / 8) * ((102 * ‖f‖) ^ 2) ^ 2 = (K_u4 * ‖f‖) ^ 4 := by
        have h1 : ((Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4)) ^ 4 = Real.pi ^ 4 / 8 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have h2 : (K_u4 * ‖f‖) ^ 4 = ((Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4)) ^ 4 * (102 * ‖f‖) ^ 4 := by
          change ((Real.pi ^ 4 / 8) ^ ((1 : ℝ) / 4) * 102 * ‖f‖) ^ 4 = _; ring
        rw [h2, h1]; ring
      linarith
    have hf_L4_le : ∫ x : I, |f x| ^ 4 ∂μI ≤ ‖f‖ ^ 4 := by
      calc ∫ x : I, |f x| ^ 4 ∂μI
          ≤ ∫ _ : I, ‖f‖ ^ 4 ∂μI :=
            integral_mono ((f.continuous.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun x => pow_le_pow_left₀ (abs_nonneg _) (ContinuousMap.norm_coe_le_norm f x) 4
        _ = ‖f‖ ^ 4 := by simp
    -- Elementary (|f + u|)^4 ≤ 8 (|f|^4 + |u|^4)
    have hh_L4 : ∫ x : I, |h x| ^ 4 ∂μI ≤ (2 * (K_u4 + 1) * ‖f‖) ^ 4 := by
      have hpt : ∀ x : I, |h x| ^ 4 ≤ 8 * |f x| ^ 4 + 8 * |u x| ^ 4 := fun x => by
        have h1 : |h x| ≤ |f x| + |u x| := by rw [hhu, ContinuousMap.add_apply]; exact abs_add_le _ _
        have h2 : |h x| ^ 4 ≤ (|f x| + |u x|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h1 4
        have h3 : (|f x| + |u x|) ^ 4 ≤ 8 * |f x| ^ 4 + 8 * |u x| ^ 4 := by
          nlinarith [sq_nonneg (|f x| - |u x|), sq_nonneg (|f x| ^ 2 - |u x| ^ 2),
            abs_nonneg (f x), abs_nonneg (u x)]
        linarith
      have hint_f : Integrable (fun x : I => |f x| ^ 4) μI :=
        (f.continuous.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_u : Integrable (fun x : I => |u x| ^ 4) μI :=
        (u.continuous.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_h : Integrable (fun x : I => |h x| ^ 4) μI :=
        (h.continuous.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hle1 : ∫ x : I, |h x| ^ 4 ∂μI ≤ 8 * (∫ x : I, |f x| ^ 4 ∂μI) + 8 * (∫ x : I, |u x| ^ 4 ∂μI) := by
        have hint8f : Integrable (fun x : I => 8 * |f x| ^ 4) μI := hint_f.const_mul 8
        have hint8u : Integrable (fun x : I => 8 * |u x| ^ 4) μI := hint_u.const_mul 8
        have h1 : ∫ x : I, |h x| ^ 4 ∂μI ≤ ∫ x : I, (8 * |f x| ^ 4 + 8 * |u x| ^ 4) ∂μI :=
          integral_mono hint_h (hint8f.add hint8u) hpt
        rw [integral_add hint8f hint8u, integral_const_mul, integral_const_mul] at h1
        exact h1
      have hle2 : 8 * ‖f‖ ^ 4 + 8 * (K_u4 * ‖f‖) ^ 4 ≤ (2 * (K_u4 + 1) * ‖f‖) ^ 4 := by
        have h1 : K_u4 ^ 4 + 1 ≤ (K_u4 + 1) ^ 4 := by
          nlinarith [pow_nonneg hKu4_pos.le 2, pow_nonneg hKu4_pos.le 3]
        have h2 : (2 * (K_u4 + 1) * ‖f‖) ^ 4 = 16 * (K_u4 + 1) ^ 4 * ‖f‖ ^ 4 := by ring
        have h3 : 8 * ‖f‖ ^ 4 + 8 * (K_u4 * ‖f‖) ^ 4 = 8 * (K_u4 ^ 4 + 1) * ‖f‖ ^ 4 := by ring
        rw [h2, h3]
        have h4 : 8 * (K_u4 ^ 4 + 1) ≤ 16 * (K_u4 + 1) ^ 4 := by linarith [pow_nonneg hKu4_pos.le 4]
        exact mul_le_mul_of_nonneg_right h4 (pow_nonneg (norm_nonneg f) 4)
      linarith
    have hah_rpow : (∫ x : I, |(a * h) x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) ≤ (17 / 3 : ℝ) * (2 * (K_u4 + 1) * ‖f‖) := by
      have h1 : ∫ x : I, |(a * h) x| ^ 4 ∂μI ≤ ((17 / 3 : ℝ) * (2 * (K_u4 + 1) * ‖f‖)) ^ 4 := by
        have hpt : ∫ x : I, |(a * h) x| ^ 4 ∂μI ≤ (17 / 3 : ℝ) ^ 4 * ∫ x : I, |h x| ^ 4 ∂μI := by
          rw [← integral_const_mul]
          refine integral_mono
            ((((a * h).continuous.abs).pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (((h.continuous.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
            fun x => ?_
          rw [ContinuousMap.mul_apply, abs_mul, abs_of_nonneg (ha x).1]
          have hpow := pow_le_pow_left₀ (mul_nonneg (ha x).1 (abs_nonneg (h x)))
            (mul_le_mul_of_nonneg_right (ha x).2 (abs_nonneg (h x))) 4
          rw [← mul_pow]; exact hpow
        rw [mul_pow]
        exact hpt.trans (mul_le_mul_of_nonneg_left hh_L4 (by positivity))
      have h2 := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      exact h2
    have hu_norm : ‖u‖ ≤ CT5 * ((17 / 3 : ℝ) * (2 * (K_u4 + 1) * ‖f‖)) :=
      (hCT5 (a * h)).trans (mul_le_mul_of_nonneg_left hah_rpow hCT5_pos.le)
    have hCeq : C_inv * ‖f‖ = ‖f‖ + CT5 * ((17 / 3 : ℝ) * (2 * (K_u4 + 1) * ‖f‖)) := by ring
    calc ‖h‖ = ‖f + u‖ := by rw [hhu]
      _ ≤ ‖f‖ + ‖u‖ := norm_add_le _ _
      _ ≤ C_inv * ‖f‖ := by linarith
  let sol : Field → Field := fun f => Classical.choose (hex_sol f)
  have hsol_spec : ∀ f : Field, sol f - T5C (a * sol f) = f := fun f => (Classical.choose_spec (hex_sol f)).1
  have hsol_uniq : ∀ (f h : Field), h - T5C (a * h) = f → h = sol f := fun f h hh =>
    (Classical.choose_spec (hex_sol f)).2 h hh
  let Linv : Field →L[ℝ] Field :=
    LinearMap.mkContinuous
      { toFun := sol
        map_add' := fun f₁ f₂ => by
          symm; apply hsol_uniq (f₁ + f₂) (sol f₁ + sol f₂)
          rw [mul_add, map_add]
          have h1 := hsol_spec f₁; have h2 := hsol_spec f₂
          calc (sol f₁ + sol f₂) - (T5C (a * sol f₁) + T5C (a * sol f₂))
              = (sol f₁ - T5C (a * sol f₁)) + (sol f₂ - T5C (a * sol f₂)) := by abel
            _ = f₁ + f₂ := by rw [h1, h2]
        map_smul' := fun r f => by
          symm; apply hsol_uniq (r • f) (r • sol f)
          have hsm : a * (r • sol f) = r • (a * sol f) := by ext t; simp [mul_left_comm]
          rw [hsm, map_smul, ← smul_sub, hsol_spec f] }
      C_inv
      (fun f => hnorm_bound f (sol f) (hsol_spec f))
  refine ⟨Linv, LinearMap.mkContinuous_norm_le _ (by positivity) _, ?_, hsol_spec⟩
  intro h
  exact (hsol_uniq (h - T5C (a * h)) h rfl).symm

theorem contDiff_field5 : ContDiff ℝ 1 (field 5) := by
  obtain ⟨C_inv, hC_inv_pos, hLinv⟩ := linear_inv_exists
  obtain ⟨C_lip, hC_lip_pos, hLip⟩ := field5_lipschitz
  have hsrcDeriv_bd : ∀ (W : Field) (t : I), 0 ≤ srcDerivC W t ∧ srcDerivC W t ≤ 17 / 3 := fun W t =>
    ⟨srcDeriv_nonneg t (W t), (srcDeriv_lt t (W t)).le⟩
  let LinvOf : (Fin 5 → ℝ) → (Field →L[ℝ] Field) := fun c =>
    Classical.choose (hLinv (srcDerivC (field 5 c)) (hsrcDeriv_bd (field 5 c)))
  have hLinv_norm : ∀ c, ‖LinvOf c‖ ≤ C_inv := fun c =>
    (Classical.choose_spec (hLinv (srcDerivC (field 5 c)) (hsrcDeriv_bd (field 5 c)))).1
  have hLinv_left : ∀ c h, LinvOf c (h - T5C (srcDerivC (field 5 c) * h)) = h := fun c =>
    (Classical.choose_spec (hLinv (srcDerivC (field 5 c)) (hsrcDeriv_bd (field 5 c)))).2.1
  have hLinv_right : ∀ c f, LinvOf c f - T5C (srcDerivC (field 5 c) * LinvOf c f) = f := fun c =>
    (Classical.choose_spec (hLinv (srcDerivC (field 5 c)) (hsrcDeriv_bd (field 5 c)))).2.2
  have hhasFDeriv : ∀ c : Fin 5 → ℝ,
      HasFDerivAt (field 5) ((LinvOf c).comp lowPolyCLM) c := by
    intro c
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hns_fd := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_nsC (field 5 c)))
    rw [Asymptotics.isLittleO_iff] at hns_fd
    let ε' : ℝ := ε / (C_inv * (‖T5C‖ + 1) * C_lip)
    have hε' : 0 < ε' := by positivity
    have hev := hns_fd hε'
    rw [Metric.eventually_nhds_iff] at hev ⊢
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    refine ⟨δ / C_lip, by positivity, fun h hh => ?_⟩
    rw [dist_zero_right] at hh
    let ΔW : Field := field 5 (c + h) - field 5 c
    have hΔ_le : ‖ΔW‖ ≤ C_lip * ‖h‖ := by
      have := hLip (c + h) c; simpa [ΔW] using this
    have hΔ_lt : dist ΔW 0 < δ := by
      rw [dist_zero_right]
      calc ‖ΔW‖ ≤ C_lip * ‖h‖ := hΔ_le
        _ < C_lip * (δ / C_lip) := mul_lt_mul_of_pos_left hh hC_lip_pos
        _ = δ := by field_simp [hC_lip_pos.ne']
    have hrem := hδ hΔ_lt
    let r : Field := nsC (field 5 (c + h)) - nsC (field 5 c) - mulCLM (srcDerivC (field 5 c)) ΔW
    have hr_norm : ‖r‖ ≤ ε' * ‖ΔW‖ := by
      have heq : field 5 c + ΔW = field 5 (c + h) := by dsimp only [ΔW]; abel
      simpa only [r, heq] using hrem
    have hL_eq : ΔW - T5C (srcDerivC (field 5 c) * ΔW) = lowPolyCLM h + T5C r := by
      have h1 := field_fixed (c + h); have h2 := field_fixed c
      have hlow : lowPolyC (c + h) - lowPolyC c = lowPolyCLM h := by
        change lowPolyCLM (c + h) - lowPolyCLM c = lowPolyCLM h
        rw [← map_sub]; simp
      have hns_sub : nsC (field 5 (c + h)) - nsC (field 5 c) - srcDerivC (field 5 c) * ΔW = r := rfl
      calc ΔW - T5C (srcDerivC (field 5 c) * ΔW)
          = (lowPolyC (c + h) + T5C (nsC (field 5 (c + h)))) -
              (lowPolyC c + T5C (nsC (field 5 c))) - T5C (srcDerivC (field 5 c) * ΔW) := by
              dsimp only [ΔW]; rw [← h1, ← h2]
        _ = (lowPolyC (c + h) - lowPolyC c) +
              T5C (nsC (field 5 (c + h)) - nsC (field 5 c) - srcDerivC (field 5 c) * ΔW) := by
              rw [map_sub, map_sub]; abel
        _ = lowPolyCLM h + T5C r := by rw [hlow, hns_sub]
    have hdiff_eq : field 5 (c + h) - field 5 c - ((LinvOf c).comp lowPolyCLM) h = LinvOf c (T5C r) := by
      have h1 := congrArg (LinvOf c) hL_eq
      rw [hLinv_left c ΔW, map_add] at h1
      change ΔW - LinvOf c (lowPolyCLM h) = _
      rw [h1]; abel
    rw [hdiff_eq]
    calc ‖LinvOf c (T5C r)‖
        ≤ ‖LinvOf c‖ * ‖T5C r‖ := (LinvOf c).le_opNorm _
      _ ≤ C_inv * (‖T5C‖ * ‖r‖) :=
          mul_le_mul (hLinv_norm c) (T5C.le_opNorm r) (norm_nonneg _) hC_inv_pos.le
      _ ≤ C_inv * ((‖T5C‖ + 1) * (ε' * (C_lip * ‖h‖))) := by
          have h1 : ‖T5C‖ * ‖r‖ ≤ (‖T5C‖ + 1) * (ε' * (C_lip * ‖h‖)) :=
            mul_le_mul (by linarith [norm_nonneg T5C]) (hr_norm.trans (mul_le_mul_of_nonneg_left hΔ_le hε'.le))
              (norm_nonneg r) (by positivity)
          exact mul_le_mul_of_nonneg_left h1 hC_inv_pos.le
      _ = ε * ‖h‖ := by
          dsimp only [ε']
          have hden : C_inv * (‖T5C‖ + 1) * C_lip ≠ 0 := by positivity
          field_simp [hden]
  have hcont_field : Continuous (field 5) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨C_lip, hC_lip_pos.le⟩) fun c₁ c₂ => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]; exact hLip c₁ c₂
  have hcont_Linv : Continuous LinvOf := by
    let L : (Fin 5 → ℝ) → (Field →L[ℝ] Field) := fun c =>
      ContinuousLinearMap.id ℝ Field - T5C.comp (mulCLM (srcDerivC (field 5 c)))
    have hL_cont : Continuous L := by
      refine continuous_const.sub ?_
      have hcompL : Continuous (fun M : Field →L[ℝ] Field => T5C.comp M) :=
        (ContinuousLinearMap.compL ℝ Field Field Field T5C).continuous
      exact hcompL.comp (continuous_mulCLM.comp (continuous_srcDerivC.comp hcont_field))
    rw [continuous_iff_continuousAt]
    intro c
    refine (tendsto_iff_norm_sub_tendsto_zero (f := LinvOf)).mpr (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    have hL_at := Metric.tendsto_nhds.mp ((tendsto_iff_norm_sub_tendsto_zero (f := L)).mp (hL_cont.continuousAt (x := c)))
    have hev := hL_at (ε / (C_inv ^ 2)) (by positivity)
    filter_upwards [hev] with c' hc'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (L c' - L c))] at hc'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (LinvOf c' - LinvOf c))]
    have hres_id : LinvOf c' - LinvOf c = (LinvOf c').comp ((L c - L c').comp (LinvOf c)) := by
      apply ContinuousLinearMap.ext; intro f
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, L,
        ContinuousLinearMap.id_apply, mulCLM]
      have hr1 := hLinv_right c f
      have hl1 := hLinv_left c' (LinvOf c f)
      have hsub_eq : (LinvOf c f - T5C (srcDerivC (field 5 c) * LinvOf c f)) -
          (LinvOf c f - T5C (srcDerivC (field 5 c') * LinvOf c f)) =
          f - (LinvOf c f - T5C (srcDerivC (field 5 c') * LinvOf c f)) := by
        rw [hr1]
      change LinvOf c' f - LinvOf c f =
        LinvOf c' ((LinvOf c f - T5C (srcDerivC (field 5 c) * LinvOf c f)) -
          (LinvOf c f - T5C (srcDerivC (field 5 c') * LinvOf c f)))
      rw [hsub_eq, map_sub, hl1]
    rw [hres_id]
    have hLd : ‖L c - L c'‖ < ε / (C_inv ^ 2) := by
      rw [show L c - L c' = -(L c' - L c) by abel, ContinuousLinearMap.opNorm_neg]; exact hc'
    calc ‖(LinvOf c').comp ((L c - L c').comp (LinvOf c))‖
        ≤ ‖LinvOf c'‖ * ‖(L c - L c').comp (LinvOf c)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖LinvOf c'‖ * (‖L c - L c'‖ * ‖LinvOf c‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ C_inv * (‖L c - L c'‖ * C_inv) :=
          mul_le_mul (hLinv_norm c') (mul_le_mul_of_nonneg_left (hLinv_norm c) (ContinuousLinearMap.opNorm_nonneg _))
            (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)) hC_inv_pos.le
      _ < C_inv * ((ε / (C_inv ^ 2)) * C_inv) := by gcongr
      _ = ε := by field_simp [hC_inv_pos.ne']
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun c => (hhasFDeriv c).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (field 5) = fun c => (LinvOf c).comp lowPolyCLM := by
    funext c; exact (hhasFDeriv c).fderiv
  rw [hfderiv_eq]
  have hcompR : Continuous (fun M : Field →L[ℝ] Field => M.comp lowPolyCLM) :=
    ((ContinuousLinearMap.compL ℝ (Fin 5 → ℝ) Field Field).flip lowPolyCLM).continuous
  exact hcompR.comp hcont_Linv

theorem conjunct4 : ContDiff ℝ 1 (residual 5) := by
  have hns_cd : ContDiff ℝ 1 nsC := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun W => (hasFDerivAt_nsC W).differentiableAt, ?_⟩
    have hfderiv_eq : fderiv ℝ nsC = fun W => mulCLM (srcDerivC W) := by
      funext W; exact (hasFDerivAt_nsC W).fderiv
    rw [hfderiv_eq]
    exact continuous_mulCLM.comp continuous_srcDerivC
  rw [contDiff_pi]
  intro i
  have hfun : (fun c : Fin 5 → ℝ => residual 5 c i) =
      fun c => ((1 / ((i.val : ℝ) + 1)) • cfCLM i.val) (nsC (field 5 c)) -
        (ContinuousLinearMap.proj i : (Fin 5 → ℝ) →L[ℝ] ℝ) c := by
    funext c
    change cf (ns (field 5 c)) i.val / ((i.val : ℝ) + 1) - c i =
      (1 / ((i.val : ℝ) + 1)) * cf (nsC (field 5 c)) i.val - c i
    have hns_eq : cf (ns (field 5 c)) i.val = cf (nsC (field 5 c)) i.val := rfl
    rw [hns_eq, div_eq_inv_mul, one_div]
  rw [hfun]
  exact (((1 / ((i.val : ℝ) + 1)) • cfCLM i.val).contDiff.comp (hns_cd.comp contDiff_field5)).sub
    (ContinuousLinearMap.proj i : (Fin 5 → ℝ) →L[ℝ] ℝ).contDiff

end GraphAndSmooth

end

end TfcRoute251
