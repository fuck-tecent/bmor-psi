import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.Defs

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators FourierTransform Convolution


-- Layer 1: Generalized affine class, Lipschitz bound, trivial and large-M bounds

lemma aff_continuous_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun u => ∑ i ∈ s, f i u) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u := by
      ext u; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

lemma aff_integrable_finset_sum_mu {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (μ : Measure ℝ) (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun u => ∑ i ∈ s, f i u) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u := by
      ext u; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

lemma aff_integral_finset_sum_mu {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure ℝ) (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ u : ℝ, (∑ i ∈ s, f i u) ∂μ = ∑ i ∈ s, ∫ u : ℝ, f i u ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs_each : ∀ i ∈ s, Integrable (f i) μ := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    have hfs := aff_integrable_finset_sum_mu μ s f hfs_each
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih hfs_each]

lemma aff_integrable_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, Integrable (f i) volume) : Integrable (fun u => ∑ i ∈ s, f i u) volume :=
  aff_integrable_finset_sum_mu volume s f hf

lemma aff_integral_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ u : ℝ, (∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u : ℝ, f i u :=
  aff_integral_finset_sum_mu volume s f hf

def aff_m1Set (M₁ : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁ : ℤ)).filter
    (fun m₁ => (M₁ : ℤ) ≤ |m₁| ∧ |m₁| ≤ (2 * M₁ : ℤ))

def aff_sum (M₁ M₂ M₃ : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  Finset.sum (aff_m1Set M₁) (fun m₁ =>
    Finset.sum (Finset.Icc M₂ (2 * M₂)) (fun m₂ =>
      Finset.sum (Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ)) (fun m₃ =>
        f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ)))))

def aff_energy (M₁ M₂ M₃ : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ u : ℝ, (aff_sum M₁ M₂ M₃ f u) ^ 2

def aff_Good (T R : ℝ) (K : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧
  (∀ u : ℝ, 0 ≤ f u) ∧
  (∀ u : ℝ, u ∉ Set.Icc (-R) R → f u = 0) ∧
  (∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ ξ : ℝ, ξ ≠ 0 →
    ‖gmFourier (fun u => (f u : ℂ)) ξ‖ ≤
      K j ε * T ^ ε * (T / |ξ|) ^ j * (T ^ 2 * ∫ u : ℝ, f u))

lemma aff_Good_of_GoodAffineFn {T : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : GoodAffineFn T K f) : aff_Good T 20 K f := by
  refine ⟨hf.1, hf.2.1, ?_, hf.2.2.2⟩
  intro u hu
  apply hf.2.2.1 u
  intro hmem
  exact hu ⟨by linarith [hmem.1], hmem.2⟩

lemma aff_Good_mono_R {T R₁ R₂ : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hR : R₁ ≤ R₂) (hf : aff_Good T R₁ K f) : aff_Good T R₂ K f := by
  refine ⟨hf.1, hf.2.1, ?_, hf.2.2.2⟩
  intro u hu
  apply hf.2.2.1 u
  intro hmem
  exact hu ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

lemma aff_Good_hasCompactSupport {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : aff_Good T R K f) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro u hu
  by_contra hnot
  exact hu (hf.2.2.1 u hnot)

lemma aff_Good_integrable {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : aff_Good T R K f) : Integrable f volume :=
  hf.1.integrable_of_hasCompactSupport (aff_Good_hasCompactSupport hf)

lemma aff_Good_integrable_sq {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : aff_Good T R K f) : Integrable (fun u : ℝ => f u ^ 2) volume := by
  refine (hf.1.pow 2).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro u hu
  by_contra hnot
  have h0 : f u = 0 := hf.2.2.1 u hnot
  exact hu (by simp [h0])

lemma aff_Good_integrable_complex {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : aff_Good T R K f) : Integrable (fun u : ℝ => (f u : ℂ)) volume :=
  (aff_Good_integrable hf).ofReal

lemma aff_Good_integral_nonneg {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : aff_Good T R K f) : 0 ≤ ∫ u : ℝ, f u :=
  integral_nonneg hf.2.1

lemma aff_Good_norm_fourier_le {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : aff_Good T R K f) (ξ : ℝ) :
    ‖gmFourier (fun u => (f u : ℂ)) ξ‖ ≤ ∫ u : ℝ, f u := by
  unfold gmFourier
  have h1 := Real.norm_fourier_le_integral_norm (fun u : ℝ => (f u : ℂ)) ξ
  refine h1.trans_eq ?_
  congr 1 with u
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf.2.1 u)]

lemma aff_Good_eq_zero_of_integral_zero {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : aff_Good T R K f) (h0 : ∫ u : ℝ, f u = 0) : ∀ u : ℝ, f u = 0 := by
  intro u
  by_contra hne
  have hpos : 0 < f u := lt_of_le_of_ne (hf.2.1 u) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.1.continuousAt (f u / 2) (by linarith)
  have hge : ∀ x ∈ Set.Icc (u - δ / 2) (u + δ / 2), f u / 2 ≤ f x := by
    intro x hx
    have hdist : dist x u < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hfx := hball hdist
    rw [Real.dist_eq, abs_lt] at hfx
    linarith [hfx.1]
  have hint := aff_Good_integrable hf
  have hlow : (f u / 2) * δ ≤ ∫ x in Set.Icc (u - δ / 2) (u + δ / 2), f x := by
    calc (f u / 2) * δ
        = ∫ _x in Set.Icc (u - δ / 2) (u + δ / 2), (f u / 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
      _ ≤ ∫ x in Set.Icc (u - δ / 2) (u + δ / 2), f x :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
            measurableSet_Icc hge
  have hle : ∫ x in Set.Icc (u - δ / 2) (u + δ / 2), f x ≤ ∫ x : ℝ, f x :=
    setIntegral_le_integral hint (ae_of_all _ hf.2.1)
  nlinarith

lemma aff_Good_scale {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : aff_Good T R K f) :
    aff_Good T R K (fun u => c * f u) := by
  refine ⟨continuous_const.mul hf.1, fun u => mul_nonneg hc.le (hf.2.1 u), ?_, ?_⟩
  · intro u hu
    dsimp only
    rw [hf.2.2.1 u hu, mul_zero]
  · intro j ε hε ξ hξ
    have hF : gmFourier (fun u => ((c * f u : ℝ) : ℂ)) ξ =
        (c : ℂ) * gmFourier (fun u => (f u : ℂ)) ξ := by
      unfold gmFourier
      simp only [Real.fourier_real_eq, Complex.ofReal_mul]
      rw [← integral_const_mul]
      congr 1 with u
      rw [Circle.smul_def, Circle.smul_def]
      ring
    rw [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, integral_const_mul]
    have hbd := hf.2.2.2 j ε hε ξ hξ
    calc c * ‖gmFourier (fun u => (f u : ℂ)) ξ‖
        ≤ c * (K j ε * T ^ ε * (T / |ξ|) ^ j * (T ^ 2 * ∫ u, f u)) :=
          mul_le_mul_of_nonneg_left hbd hc.le
      _ = K j ε * T ^ ε * (T / |ξ|) ^ j * (T ^ 2 * (c * ∫ u, f u)) := by ring

lemma aff_m1Set_card_le (M₁ : ℕ) (hM₁ : 1 ≤ M₁) :
    ((aff_m1Set M₁).card : ℝ) ≤ 4 * (M₁ : ℝ) := by
  have hsub : aff_m1Set M₁ ⊆
      Finset.Icc (M₁ : ℤ) (2 * M₁ : ℤ) ∪ Finset.Icc (-(2 * M₁ : ℤ)) (-(M₁ : ℤ)) := by
    intro m hm
    rw [aff_m1Set, Finset.mem_filter] at hm
    rcases hm.2 with ⟨hlo, hhi⟩
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    rcases le_or_gt 0 m with hm0 | hm0
    · left
      rw [abs_of_nonneg hm0] at hlo hhi
      exact ⟨hlo, hhi⟩
    · right
      rw [abs_of_neg hm0] at hlo hhi
      omega
  have hcard : (aff_m1Set M₁).card ≤
      (Finset.Icc (M₁ : ℤ) (2 * M₁ : ℤ)).card +
      (Finset.Icc (-(2 * M₁ : ℤ)) (-(M₁ : ℤ))).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc1 : (Finset.Icc (M₁ : ℤ) (2 * M₁ : ℤ)).card = M₁ + 1 := by
    rw [Int.card_Icc]; omega
  have hc2 : (Finset.Icc (-(2 * M₁ : ℤ)) (-(M₁ : ℤ))).card = M₁ + 1 := by
    rw [Int.card_Icc]; omega
  rw [hc1, hc2] at hcard
  have hle : (aff_m1Set M₁).card ≤ 4 * M₁ := by omega
  exact_mod_cast hle

lemma aff_Icc_M2_card_le (M₂ : ℕ) (hM₂ : 1 ≤ M₂) :
    ((Finset.Icc M₂ (2 * M₂)).card : ℝ) ≤ 2 * (M₂ : ℝ) := by
  have hc : (Finset.Icc M₂ (2 * M₂)).card = M₂ + 1 := by
    rw [Nat.card_Icc]; omega
  have hle : (Finset.Icc M₂ (2 * M₂)).card ≤ 2 * M₂ := by omega
  exact_mod_cast hle

lemma aff_Icc_100M3_card_le (M₃ : ℕ) (hM₃ : 1 ≤ M₃) :
    ((Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ)).card : ℝ) ≤ 201 * (M₃ : ℝ) := by
  have hc : (Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ)).card = 200 * M₃ + 1 := by
    rw [Int.card_Icc]; omega
  have hle : (Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ)).card ≤ 201 * M₃ := by omega
  exact_mod_cast hle

lemma aff_sum_continuous {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (M₁ M₂ M₃ : ℕ) (hf : aff_Good T R K f) :
    Continuous (aff_sum M₁ M₂ M₃ f) := by
  unfold aff_sum
  refine aff_continuous_finset_sum _ _ fun m₁ _ =>
    aff_continuous_finset_sum _ _ fun m₂ _ =>
      aff_continuous_finset_sum _ _ fun m₃ _ => ?_
  exact hf.1.comp (by fun_prop)

lemma aff_sum_nonneg {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (M₁ M₂ M₃ : ℕ) (hf : aff_Good T R K f) (u : ℝ) :
    0 ≤ aff_sum M₁ M₂ M₃ f u := by
  unfold aff_sum
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hf.2.1 _

lemma aff_sum_support {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {M M₁ M₂ M₃ : ℕ} (hR : 0 ≤ R) (hM₁ : 1 ≤ M₁) (hM₂_pos : 1 ≤ M₂)
    (hM₂ : M₂ ≤ M) (hM₃ : M₃ ≤ M)
    (hf : aff_Good T R K f) {u : ℝ} (hu : (2 * R + 100) * (M : ℝ) / (M₁ : ℝ) < |u|) :
    aff_sum M₁ M₂ M₃ f u = 0 := by
  unfold aff_sum
  refine Finset.sum_eq_zero fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ hm₂ =>
    Finset.sum_eq_zero fun m₃ hm₃ => ?_
  apply hf.2.2.1
  intro hmem
  rw [aff_m1Set, Finset.mem_filter] at hm₁
  rw [Finset.mem_Icc] at hm₂ hm₃
  have hm1_ge : (M₁ : ℝ) ≤ |(m₁ : ℝ)| := by
    have : (M₁ : ℤ) ≤ |m₁| := hm₁.2.1
    exact_mod_cast this
  have hm2_le : (m₂ : ℝ) ≤ 2 * (M : ℝ) := by
    have : m₂ ≤ 2 * M := by omega
    exact_mod_cast this
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by
    exact_mod_cast (by omega : 0 < m₂)
  have hm3_abs : |(m₃ : ℝ)| ≤ 100 * (M : ℝ) := by
    have h1 : |m₃| ≤ 100 * (M₃ : ℤ) := abs_le.mpr ⟨hm₃.1, hm₃.2⟩
    have h2 : (100 * (M₃ : ℤ)) ≤ 100 * (M : ℤ) := by omega
    have h3 : |m₃| ≤ 100 * (M : ℤ) := h1.trans h2
    exact_mod_cast h3
  have habs_div : |((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ)| ≤ R :=
    abs_le.mpr ⟨hmem.1, hmem.2⟩
  rw [abs_div, abs_of_pos hm2_pos, div_le_iff₀ hm2_pos] at habs_div
  have htri : |(m₁ : ℝ) * u| ≤ |(m₁ : ℝ) * u + (m₃ : ℝ)| + |(m₃ : ℝ)| := by
    have := abs_add_le ((m₁ : ℝ) * u + (m₃ : ℝ)) (-(m₃ : ℝ))
    simpa [abs_neg] using this
  have hmu_le : |(m₁ : ℝ)| * |u| ≤ (2 * R + 100) * (M : ℝ) := by
    rw [← abs_mul]
    calc |(m₁ : ℝ) * u|
        ≤ R * (m₂ : ℝ) + 100 * (M : ℝ) := by linarith
      _ ≤ R * (2 * (M : ℝ)) + 100 * (M : ℝ) := by nlinarith
      _ = (2 * R + 100) * (M : ℝ) := by ring
  have hm1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hmul : (2 * R + 100) * (M : ℝ) < |u| * (M₁ : ℝ) := (div_lt_iff₀ hm1_pos).mp hu
  have hmul2 : (M₁ : ℝ) * |u| ≤ |(m₁ : ℝ)| * |u| :=
    mul_le_mul_of_nonneg_right hm1_ge (abs_nonneg u)
  linarith

lemma aff_sum_integrable_sq {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {M M₁ M₂ M₃ : ℕ} (hR : 0 ≤ R) (hM₁ : 1 ≤ M₁) (hM₂_pos : 1 ≤ M₂)
    (hM₂ : M₂ ≤ M) (hM₃ : M₃ ≤ M)
    (hf : aff_Good T R K f) :
    Integrable (fun u : ℝ => (aff_sum M₁ M₂ M₃ f u) ^ 2) volume := by
  let B := (2 * R + 100) * (M : ℝ) / (M₁ : ℝ)
  refine ((aff_sum_continuous M₁ M₂ M₃ hf).pow 2).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -B) (b := B)) ?_
  intro u hu
  by_contra hnot
  have hlt : B < |u| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by
        have hB : 0 ≤ B := by positivity
        linarith)]
      linarith
    · rw [abs_of_pos (by
        have hB : 0 ≤ B := by positivity
        linarith)]
      exact h2
  have h0 := aff_sum_support hR hM₁ hM₂_pos hM₂ hM₃ hf hlt
  exact hu (by simp [h0])

lemma aff_energy_ge_gmAffineEnergy {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {M M₁ M₂ M₃ : ℕ} (hR : 0 ≤ R) (hM₁ : 1 ≤ M₁) (hM₂_pos : 1 ≤ M₂)
    (hM₂ : M₂ ≤ M) (hM₃ : M₃ ≤ M)
    (hf : aff_Good T R K f) :
    gmAffineEnergy M₁ M₂ M₃ f ≤ aff_energy M₁ M₂ M₃ f := by
  unfold gmAffineEnergy aff_energy
  have hle : ∀ u : ℝ, (gmAffineSum M₁ M₂ M₃ f u) ^ 2 ≤ (aff_sum M₁ M₂ M₃ f u) ^ 2 := by
    intro u
    have h0 : 0 ≤ gmAffineSum M₁ M₂ M₃ f u := by
      unfold gmAffineSum
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hf.2.1 _
    have h1 : gmAffineSum M₁ M₂ M₃ f u ≤ aff_sum M₁ M₂ M₃ f u := by
      unfold gmAffineSum aff_sum aff_m1Set
      refine Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf.2.1 _)
      intro m₃ hm₃
      rw [Finset.mem_Icc] at hm₃ ⊢
      omega
    nlinarith
  have hint_rhs := aff_sum_integrable_sq hR hM₁ hM₂_pos hM₂ hM₃ hf
  have hint_lhs : Integrable (fun u : ℝ => (gmAffineSum M₁ M₂ M₃ f u) ^ 2) volume := by
    have hcont : Continuous (fun u : ℝ => (gmAffineSum M₁ M₂ M₃ f u) ^ 2) := by
      refine Continuous.pow ?_ 2
      unfold gmAffineSum
      exact aff_continuous_finset_sum _ _ fun _ _ =>
        aff_continuous_finset_sum _ _ fun _ _ =>
          aff_continuous_finset_sum _ _ fun _ _ => hf.1.comp (by fun_prop)
    refine hint_rhs.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle u
  exact integral_mono hint_lhs hint_rhs hle

lemma aff_integral_comp_affine {f : ℝ → ℝ} {a b c : ℝ} (ha : a ≠ 0) (hc : 0 < c) :
    ∫ u : ℝ, f ((a * u + b) / c) = (c / |a|) * ∫ w : ℝ, f w := by
  have h1 : (fun u : ℝ => f ((a * u + b) / c)) = (fun u : ℝ => f ((a / c) * u + b / c)) := by
    ext u; ring_nf
  rw [h1]
  have h2 : ∫ u : ℝ, f ((a / c) * u + b / c) =
      ∫ u : ℝ, f ((a / c) * (u + b / a)) := by
    congr 1 with u
    congr 1
    field_simp [ha, hc.ne']
  rw [h2, integral_add_right_eq_self (fun u : ℝ => f ((a / c) * u)) (b / a)]
  rw [Measure.integral_comp_mul_left (g := f) (a / c)]
  rw [smul_eq_mul, abs_inv, abs_div, abs_of_pos hc, inv_div]

lemma aff_energy_trivial_bound {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {M M₁ M₂ M₃ : ℕ} (hR : 0 ≤ R) (hM₁ : 1 ≤ M₁) (hM₁M : M₁ ≤ M)
    (hM₂ : 1 ≤ M₂) (hM₂M : M₂ ≤ M) (hM₃ : 1 ≤ M₃) (hM₃M : M₃ ≤ M)
    (hf : aff_Good T R K f) :
    aff_energy M₁ M₂ M₃ f ≤ 5175392 * (M : ℝ) ^ 6 * ∫ u : ℝ, f u ^ 2 := by
  let S₁ := aff_m1Set M₁
  let S₂ := Finset.Icc M₂ (2 * M₂)
  let S₃ := Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ)
  let S := S₁ ×ˢ (S₂ ×ˢ S₃)
  have hsum_eq : ∀ u : ℝ, aff_sum M₁ M₂ M₃ f u =
      ∑ p ∈ S, f (((p.1 : ℝ) * u + (p.2.2 : ℝ)) / (p.2.1 : ℝ)) := by
    intro u
    simp only [aff_sum, S, S₁, S₂, S₃, Finset.sum_product]
  have hcs : ∀ u : ℝ, (aff_sum M₁ M₂ M₃ f u) ^ 2 ≤
      (S.card : ℝ) * ∑ p ∈ S, f (((p.1 : ℝ) * u + (p.2.2 : ℝ)) / (p.2.1 : ℝ)) ^ 2 := by
    intro u
    rw [hsum_eq u]
    exact sq_sum_le_card_mul_sum_sq (s := S)
      (f := fun p => f (((p.1 : ℝ) * u + (p.2.2 : ℝ)) / (p.2.1 : ℝ)))
  have hint_term : ∀ p ∈ S,
      Integrable (fun u : ℝ => f (((p.1 : ℝ) * u + (p.2.2 : ℝ)) / (p.2.1 : ℝ)) ^ 2) volume := by
    intro p hp
    simp only [S, S₁, S₂, S₃, Finset.mem_product, aff_m1Set, Finset.mem_filter,
      Finset.mem_Icc] at hp
    have hp1 : (p.1 : ℝ) ≠ 0 := by
      have h1 : (1 : ℤ) ≤ (M₁ : ℤ) := by exact_mod_cast hM₁
      have h2 : (M₁ : ℤ) ≤ |p.1| := hp.1.2.1
      have h3 : p.1 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at h2; linarith
      exact_mod_cast h3
    have hp2 : (0 : ℝ) < (p.2.1 : ℝ) := by
      have : 0 < p.2.1 := by omega
      exact_mod_cast this
    have hsq := aff_Good_integrable_sq hf
    have heq : (fun u : ℝ => f (((p.1 : ℝ) * u + (p.2.2 : ℝ)) / (p.2.1 : ℝ)) ^ 2) =
        (fun u : ℝ => (fun w => f w ^ 2)
          (((p.1 : ℝ) / (p.2.1 : ℝ)) * u + (p.2.2 : ℝ) / (p.2.1 : ℝ))) := by
      ext u; congr 1; congr 1; ring
    rw [heq]
    have hne : (p.1 : ℝ) / (p.2.1 : ℝ) ≠ 0 := div_ne_zero hp1 hp2.ne'
    exact (hsq.comp_add_right ((p.2.2 : ℝ) / (p.2.1 : ℝ))).comp_mul_left' hne
  have hint_sum : Integrable (fun u : ℝ =>
      (S.card : ℝ) * ∑ p ∈ S, f (((p.1 : ℝ) * u + (p.2.2 : ℝ)) / (p.2.1 : ℝ)) ^ 2) volume :=
    (aff_integrable_finset_sum S _ hint_term).const_mul _
  have hE_le : aff_energy M₁ M₂ M₃ f ≤
      (S.card : ℝ) * ∑ p ∈ S, ∫ u : ℝ, f (((p.1 : ℝ) * u + (p.2.2 : ℝ)) / (p.2.1 : ℝ)) ^ 2 := by
    unfold aff_energy
    calc ∫ u, (aff_sum M₁ M₂ M₃ f u) ^ 2
        ≤ ∫ u, (S.card : ℝ) * ∑ p ∈ S, f (((p.1 : ℝ) * u + (p.2.2 : ℝ)) / (p.2.1 : ℝ)) ^ 2 :=
          integral_mono (aff_sum_integrable_sq hR hM₁ hM₂ hM₂M hM₃M hf) hint_sum hcs
      _ = (S.card : ℝ) * ∫ u, ∑ p ∈ S, f (((p.1 : ℝ) * u + (p.2.2 : ℝ)) / (p.2.1 : ℝ)) ^ 2 :=
          integral_const_mul _ _
      _ = (S.card : ℝ) * ∑ p ∈ S, ∫ u, f (((p.1 : ℝ) * u + (p.2.2 : ℝ)) / (p.2.1 : ℝ)) ^ 2 := by
          rw [aff_integral_finset_sum S _ hint_term]
  have hterm_le : ∀ p ∈ S,
      ∫ u : ℝ, f (((p.1 : ℝ) * u + (p.2.2 : ℝ)) / (p.2.1 : ℝ)) ^ 2 ≤
        (2 * (M₂ : ℝ) / (M₁ : ℝ)) * ∫ w : ℝ, f w ^ 2 := by
    intro p hp
    simp only [S, S₁, S₂, S₃, Finset.mem_product, aff_m1Set, Finset.mem_filter,
      Finset.mem_Icc] at hp
    have hp1_ge : (M₁ : ℝ) ≤ |(p.1 : ℝ)| := by
      have : (M₁ : ℤ) ≤ |p.1| := hp.1.2.1
      exact_mod_cast this
    have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
    have hp1_ne : (p.1 : ℝ) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hp1_ge; linarith
    have hp2_pos : (0 : ℝ) < (p.2.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.2.1)
    have hp2_le : (p.2.1 : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hp.2.1.2
    have heq := aff_integral_comp_affine (f := fun w => f w ^ 2) hp1_ne hp2_pos (b := (p.2.2 : ℝ))
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _)
    exact div_le_div₀ (by positivity) hp2_le hM1_pos hp1_ge
  have hS_card : (S.card : ℝ) ≤ 1608 * (M₁ : ℝ) * (M₂ : ℝ) * (M₃ : ℝ) := by
    have hcard : S.card = S₁.card * (S₂.card * S₃.card) := by
      simp [S, Finset.card_product]
    rw [hcard, Nat.cast_mul, Nat.cast_mul]
    have h1 := aff_m1Set_card_le M₁ hM₁
    have h2 := aff_Icc_M2_card_le M₂ hM₂
    have h3 := aff_Icc_100M3_card_le M₃ hM₃
    have : (S₁.card : ℝ) * ((S₂.card : ℝ) * (S₃.card : ℝ)) ≤
        (4 * (M₁ : ℝ)) * ((2 * (M₂ : ℝ)) * (201 * (M₃ : ℝ))) := by
      gcongr
    linarith
  have hM1_le : (M₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₁M
  have hM2_le : (M₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₂M
  have hM3_le : (M₃ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₃M
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hsq_nonneg : 0 ≤ ∫ w : ℝ, f w ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hmono : (M₁ : ℝ) * (M₂ : ℝ) ^ 3 * (M₃ : ℝ) ^ 2 ≤ (M : ℝ) ^ 6 := by
    have : (M₁ : ℝ) * (M₂ : ℝ) ^ 3 * (M₃ : ℝ) ^ 2 ≤ (M : ℝ) * (M : ℝ) ^ 3 * (M : ℝ) ^ 2 := by
      gcongr
    linarith
  calc aff_energy M₁ M₂ M₃ f
      ≤ (S.card : ℝ) * ∑ _p ∈ S, ((2 * (M₂ : ℝ) / (M₁ : ℝ)) * ∫ w : ℝ, f w ^ 2) :=
        hE_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (Nat.cast_nonneg _))
    _ = (S.card : ℝ) ^ 2 * (2 * (M₂ : ℝ) / (M₁ : ℝ)) * ∫ w : ℝ, f w ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (1608 * (M₁ : ℝ) * (M₂ : ℝ) * (M₃ : ℝ)) ^ 2 * (2 * (M₂ : ℝ) / (M₁ : ℝ)) *
          ∫ w : ℝ, f w ^ 2 := by
        gcongr
    _ = 5171328 * ((M₁ : ℝ) * (M₂ : ℝ) ^ 3 * (M₃ : ℝ) ^ 2) * ∫ w : ℝ, f w ^ 2 := by
        field_simp [hM1_pos.ne']
        ring
    _ ≤ 5175392 * (M : ℝ) ^ 6 * ∫ w : ℝ, f w ^ 2 := by
        have h1 : (5171328 : ℝ) ≤ 5175392 := by norm_num
        gcongr

lemma aff_norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.sq_norm, Complex.exp_mul_I]
    have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.normSq_apply, hre, him]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have h1 := Real.sin_sq_add_cos_sq (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        linarith
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [htrig, sq_abs]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

lemma aff_integrable_inv_pow_Ioi {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) :
    IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(k : ℤ))) (Set.Ioi a) volume := by
  have hlt : (-(k : ℝ)) < -1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hi := integrableOn_Ioi_rpow_of_lt hlt ha
  refine hi.congr_fun ?_ measurableSet_Ioi
  intro ξ hξ
  dsimp only
  rw [Set.mem_Ioi] at hξ
  rw [abs_of_pos (ha.trans hξ), show -(k : ℝ) = ((-(k : ℤ) : ℤ) : ℝ) by simp, Real.rpow_intCast]

lemma aff_integrable_inv_pow_Iio {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) :
    IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(k : ℤ))) (Set.Iio (-a)) volume := by
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume
  have hpre : Set.Iio (-a) = (fun x : ℝ => -x) ⁻¹' Set.Ioi a := by
    ext ξ; simp [Set.mem_Iio]
  rw [hpre]
  have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
    (aff_integrable_inv_pow_Ioi ha hk)
  refine h1.congr_fun ?_ (measurableSet_Ioi.preimage continuous_neg.measurable)
  intro ξ _
  simp

lemma aff_set_abs_gt_eq (a : ℝ) : {ξ : ℝ | a < |ξ|} = Set.Ioi a ∪ Set.Iio (-a) := by
  ext ξ
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)

lemma aff_integral_inv_pow_abs_gt {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) :
    ∫ ξ in {ξ : ℝ | a < |ξ|}, |ξ| ^ (-(k : ℤ)) =
      2 * a ^ (1 - (k : ℝ)) / ((k : ℝ) - 1) := by
  have hset := aff_set_abs_gt_eq a
  have hdisj : Disjoint (Set.Ioi a) (Set.Iio (-a)) := by
    rw [Set.disjoint_left]
    intro ξ h1 h2
    rw [Set.mem_Ioi] at h1; rw [Set.mem_Iio] at h2; linarith
  have hi1 := aff_integrable_inv_pow_Ioi ha hk
  have hi2 := aff_integrable_inv_pow_Iio ha hk
  rw [hset, setIntegral_union hdisj measurableSet_Iio hi1 hi2]
  have hneg : ∫ ξ in Set.Iio (-a), |ξ| ^ (-(k : ℤ)) = ∫ ξ in Set.Ioi a, |ξ| ^ (-(k : ℤ)) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self]
    congr 1 with ξ
    by_cases h : ξ ∈ Set.Ioi a
    · have h' : -ξ ∈ Set.Iio (-a) := by rw [Set.mem_Ioi] at h; rw [Set.mem_Iio]; linarith
      simp [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : -ξ ∉ Set.Iio (-a) := by
        rw [Set.mem_Ioi] at h; rw [Set.mem_Iio]; linarith
      simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [hneg]
  have hval : ∫ ξ in Set.Ioi a, |ξ| ^ (-(k : ℤ)) = a ^ (1 - (k : ℝ)) / ((k : ℝ) - 1) := by
    have hcongr : ∫ ξ in Set.Ioi a, |ξ| ^ (-(k : ℤ)) = ∫ ξ in Set.Ioi a, ξ ^ (-(k : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
      rw [abs_of_pos (ha.trans hξ)]
      rw [show -(k : ℝ) = ((-(k : ℤ) : ℤ) : ℝ) by simp, Real.rpow_intCast]
    rw [hcongr]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlt : (-(k : ℝ)) < -1 := by linarith
    rw [integral_Ioi_rpow_of_lt hlt ha]
    have hne1 : (1 - (k : ℝ)) ≠ 0 := by linarith
    have hne2 : ((k : ℝ) - 1) ≠ 0 := by linarith
    have hexp : -(k : ℝ) + 1 = 1 - (k : ℝ) := by ring
    rw [hexp]
    field_simp [hne1, hne2]
    ring
  rw [hval]
  ring

lemma aff_Good_fourier_integrable {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hT : 2 ≤ T) (_hK : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε)
    (hf : aff_Good T R K f) :
    Integrable (gmFourier (fun u => (f u : ℂ))) volume ∧
    Integrable (fun ξ : ℝ => |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖) volume := by
  have hTpos : 0 < T := by linarith
  have hcont : Continuous (gmFourier (fun u => (f u : ℂ))) := by
    unfold gmFourier
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (aff_Good_integrable_complex hf)
  have hdom : ∀ ξ : ℝ, T < |ξ| →
      ‖gmFourier (fun u => (f u : ℂ)) ξ‖ ≤
        K 3 1 * T ^ 6 * (∫ u, f u) * |ξ| ^ (-(3 : ℤ)) := by
    intro ξ hξ
    have hne : ξ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hξ; linarith
    have habs : 0 < |ξ| := abs_pos.mpr hne
    have hbd := hf.2.2.2 3 1 zero_lt_one ξ hne
    rw [Real.rpow_one, div_pow] at hbd
    refine hbd.trans_eq ?_
    rw [zpow_neg]
    norm_cast
    field_simp [habs.ne']
  have hS2 : MeasurableSet {ξ : ℝ | T < |ξ|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hunion : Set.Icc (-T) T ∪ {ξ : ℝ | T < |ξ|} = Set.univ := by
    ext ξ; simp only [Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases le_or_gt |ξ| T with h | h
    · left; exact abs_le.mp h
    · right; exact h
  have htail2 : IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(2 : ℤ))) {ξ : ℝ | T < |ξ|} volume := by
    rw [aff_set_abs_gt_eq T]
    exact IntegrableOn.union (aff_integrable_inv_pow_Ioi hTpos le_rfl)
      (aff_integrable_inv_pow_Iio hTpos le_rfl)
  have htail3 : IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(3 : ℤ))) {ξ : ℝ | T < |ξ|} volume := by
    rw [aff_set_abs_gt_eq T]
    exact IntegrableOn.union (aff_integrable_inv_pow_Ioi hTpos (by norm_num))
      (aff_integrable_inv_pow_Iio hTpos (by norm_num))
  constructor
  · rw [← integrableOn_univ, ← hunion]
    refine IntegrableOn.union hcont.continuousOn.integrableOn_Icc ?_
    refine (htail3.const_mul (K 3 1 * T ^ 6 * ∫ u, f u)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS2] with ξ hξ
    exact hdom ξ hξ
  · rw [← integrableOn_univ, ← hunion]
    have hcont2 : Continuous (fun ξ : ℝ => |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖) :=
      continuous_abs.mul hcont.norm
    refine IntegrableOn.union hcont2.continuousOn.integrableOn_Icc ?_
    refine (htail2.const_mul (K 3 1 * T ^ 6 * ∫ u, f u)).mono' hcont2.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS2] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    have hpos : 0 < |ξ| := by
      have : T < |ξ| := hξ
      linarith
    calc |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖
        ≤ |ξ| * (K 3 1 * T ^ 6 * (∫ u, f u) * |ξ| ^ (-(3 : ℤ))) :=
          mul_le_mul_of_nonneg_left (hdom ξ hξ) (abs_nonneg _)
      _ = K 3 1 * T ^ 6 * (∫ u, f u) * |ξ| ^ (-(2 : ℤ)) := by
          rw [zpow_neg, zpow_neg]
          norm_cast
          field_simp [hpos.ne']

lemma aff_fourierInv_real_eq (g : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ g x = ∫ ξ : ℝ, (𝐞 (ξ * x) : ℂ) * g ξ := by
  rw [Real.fourierInv_eq]
  congr 1 with ξ
  rw [Circle.smul_def, smul_eq_mul, RCLike.inner_apply', conj_trivial, mul_comm]

lemma aff_Good_lipschitz {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hT : 2 ≤ T) (hK : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε)
    (hf : aff_Good T R K f) (x y : ℝ) :
    |f x - f y| ≤ 4 * Real.pi * (1 + K 3 1) * T ^ 5 * (∫ u : ℝ, f u) * |x - y| := by
  have hTpos : 0 < T := by linarith
  have hI0 := aff_Good_integral_nonneg hf
  have hFint := aff_Good_fourier_integrable hT hK hf
  have hinv := (Complex.continuous_ofReal.comp hf.1).fourierInv_fourier_eq
    (aff_Good_integrable_complex hf) hFint.1
  have hfx : (f x : ℂ) = ∫ ξ : ℝ, (𝐞 (ξ * x) : ℂ) * gmFourier (fun u => (f u : ℂ)) ξ := by
    have h1 : 𝓕⁻ (𝓕 (fun u : ℝ => (f u : ℂ))) x = (f x : ℂ) := congrFun hinv x
    rw [← h1, aff_fourierInv_real_eq]
    rfl
  have hfy : (f y : ℂ) = ∫ ξ : ℝ, (𝐞 (ξ * y) : ℂ) * gmFourier (fun u => (f u : ℂ)) ξ := by
    have h1 : 𝓕⁻ (𝓕 (fun u : ℝ => (f u : ℂ))) y = (f y : ℂ) := congrFun hinv y
    rw [← h1, aff_fourierInv_real_eq]
    rfl
  have hint_char : ∀ z : ℝ,
      Integrable (fun ξ : ℝ => (𝐞 (ξ * z) : ℂ) * gmFourier (fun u => (f u : ℂ)) ξ) volume := by
    intro z
    refine hFint.1.norm.mono' ?_ ?_
    · exact ((continuous_subtype_val.comp Real.continuous_fourierChar).comp
        (continuous_id.mul continuous_const)).aestronglyMeasurable.mul hFint.1.1
    · filter_upwards with ξ
      rw [norm_mul, Circle.norm_coe, one_mul]
  have hint_x := hint_char x
  have hint_y := hint_char y
  have hdiff : ((f x - f y : ℝ) : ℂ) =
      ∫ ξ : ℝ, ((𝐞 (ξ * x) : ℂ) - (𝐞 (ξ * y) : ℂ)) * gmFourier (fun u => (f u : ℂ)) ξ := by
    rw [Complex.ofReal_sub, hfx, hfy, ← integral_sub hint_x hint_y]
    congr 1 with ξ
    ring
  have hpt : ∀ ξ : ℝ,
      ‖((𝐞 (ξ * x) : ℂ) - (𝐞 (ξ * y) : ℂ)) * gmFourier (fun u => (f u : ℂ)) ξ‖ ≤
        (2 * Real.pi * |x - y|) * (|ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖) := by
    intro ξ
    rw [norm_mul]
    have hchar : ‖(𝐞 (ξ * x) : ℂ) - (𝐞 (ξ * y) : ℂ)‖ ≤ 2 * Real.pi * |ξ| * |x - y| := by
      simp only [Real.fourierChar_apply]
      have hfac : Complex.exp ((2 * Real.pi * (ξ * x) : ℝ) * Complex.I) -
          Complex.exp ((2 * Real.pi * (ξ * y) : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * (ξ * y) : ℝ) * Complex.I) *
            (Complex.exp (((2 * Real.pi * ξ * (x - y) : ℝ) : ℂ) * Complex.I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (aff_norm_exp_I_sub_one_le _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    calc ‖(𝐞 (ξ * x) : ℂ) - (𝐞 (ξ * y) : ℂ)‖ * ‖gmFourier (fun u => (f u : ℂ)) ξ‖
        ≤ (2 * Real.pi * |ξ| * |x - y|) * ‖gmFourier (fun u => (f u : ℂ)) ξ‖ :=
          mul_le_mul_of_nonneg_right hchar (norm_nonneg _)
      _ = (2 * Real.pi * |x - y|) * (|ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖) := by ring
  have hnorm_le : |f x - f y| ≤
      (2 * Real.pi * |x - y|) * ∫ ξ : ℝ, |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖ := by
    have h1 : |f x - f y| = ‖((f x - f y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hdiff]
    have hint_sub : Integrable
        (fun ξ : ℝ => ((𝐞 (ξ * x) : ℂ) - (𝐞 (ξ * y) : ℂ)) * gmFourier (fun u => (f u : ℂ)) ξ)
        volume := by
      refine (hint_x.sub hint_y).congr (ae_of_all _ fun ξ => ?_)
      simp [sub_mul]
    calc ‖∫ ξ : ℝ, ((𝐞 (ξ * x) : ℂ) - (𝐞 (ξ * y) : ℂ)) * gmFourier (fun u => (f u : ℂ)) ξ‖
        ≤ ∫ ξ : ℝ, ‖((𝐞 (ξ * x) : ℂ) - (𝐞 (ξ * y) : ℂ)) * gmFourier (fun u => (f u : ℂ)) ξ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, (2 * Real.pi * |x - y|) * (|ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖) :=
          integral_mono hint_sub.norm (hFint.2.const_mul _) hpt
      _ = (2 * Real.pi * |x - y|) * ∫ ξ : ℝ, |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖ :=
          integral_const_mul _ _
  have hS1 : MeasurableSet (Set.Icc (-T) T) := measurableSet_Icc
  have hS2 : MeasurableSet {ξ : ℝ | T < |ξ|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hdisj : Disjoint (Set.Icc (-T) T) {ξ : ℝ | T < |ξ|} := by
    rw [Set.disjoint_left]
    intro ξ h1 h2
    have habs := abs_le.mpr h1
    have hgt : T < |ξ| := h2
    linarith
  have hunion : Set.Icc (-T) T ∪ {ξ : ℝ | T < |ξ|} = Set.univ := by
    ext ξ; simp only [Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases le_or_gt |ξ| T with h | h
    · left; exact abs_le.mp h
    · right; exact h
  have hsplit : ∫ ξ : ℝ, |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖ =
      (∫ ξ in Set.Icc (-T) T, |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖) +
      (∫ ξ in {ξ : ℝ | T < |ξ|}, |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hS2 hFint.2.integrableOn hFint.2.integrableOn]
  have hpart1 : ∫ ξ in Set.Icc (-T) T, |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖ ≤
      2 * T ^ 2 * ∫ u, f u := by
    have hconst : IntegrableOn (fun _ : ℝ => T * ∫ u, f u) (Set.Icc (-T) T) volume :=
      integrableOn_const (by simp)
    calc ∫ ξ in Set.Icc (-T) T, |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖
        ≤ ∫ _ξ in Set.Icc (-T) T, T * ∫ u, f u := by
          refine setIntegral_mono_on hFint.2.integrableOn hconst hS1 fun ξ hξ => ?_
          have h1 : |ξ| ≤ T := abs_le.mpr hξ
          have h2 : ‖gmFourier (fun u => (f u : ℂ)) ξ‖ ≤ ∫ u, f u :=
            aff_Good_norm_fourier_le hf ξ
          exact mul_le_mul h1 h2 (norm_nonneg _) hTpos.le
      _ = 2 * T ^ 2 * ∫ u, f u := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
  have hpart2 : ∫ ξ in {ξ : ℝ | T < |ξ|}, |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖ ≤
      2 * K 3 1 * T ^ 5 * ∫ u, f u := by
    have htail2 : IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(2 : ℤ))) {ξ : ℝ | T < |ξ|} volume := by
      rw [aff_set_abs_gt_eq T]
      exact IntegrableOn.union (aff_integrable_inv_pow_Ioi hTpos le_rfl)
        (aff_integrable_inv_pow_Iio hTpos le_rfl)
    calc ∫ ξ in {ξ : ℝ | T < |ξ|}, |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖
        ≤ ∫ ξ in {ξ : ℝ | T < |ξ|}, (K 3 1 * T ^ 6 * ∫ u, f u) * |ξ| ^ (-(2 : ℤ)) := by
          refine setIntegral_mono_on hFint.2.integrableOn (htail2.const_mul _) hS2 fun ξ hξ => ?_
          have hgt : T < |ξ| := hξ
          have hpos : 0 < |ξ| := by linarith
          have hne : ξ ≠ 0 := abs_pos.mp hpos
          have hbd := hf.2.2.2 3 1 zero_lt_one ξ hne
          rw [Real.rpow_one, div_pow] at hbd
          calc |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖
              ≤ |ξ| * (K 3 1 * T * (T ^ 3 / |ξ| ^ 3) * (T ^ 2 * ∫ u, f u)) :=
                mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
            _ = (K 3 1 * T ^ 6 * ∫ u, f u) * |ξ| ^ (-(2 : ℤ)) := by
                rw [zpow_neg]
                norm_cast
                field_simp [hpos.ne']
      _ = (K 3 1 * T ^ 6 * ∫ u, f u) * ∫ ξ in {ξ : ℝ | T < |ξ|}, |ξ| ^ (-(2 : ℤ)) :=
          integral_const_mul _ _
      _ = (K 3 1 * T ^ 6 * ∫ u, f u) * (2 * T ^ (1 - (2 : ℝ)) / ((2 : ℝ) - 1)) := by
          have h2 := aff_integral_inv_pow_abs_gt (k := 2) hTpos le_rfl
          rw [show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) by rfl, h2]
          norm_num
      _ = 2 * K 3 1 * T ^ 5 * ∫ u, f u := by
          have hrp : T ^ (1 - (2 : ℝ)) = T⁻¹ := by
            rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
          rw [hrp]
          field_simp [hTpos.ne']
          ring
  have hT25 : T ^ 2 ≤ T ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hsum_bd : ∫ ξ : ℝ, |ξ| * ‖gmFourier (fun u => (f u : ℂ)) ξ‖ ≤
      2 * (1 + K 3 1) * T ^ 5 * ∫ u, f u := by
    rw [hsplit]
    have hKpos := hK 3 1 zero_lt_one
    nlinarith
  calc |f x - f y|
      ≤ (2 * Real.pi * |x - y|) * (2 * (1 + K 3 1) * T ^ 5 * ∫ u, f u) :=
        hnorm_le.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
    _ = 4 * Real.pi * (1 + K 3 1) * T ^ 5 * (∫ u, f u) * |x - y| := by ring

lemma aff_energy_large_M_bound {K : ℕ → ℝ → ℝ}
    (hK : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε) :
    ∃ C_big : ℝ, 0 < C_big ∧
      ∀ (T R : ℝ) (M M₁ M₂ M₃ : ℕ) (f : ℝ → ℝ),
        2 ≤ T → 0 ≤ R → R ≤ 21 → 1 ≤ M → T ^ 5 ≤ (M : ℝ) →
        1 ≤ M₁ → M₁ ≤ M → 1 ≤ M₂ → M₂ ≤ M → 1 ≤ M₃ → M₃ ≤ M →
        aff_Good T R K f →
        aff_energy M₁ M₂ M₃ f ≤ C_big * (M : ℝ) ^ 6 * (∫ u : ℝ, f u) ^ 2 := by
  let L0 : ℝ := 4 * Real.pi * (1 + K 3 1)
  have hL0_pos : 0 < L0 := by
    have := hK 3 1 zero_lt_one
    positivity
  let C_big : ℝ := 284 * 128 * (4 + 43 ^ 2 * L0 ^ 2)
  refine ⟨C_big, by positivity, ?_⟩
  intro T R M M₁ M₂ M₃ f hT hR0 hR21 hM hMT5 hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf
  let Lf : ℝ := L0 * T ^ 5 * ∫ u : ℝ, f u
  have hI0 := aff_Good_integral_nonneg hf
  have hLf0 : 0 ≤ Lf := by positivity
  have hlip : ∀ x y : ℝ, |f x - f y| ≤ Lf * |x - y| := fun x y =>
    aff_Good_lipschitz hT hK hf x y
  have hinner : ∀ (m₁ : ℤ) (m₂ : ℕ) (v : ℝ), 1 ≤ m₂ →
      Finset.sum (Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ))
        (fun m₃ => f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ))) ≤
        (m₂ : ℝ) * (∫ u : ℝ, f u) + 43 * Lf := by
    intro m₁ m₂ v hm₂
    have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
    let A : Finset ℤ := (Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ)).filter
      (fun m₃ : ℤ => ((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ) ∈ Set.Icc (-R) R)
    have hfilt : Finset.sum (Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ))
        (fun m₃ => f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ))) =
        Finset.sum A (fun m₃ => f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ))) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro m₃ hm₃ hnot
      rw [Finset.mem_filter, not_and] at hnot
      exact hf.2.2.1 _ (hnot hm₃)
    rw [hfilt]
    have hpt : ∀ m₃ ∈ A, f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ)) ≤
        (∫ x in Set.Ioc (m₃ : ℝ) ((m₃ : ℝ) + 1), f (((m₁ : ℝ) * v + x) / (m₂ : ℝ))) +
          Lf / (m₂ : ℝ) := by
      intro m₃ _
      have hint_x : IntegrableOn (fun x : ℝ => f (((m₁ : ℝ) * v + x) / (m₂ : ℝ)))
          (Set.Ioc (m₃ : ℝ) ((m₃ : ℝ) + 1)) volume :=
        (hf.1.comp (by fun_prop)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hint_c : IntegrableOn (fun _ : ℝ => f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ)))
          (Set.Ioc (m₃ : ℝ) ((m₃ : ℝ) + 1)) volume := integrableOn_const (by simp)
      have hvol_one : volume.real (Set.Ioc (m₃ : ℝ) ((m₃ : ℝ) + 1)) = 1 := by
        rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
        ring
      have hvol : ∫ _x in Set.Ioc (m₃ : ℝ) ((m₃ : ℝ) + 1),
          f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ)) =
          f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ)) := by
        rw [setIntegral_const, smul_eq_mul, hvol_one, one_mul]
      have hbound : ∫ x in Set.Ioc (m₃ : ℝ) ((m₃ : ℝ) + 1),
          f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ)) ≤
          ∫ x in Set.Ioc (m₃ : ℝ) ((m₃ : ℝ) + 1),
            (f (((m₁ : ℝ) * v + x) / (m₂ : ℝ)) + Lf / (m₂ : ℝ)) := by
        refine setIntegral_mono_on hint_c (hint_x.add (integrableOn_const (by simp)))
          measurableSet_Ioc fun x hx => ?_
        have hdiff := hlip (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ)) (((m₁ : ℝ) * v + x) / (m₂ : ℝ))
        have hsub : |((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ) - ((m₁ : ℝ) * v + x) / (m₂ : ℝ)| ≤
            1 / (m₂ : ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hm2_pos]
          refine div_le_div_of_nonneg_right ?_ hm2_pos.le
          have : ((m₁ : ℝ) * v + (m₃ : ℝ)) - ((m₁ : ℝ) * v + x) = (m₃ : ℝ) - x := by ring
          rw [this, abs_le]
          exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have h1 : f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ)) -
            f (((m₁ : ℝ) * v + x) / (m₂ : ℝ)) ≤ Lf / (m₂ : ℝ) := by
          calc f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ)) - f (((m₁ : ℝ) * v + x) / (m₂ : ℝ))
              ≤ |f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ)) - f (((m₁ : ℝ) * v + x) / (m₂ : ℝ))| :=
                le_abs_self _
            _ ≤ Lf * (1 / (m₂ : ℝ)) := hdiff.trans (mul_le_mul_of_nonneg_left hsub hLf0)
            _ = Lf / (m₂ : ℝ) := by ring
        linarith
      rw [hvol] at hbound
      rw [integral_add hint_x (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
        hvol_one, one_mul] at hbound
      linarith
    have hsum_le := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hint_all : Integrable (fun x : ℝ => f (((m₁ : ℝ) * v + x) / (m₂ : ℝ))) volume := by
      have heq : (fun x : ℝ => f (((m₁ : ℝ) * v + x) / (m₂ : ℝ))) =
          (fun x : ℝ => f ((1 / (m₂ : ℝ)) * x + ((m₁ : ℝ) * v) / (m₂ : ℝ))) := by
        ext x; ring_nf
      rw [heq]
      exact ((aff_Good_integrable hf).comp_add_right _).comp_mul_left' (by positivity)
    have hdisj : Set.PairwiseDisjoint (A : Set ℤ) (fun m₃ : ℤ => Set.Ioc (m₃ : ℝ) ((m₃ : ℝ) + 1)) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro x hxa hxb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith [hxa.2, hxb.1]
      · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        linarith [hxb.2, hxa.1]
    have hsum_int : Finset.sum A (fun m₃ : ℤ =>
        ∫ x in Set.Ioc (m₃ : ℝ) ((m₃ : ℝ) + 1), f (((m₁ : ℝ) * v + x) / (m₂ : ℝ))) ≤
        (m₂ : ℝ) * ∫ u : ℝ, f u := by
      rw [← integral_biUnion_finset A (fun m₃ _ => measurableSet_Ioc) hdisj
        (fun m₃ _ => hint_all.integrableOn)]
      calc ∫ x in (⋃ m₃ ∈ A, Set.Ioc (m₃ : ℝ) ((m₃ : ℝ) + 1)), f (((m₁ : ℝ) * v + x) / (m₂ : ℝ))
          ≤ ∫ x : ℝ, f (((m₁ : ℝ) * v + x) / (m₂ : ℝ)) :=
            setIntegral_le_integral hint_all (ae_of_all _ fun _ => hf.2.1 _)
        _ = (m₂ : ℝ) * ∫ u : ℝ, f u := by
            have := aff_integral_comp_affine (f := f) (a := (1 : ℝ)) (b := (m₁ : ℝ) * v)
              (c := (m₂ : ℝ)) one_ne_zero hm2_pos
            simpa [add_comm] using this
    have hcard : (A.card : ℝ) ≤ 43 * (m₂ : ℝ) := by
      let lo : ℤ := Int.ceil (-R * (m₂ : ℝ) - (m₁ : ℝ) * v)
      let hi : ℤ := Int.floor (R * (m₂ : ℝ) - (m₁ : ℝ) * v)
      have hsub : A ⊆ Finset.Icc lo hi := by
        intro m₃ hm₃
        rw [Finset.mem_filter] at hm₃
        rw [Finset.mem_Icc]
        have h1 := hm₃.2.1
        have h2 := hm₃.2.2
        rw [le_div_iff₀ hm2_pos] at h1
        rw [div_le_iff₀ hm2_pos] at h2
        constructor
        · exact Int.ceil_le.mpr (by linarith)
        · exact Int.le_floor.mpr (by linarith)
      have hc1 : (A.card : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hlo : -R * (m₂ : ℝ) - (m₁ : ℝ) * v ≤ (lo : ℝ) := Int.le_ceil _
      have hhi : (hi : ℝ) ≤ R * (m₂ : ℝ) - (m₁ : ℝ) * v := Int.floor_le _
      have hm2_ge1 : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
      rcases le_or_gt lo hi with h | h
      · have hc2 : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
          rw [Int.card_Icc]
          have : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg (by omega)
          have hreal : (((hi + 1 - lo).toNat : ℤ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by rw [this]
          simp only [Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_one] at hreal
          linarith
        nlinarith
      · have hempty : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (not_le.mpr h)
        rw [hempty, Finset.card_empty, Nat.cast_zero] at hc1
        linarith
    have hcard_mul : (A.card : ℝ) * (Lf / (m₂ : ℝ)) ≤ 43 * Lf := by
      calc (A.card : ℝ) * (Lf / (m₂ : ℝ))
          ≤ (43 * (m₂ : ℝ)) * (Lf / (m₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (div_nonneg hLf0 hm2_pos.le)
        _ = 43 * Lf := by field_simp [hm2_pos.ne']
    linarith
  have hsum_pt : ∀ v : ℝ,
      aff_sum M₁ M₂ M₃ f v ≤ 8 * (M₁ : ℝ) * (M₂ : ℝ) * (2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf) := by
    intro v
    unfold aff_sum
    have h1 : ∀ m₁ ∈ aff_m1Set M₁,
        Finset.sum (Finset.Icc M₂ (2 * M₂)) (fun m₂ =>
          Finset.sum (Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ))
            (fun m₃ => f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ)))) ≤
        2 * (M₂ : ℝ) * (2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf) := by
      intro m₁ _
      have h2 : ∀ m₂ ∈ Finset.Icc M₂ (2 * M₂),
          Finset.sum (Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ))
            (fun m₃ => f (((m₁ : ℝ) * v + (m₃ : ℝ)) / (m₂ : ℝ))) ≤
          2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf := by
        intro m₂ hm₂
        rw [Finset.mem_Icc] at hm₂
        have hm2_ge1 : 1 ≤ m₂ := by omega
        have hm2_le : (m₂ : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hm₂.2
        exact (hinner m₁ m₂ v hm2_ge1).trans (by nlinarith)
      calc Finset.sum (Finset.Icc M₂ (2 * M₂)) _
          ≤ Finset.sum (Finset.Icc M₂ (2 * M₂)) (fun _ => 2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf) :=
            Finset.sum_le_sum h2
        _ = ((Finset.Icc M₂ (2 * M₂)).card : ℝ) * (2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (M₂ : ℝ) * (2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf) := by
            refine mul_le_mul_of_nonneg_right (aff_Icc_M2_card_le M₂ hM₂) (by positivity)
    calc Finset.sum (aff_m1Set M₁) _
        ≤ Finset.sum (aff_m1Set M₁) (fun _ => 2 * (M₂ : ℝ) * (2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf)) :=
          Finset.sum_le_sum h1
      _ = ((aff_m1Set M₁).card : ℝ) * (2 * (M₂ : ℝ) * (2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (M₁ : ℝ)) * (2 * (M₂ : ℝ) * (2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf)) := by
          refine mul_le_mul_of_nonneg_right (aff_m1Set_card_le M₁ hM₁) (by positivity)
      _ = 8 * (M₁ : ℝ) * (M₂ : ℝ) * (2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf) := by ring
  let B : ℝ := 142 * (M : ℝ) / (M₁ : ℝ)
  have hB_nonneg : 0 ≤ B := by positivity
  have hsupp : ∀ v : ℝ, v ∉ Set.Icc (-B) B → (aff_sum M₁ M₂ M₃ f v) ^ 2 = 0 := by
    intro v hv
    have hlt : (2 * R + 100) * (M : ℝ) / (M₁ : ℝ) < |v| := by
      have hB_lt : B < |v| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
        rcases hv with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h2
      have hle : (2 * R + 100) * (M : ℝ) / (M₁ : ℝ) ≤ B := by
        dsimp only [B]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        nlinarith
      linarith
    rw [aff_sum_support hR0 hM₁ hM₂ hM₂M hM₃M hf hlt, zero_pow two_ne_zero]
  let P : ℝ := 8 * (M₁ : ℝ) * (M₂ : ℝ) * (2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf)
  have hE_le : aff_energy M₁ M₂ M₃ f ≤ (2 * B) * P ^ 2 := by
    unfold aff_energy
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    calc ∫ v in Set.Icc (-B) B, (aff_sum M₁ M₂ M₃ f v) ^ 2
        ≤ ∫ _v in Set.Icc (-B) B, P ^ 2 := by
          refine setIntegral_mono_on (aff_sum_integrable_sq hR0 hM₁ hM₂ hM₂M hM₃M hf).integrableOn
            (integrableOn_const (by simp)) measurableSet_Icc fun v _ => ?_
          have h0 := aff_sum_nonneg M₁ M₂ M₃ hf v
          have h1 := hsum_pt v
          nlinarith
      _ = (2 * B) * P ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
  have hP2 : P ^ 2 ≤ 128 * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) ^ 2 *
      (4 * (M₂ : ℝ) ^ 2 * (∫ u, f u) ^ 2 + 43 ^ 2 * Lf ^ 2) := by
    dsimp only [P]
    have hsq2 : (2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf) ^ 2 ≤
        2 * ((2 * (M₂ : ℝ) * (∫ u, f u)) ^ 2 + (43 * Lf) ^ 2) := by
      nlinarith [sq_nonneg (2 * (M₂ : ℝ) * (∫ u, f u) - 43 * Lf)]
    have hfac : (8 * (M₁ : ℝ) * (M₂ : ℝ)) ^ 2 = 64 * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) ^ 2 := by ring
    calc (8 * (M₁ : ℝ) * (M₂ : ℝ) * (2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf)) ^ 2
        = 64 * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) ^ 2 * (2 * (M₂ : ℝ) * (∫ u, f u) + 43 * Lf) ^ 2 := by ring
      _ ≤ 64 * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) ^ 2 *
            (2 * ((2 * (M₂ : ℝ) * (∫ u, f u)) ^ 2 + (43 * Lf) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq2 (by positivity)
      _ = 128 * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) ^ 2 *
            (4 * (M₂ : ℝ) ^ 2 * (∫ u, f u) ^ 2 + 43 ^ 2 * Lf ^ 2) := by ring
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hM1_le : (M₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₁M
  have hM2_le : (M₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₂M
  have hT10_le : T ^ 10 ≤ (M : ℝ) ^ 2 := by
    have hT5_nonneg : 0 ≤ T ^ 5 := by positivity
    have : (T ^ 5) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ hT5_nonneg hMT5 2
    linarith
  have hLf2 : Lf ^ 2 ≤ L0 ^ 2 * (M : ℝ) ^ 2 * (∫ u, f u) ^ 2 := by
    dsimp only [Lf]
    calc (L0 * T ^ 5 * ∫ u, f u) ^ 2
        = L0 ^ 2 * T ^ 10 * (∫ u, f u) ^ 2 := by ring
      _ ≤ L0 ^ 2 * (M : ℝ) ^ 2 * (∫ u, f u) ^ 2 := by
          gcongr
  have hinner_sq : 4 * (M₂ : ℝ) ^ 2 * (∫ u, f u) ^ 2 + 43 ^ 2 * Lf ^ 2 ≤
      (4 + 43 ^ 2 * L0 ^ 2) * (M : ℝ) ^ 2 * (∫ u, f u) ^ 2 := by
    have hM2_sq : (M₂ : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (∫ u, f u)]
  calc aff_energy M₁ M₂ M₃ f
      ≤ (2 * B) * (128 * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) ^ 2 *
          ((4 + 43 ^ 2 * L0 ^ 2) * (M : ℝ) ^ 2 * (∫ u, f u) ^ 2)) := by
        refine hE_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact hP2.trans (mul_le_mul_of_nonneg_left hinner_sq (by positivity))
    _ = 284 * 128 * (4 + 43 ^ 2 * L0 ^ 2) * ((M : ℝ) ^ 3 * (M₁ : ℝ) * (M₂ : ℝ) ^ 2) *
          (∫ u, f u) ^ 2 := by
        dsimp only [B]
        field_simp [hM1_pos.ne']
        ring
    _ ≤ C_big * (M : ℝ) ^ 6 * (∫ u, f u) ^ 2 := by
        dsimp only [C_big]
        have hm : (M : ℝ) ^ 3 * (M₁ : ℝ) * (M₂ : ℝ) ^ 2 ≤ (M : ℝ) ^ 6 := by
          have : (M : ℝ) ^ 3 * (M₁ : ℝ) * (M₂ : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 * (M : ℝ) * (M : ℝ) ^ 2 := by
            gcongr
          linarith
        have hpos : 0 ≤ 284 * 128 * (4 + 43 ^ 2 * L0 ^ 2) * (∫ u, f u) ^ 2 := by positivity
        nlinarith

-- Layer 2: Bump Fourier decay, Plancherel, affine Fourier, Poisson, tail sum, divisor bound

lemma aff_bump_fourier_decay (ψ : ℝ → ℝ) (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_supp : HasCompactSupport ψ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, (1 + |ξ| ^ n) * ‖gmFourier (fun y => (ψ y : ℂ)) ξ‖ ≤ C := by
  let ψC : ℝ → ℂ := fun y => (ψ y : ℂ)
  have hsmoothC : ContDiff ℝ (n : ℕ∞) ψC :=
    (Complex.ofRealCLM.contDiff.comp hψ_smooth).of_le (by simp)
  have hsuppC : HasCompactSupport ψC := hψ_supp.comp_left Complex.ofReal_zero
  have hsupp_iter : ∀ k : ℕ, HasCompactSupport (iteratedDeriv k ψC) := by
    intro k
    refine HasCompactSupport.of_support_subset_isCompact hsuppC.isCompact ?_
    intro x hx
    by_contra hnot
    have hev : ψC =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen (tsupport ψC)ᶜ := (isClosed_tsupport ψC).isOpen_compl
      refine Filter.eventually_of_mem (hopen.mem_nhds hnot) fun y hy => ?_
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : iteratedDeriv k ψC x = 0 := by
      have h1 := Filter.EventuallyEq.iteratedDeriv_eq (n := k) hev
      simpa using h1
    exact hx h0
  have hint : ∀ k ≤ n, Integrable (iteratedDeriv k ψC) volume := by
    intro k hk
    have hcont : Continuous (iteratedDeriv k ψC) :=
      (hsmoothC.of_le (by exact_mod_cast hk)).continuous_iteratedDeriv k le_rfl
    exact hcont.integrable_of_hasCompactSupport (hsupp_iter k)
  let B : ℝ := (∫ v, ‖ψC v‖) + ((2 * Real.pi) ^ n)⁻¹ * ∫ v, ‖iteratedDeriv n ψC v‖
  refine ⟨B + 1, by
    have h1 : 0 ≤ ∫ v, ‖ψC v‖ := integral_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ ((2 * Real.pi) ^ n)⁻¹ * ∫ v, ‖iteratedDeriv n ψC v‖ :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    linarith, ?_⟩
  intro ξ
  unfold gmFourier
  exact (Real.one_add_pow_mul_norm_fourier_le hsmoothC hint ξ).trans (by linarith)

lemma aff_plancherel {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_int : Integrable g volume) (hFg_int : Integrable (gmFourier g) volume) :
    ∫ u : ℝ, ‖g u‖ ^ 2 = ∫ ξ : ℝ, ‖gmFourier g ξ‖ ^ 2 := by
  have hinv : 𝓕⁻ (𝓕 g) = g := hg_cont.fourierInv_fourier_eq hg_int hFg_int
  have hconj : ∀ u : ℝ, starRingEnd ℂ (g u) =
      ∫ ξ : ℝ, (𝐞 (-(u * ξ)) : ℂ) * starRingEnd ℂ (𝓕 g ξ) := by
    intro u
    have hu : g u = ∫ ξ : ℝ, (𝐞 (ξ * u) : ℂ) * 𝓕 g ξ := by
      have h1 : 𝓕⁻ (𝓕 g) u = g u := congrFun hinv u
      rw [← h1, aff_fourierInv_real_eq]
    rw [hu, ← integral_conj]
    congr 1 with ξ
    rw [map_mul, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, mul_comm ξ u]
  have hint_prod : Integrable
      (fun p : ℝ × ℝ => g p.1 * ((𝐞 (-(p.1 * p.2)) : ℂ) * starRingEnd ℂ (𝓕 g p.2)))
      (volume.prod volume) := by
    have hbound : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ * ‖𝓕 g p.2‖) (volume.prod volume) :=
      hg_int.norm.mul_prod hFg_int.norm
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ => g p.1 * ((𝐞 (-(p.1 * p.2)) : ℂ) * starRingEnd ℂ (𝓕 g p.2)))
        (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1) (volume.prod volume) :=
        hg_int.1.comp_fst
      have h2 : Continuous (fun p : ℝ × ℝ => (𝐞 (-(p.1 * p.2)) : ℂ)) :=
        (continuous_subtype_val.comp Real.continuous_fourierChar).comp
          ((continuous_fst.mul continuous_snd).neg)
      have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => starRingEnd ℂ (𝓕 g p.2))
          (volume.prod volume) :=
        (Complex.continuous_conj.comp_aestronglyMeasurable hFg_int.1).comp_snd
      exact h1.mul (h2.aestronglyMeasurable.mul h3)
    refine hbound.mono' hmeas ?_
    filter_upwards with p
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj]
  have hint_g2 : Integrable (fun u : ℝ => ‖g u‖ ^ 2) volume := by
    have h1 : Integrable (fun u : ℝ => g u * starRingEnd ℂ (g u)) volume := by
      have h2 := hint_prod.integral_prod_left
      refine h2.congr (ae_of_all _ fun u => ?_)
      dsimp only
      rw [integral_const_mul, ← hconj u]
    refine h1.norm.congr (ae_of_all _ fun u => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_conj, sq]
  have hFu : ∀ ξ : ℝ, (∫ u : ℝ, (𝐞 (-(u * ξ)) : ℂ) * g u) = 𝓕 g ξ := fun ξ => by
    rw [Real.fourier_real_eq]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul]
  have hint_Fg2 : Integrable (fun ξ : ℝ => ‖gmFourier g ξ‖ ^ 2) volume := by
    have h1 : Integrable (fun ξ : ℝ => 𝓕 g ξ * starRingEnd ℂ (𝓕 g ξ)) volume := by
      have h2 := hint_prod.integral_prod_right
      refine h2.congr (ae_of_all _ fun ξ => ?_)
      dsimp only
      have heq : (fun u : ℝ => g u * ((𝐞 (-(u * ξ)) : ℂ) * starRingEnd ℂ (𝓕 g ξ))) =
          (fun u : ℝ => ((𝐞 (-(u * ξ)) : ℂ) * g u) * starRingEnd ℂ (𝓕 g ξ)) := by
        ext u; ring
      rw [heq, integral_mul_const, hFu ξ]
    refine h1.norm.congr (ae_of_all _ fun ξ => ?_)
    dsimp only [gmFourier]
    rw [norm_mul, Complex.norm_conj, sq]
  have hC : ((∫ u : ℝ, ‖g u‖ ^ 2 : ℝ) : ℂ) = ((∫ ξ : ℝ, ‖gmFourier g ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hof1 : ((∫ u : ℝ, ‖g u‖ ^ 2 : ℝ) : ℂ) = ∫ u : ℝ, ((‖g u‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hint_g2).symm
    have hof2 : ((∫ ξ : ℝ, ‖gmFourier g ξ‖ ^ 2 : ℝ) : ℂ) =
        ∫ ξ : ℝ, ((‖gmFourier g ξ‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hint_Fg2).symm
    rw [hof1, hof2]
    have hlhs : (∫ u : ℝ, ((‖g u‖ ^ 2 : ℝ) : ℂ)) = ∫ u : ℝ, g u * starRingEnd ℂ (g u) := by
      congr 1 with u
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hrhs : (∫ ξ : ℝ, ((‖gmFourier g ξ‖ ^ 2 : ℝ) : ℂ)) =
        ∫ ξ : ℝ, 𝓕 g ξ * starRingEnd ℂ (𝓕 g ξ) := by
      congr 1 with ξ
      rw [gmFourier, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hlhs, hrhs]
    calc ∫ u : ℝ, g u * starRingEnd ℂ (g u)
        = ∫ u : ℝ, ∫ ξ : ℝ, g u * ((𝐞 (-(u * ξ)) : ℂ) * starRingEnd ℂ (𝓕 g ξ)) := by
          congr 1 with u
          rw [hconj u, ← integral_const_mul]
      _ = ∫ ξ : ℝ, ∫ u : ℝ, g u * ((𝐞 (-(u * ξ)) : ℂ) * starRingEnd ℂ (𝓕 g ξ)) :=
          integral_integral_swap hint_prod
      _ = ∫ ξ : ℝ, (∫ u : ℝ, (𝐞 (-(u * ξ)) : ℂ) * g u) * starRingEnd ℂ (𝓕 g ξ) := by
          congr 1 with ξ
          rw [← integral_mul_const]
          congr 1 with u
          ring
      _ = ∫ ξ : ℝ, 𝓕 g ξ * starRingEnd ℂ (𝓕 g ξ) := by
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
          dsimp only
          rw [hFu ξ]
  exact Complex.ofReal_injective hC

lemma aff_fourier_affine (f : ℝ → ℂ) {a c : ℝ} (b : ℝ) (ha : a ≠ 0) (hc : 0 < c) (ξ : ℝ) :
    gmFourier (fun u => f ((a * u + b) / c)) ξ =
      ((c / |a| : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (b / a) * ξ : ℝ) : ℂ) * Complex.I) *
        gmFourier f ((c / a) * ξ) := by
  unfold gmFourier
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h1 : (∫ u : ℝ, Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) •
      f ((a * u + b) / c)) =
      ∫ u : ℝ, Complex.exp (((-2 * Real.pi * (u - b / a) * ξ : ℝ) : ℂ) * Complex.I) •
        f ((a / c) * u) := by
    have hshift := integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) •
        f ((a * u + b) / c)) (b / a)
    rw [← hshift]
    congr 1 with u
    congr 2
    field_simp [ha, hc.ne']
    ring
  rw [h1]
  have hfac : ∀ u : ℝ,
      Complex.exp (((-2 * Real.pi * (u - b / a) * ξ : ℝ) : ℂ) * Complex.I) • f ((a / c) * u) =
      Complex.exp (((2 * Real.pi * (b / a) * ξ : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-2 * Real.pi * ((a / c) * u) * ((c / a) * ξ) : ℝ) : ℂ) * Complex.I) •
          f ((a / c) * u)) := by
    intro u
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    have hr : -2 * Real.pi * (u - b / a) * ξ =
        2 * Real.pi * (b / a) * ξ + (-2 * Real.pi * ((a / c) * u) * ((c / a) * ξ)) := by
      field_simp [ha, hc.ne']
      ring
    rw [← add_mul, ← Complex.ofReal_add, ← hr]
  simp_rw [hfac, integral_const_mul]
  rw [Measure.integral_comp_mul_left
    (g := fun w => Complex.exp (((-2 * Real.pi * w * ((c / a) * ξ) : ℝ) : ℂ) * Complex.I) • f w)
    (a / c)]
  rw [Complex.real_smul, abs_inv, abs_div, abs_of_pos hc, inv_div]
  ring

lemma aff_poisson_bump (ψ : ℝ → ℝ) (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_supp : HasCompactSupport ψ) {L : ℝ} (hL : 0 < L) (α : ℝ) :
    ∑' n : ℤ, ((ψ ((n : ℝ) / L) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      ∑' m : ℤ, (L : ℂ) * gmFourier (fun y => (ψ y : ℂ)) (L * ((m : ℝ) - α)) := by
  let h : ℝ → ℂ := fun x =>
    ((ψ (x / L) : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * α * x : ℝ) : ℂ) * Complex.I)
  have hcont : Continuous h :=
    (Complex.continuous_ofReal.comp (hψ_smooth.continuous.comp (continuous_id.div_const L))).mul
      (by fun_prop)
  have hsupp : HasCompactSupport h := by
    have h1 : HasCompactSupport (fun x : ℝ => ψ (x / L)) := by
      have heq : (fun x : ℝ => ψ (x / L)) = (fun x : ℝ => ψ (L⁻¹ * x)) := by
        ext x; rw [div_eq_inv_mul]
      rw [heq]
      exact hψ_supp.comp_homeomorph (Homeomorph.mulLeft₀ L⁻¹ (inv_ne_zero hL.ne'))
    exact (h1.comp_left Complex.ofReal_zero).mul_right
  have hF : ∀ ξ : ℝ, 𝓕 h ξ = (L : ℂ) * gmFourier (fun y => (ψ y : ℂ)) (L * (ξ - α)) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul, gmFourier, Real.fourier_real_eq_integral_exp_smul]
    have hrew : ∀ x : ℝ,
        Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • h x =
        Complex.exp (((-2 * Real.pi * (x / L) * (L * (ξ - α)) : ℝ) : ℂ) * Complex.I) •
          ((ψ (x / L) : ℝ) : ℂ) := by
      intro x
      dsimp only [h]
      rw [smul_eq_mul, smul_eq_mul, mul_comm ((ψ (x / L) : ℝ) : ℂ), ← mul_assoc, ← Complex.exp_add]
      congr 2
      have hr : -2 * Real.pi * x * ξ + 2 * Real.pi * α * x =
          -2 * Real.pi * (x / L) * (L * (ξ - α)) := by
        field_simp [hL.ne']
        ring
      rw [← add_mul, ← Complex.ofReal_add, hr]
    simp_rw [hrew]
    have hcomp := Measure.integral_comp_mul_left
      (g := fun y => Complex.exp (((-2 * Real.pi * y * (L * (ξ - α)) : ℝ) : ℂ) * Complex.I) •
        ((ψ y : ℝ) : ℂ)) L⁻¹
    simp only [inv_mul_eq_div] at hcomp
    rw [hcomp, Complex.real_smul]
    simp [abs_of_pos hL]
  have hO_h : h =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
    have hev : ∀ᶠ x : ℝ in cocompact ℝ, R₀ + 1 ≤ |x| := by
      rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot,
        Filter.eventually_atTop]
      refine ⟨⟨-(|R₀| + 1), fun x hx => ?_⟩, ⟨|R₀| + 1, fun x hx => ?_⟩⟩
      · rw [abs_of_nonpos (by linarith [abs_nonneg R₀])]; linarith [le_abs_self R₀]
      · rw [abs_of_nonneg (by linarith [abs_nonneg R₀])]; linarith [le_abs_self R₀]
    filter_upwards [hev] with x hx
    have hnot : x ∉ tsupport h := by
      intro hmem
      have hcb := hR₀ hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hcb
      linarith
    have hz : h x = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [hz]
  obtain ⟨C2, hC2_pos, hC2⟩ := aff_bump_fourier_decay ψ hψ_smooth hψ_supp 2
  have hO_Fh : (𝓕 h) =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-(2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (4 * C2 / L) ?_
    have hev : ∀ᶠ ξ : ℝ in cocompact ℝ, 2 * |α| + 1 ≤ |ξ| := by
      rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot,
        Filter.eventually_atTop]
      refine ⟨⟨-(2 * |α| + 1), fun ξ hξ => ?_⟩, ⟨2 * |α| + 1, fun ξ hξ => ?_⟩⟩
      · have hle : ξ ≤ 0 := by linarith [abs_nonneg α]
        rw [abs_of_nonpos hle]; linarith
      · have hge : 0 ≤ ξ := by linarith [abs_nonneg α]
        rw [abs_of_nonneg hge]; exact hξ
    filter_upwards [hev] with ξ hξ
    rw [hF ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    have hξ_pos : 0 < |ξ| := by linarith [abs_nonneg α]
    have hsub : |ξ| / 2 ≤ |ξ - α| := by
      have h1 : |ξ| - |α| ≤ |ξ - α| := abs_sub_abs_le_abs_sub ξ α
      linarith
    have hbd := hC2 (L * (ξ - α))
    have hden_pos : 0 < 1 + |L * (ξ - α)| ^ 2 := by positivity
    have hnorm : ‖gmFourier (fun y => (ψ y : ℂ)) (L * (ξ - α))‖ ≤
        C2 / (L ^ 2 * (|ξ| / 2) ^ 2) := by
      have h1 : ‖gmFourier (fun y => (ψ y : ℂ)) (L * (ξ - α))‖ ≤
          C2 / (1 + |L * (ξ - α)| ^ 2) := (le_div_iff₀' hden_pos).mpr hbd
      refine h1.trans (div_le_div_of_nonneg_left hC2_pos.le (by positivity) ?_)
      have h2 : L * (|ξ| / 2) ≤ |L * (ξ - α)| := by
        rw [abs_mul, abs_of_pos hL]
        exact mul_le_mul_of_nonneg_left hsub hL.le
      have h3 : (L * (|ξ| / 2)) ^ 2 ≤ |L * (ξ - α)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      linarith
    have hrhs : ‖|ξ| ^ (-(2 : ℝ))‖ = (|ξ| ^ 2)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg _),
        Real.rpow_two]
    rw [hrhs]
    calc L * ‖gmFourier (fun y => (ψ y : ℂ)) (L * (ξ - α))‖
        ≤ L * (C2 / (L ^ 2 * (|ξ| / 2) ^ 2)) := mul_le_mul_of_nonneg_left hnorm hL.le
      _ = 4 * C2 / L * (|ξ| ^ 2)⁻¹ := by field_simp [hL.ne', hξ_pos.ne']; ring
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont one_lt_two hO_h hO_Fh 0
  have hrhs_eq : (∑' n : ℤ, 𝓕 h (n : ℝ) * fourier n (0 : UnitAddCircle)) =
      ∑' m : ℤ, (L : ℂ) * gmFourier (fun y => (ψ y : ℂ)) (L * ((m : ℝ) - α)) := by
    refine tsum_congr fun m => ?_
    rw [hF (m : ℝ), fourier_eval_zero, mul_one]
  simpa [h] using hpois.trans hrhs_eq

lemma aff_tsum_tail_bound_one_side {L B C : ℝ} {N : ℕ}
    (hL : 0 < L) (hB : 1 ≤ B) (hC : 0 ≤ C) (hN : 2 ≤ N)
    (g : ℤ → ℝ) (α : ℝ)
    (hg0 : ∀ n : ℤ, 0 ≤ g n)
    (hg : ∀ n : ℤ, B < L * ((n : ℝ) - α) → g n ≤ C / (L * ((n : ℝ) - α)) ^ N) :
    Summable (fun n : ℤ => if B < L * ((n : ℝ) - α) then g n else 0) ∧
    ∑' n : ℤ, (if B < L * ((n : ℝ) - α) then g n else 0) ≤
      C * (B ^ (-(N : ℤ)) + B ^ (1 - (N : ℤ)) / (L * ((N : ℝ) - 1))) := by
  let k₀ : ℤ := Int.floor (α + B / L) + 1
  have hk₀_gt : α + B / L < (k₀ : ℝ) := by
    dsimp only [k₀]; push_cast; exact Int.lt_floor_add_one _
  have hBpos : 0 < B := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let F : ℕ → ℝ := fun m => C * (B + L * (m : ℝ)) ^ (-(N : ℤ))
  have hpart : ∀ K : ℕ, ∑ m ∈ Finset.range K, F m ≤
      C * (B ^ (-(N : ℤ)) + B ^ (1 - (N : ℤ)) / (L * ((N : ℝ) - 1))) := by
    intro K
    rcases K with _ | K
    · simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    · rw [Finset.sum_range_succ']
      have h0 : F 0 = C * B ^ (-(N : ℤ)) := by simp [F]
      have hstep : ∀ m : ℕ, F (m + 1) ≤
          C * ∫ t in (m : ℝ)..((m : ℝ) + 1), (B + L * t) ^ (-(N : ℤ)) := by
        intro m
        dsimp only [F]
        refine mul_le_mul_of_nonneg_left ?_ hC
        have hcont : ContinuousOn (fun t : ℝ => (B + L * t) ^ (-(N : ℤ)))
            (Set.uIcc (m : ℝ) ((m : ℝ) + 1)) := by
          refine ContinuousOn.zpow₀ (by fun_prop) _ ?_
          intro t ht
          left
          have htm : (m : ℝ) ≤ t := by
            rw [Set.uIcc_of_le (by linarith)] at ht; exact ht.1
          exact (by nlinarith : 0 < B + L * t).ne'
        have hint : IntervalIntegrable (fun t : ℝ => (B + L * t) ^ (-(N : ℤ))) volume
            (m : ℝ) ((m : ℝ) + 1) := hcont.intervalIntegrable
        have hconst : (B + L * ((m + 1 : ℕ) : ℝ)) ^ (-(N : ℤ)) =
            ∫ _t in (m : ℝ)..((m : ℝ) + 1), (B + L * ((m + 1 : ℕ) : ℝ)) ^ (-(N : ℤ)) := by
          simp
        rw [hconst]
        refine intervalIntegral.integral_mono_on (μ := volume) (by linarith)
          (intervalIntegrable_const (μ := volume)) hint ?_
        intro t ht
        have hpos : 0 < B + L * t := by nlinarith [ht.1]
        have hle : B + L * t ≤ B + L * ((m + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith [ht.2]
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hpos N) (pow_le_pow_left₀ hpos.le hle N)
      have htail : ∑ m ∈ Finset.range K, F (m + 1) ≤
          C * ∫ t in (0 : ℝ)..(K : ℝ), (B + L * t) ^ (-(N : ℤ)) := by
        calc ∑ m ∈ Finset.range K, F (m + 1)
            ≤ ∑ m ∈ Finset.range K,
                C * ∫ t in (m : ℝ)..((m : ℝ) + 1), (B + L * t) ^ (-(N : ℤ)) :=
              Finset.sum_le_sum fun m _ => hstep m
          _ = C * ∑ m ∈ Finset.range K,
                ∫ t in (m : ℝ)..((m : ℝ) + 1), (B + L * t) ^ (-(N : ℤ)) := by
              rw [Finset.mul_sum]
          _ = C * ∫ t in (0 : ℝ)..(K : ℝ), (B + L * t) ^ (-(N : ℤ)) := by
              congr 1
              have hint_each : ∀ m ∈ Finset.range K,
                  IntervalIntegrable (fun t : ℝ => (B + L * t) ^ (-(N : ℤ))) volume
                    (m : ℝ) ((m : ℝ) + 1) := by
                intro m _
                refine (ContinuousOn.zpow₀ (by fun_prop) _ ?_).intervalIntegrable
                intro t ht
                left
                rw [Set.uIcc_of_le (by linarith)] at ht
                exact (by nlinarith [ht.1] : 0 < B + L * t).ne'
              have htel := intervalIntegral.sum_integral_adjacent_intervals
                (a := fun m : ℕ => (m : ℝ)) (n := K)
                (f := fun t : ℝ => (B + L * t) ^ (-(N : ℤ))) (fun m hm => by
                  simpa [Nat.cast_add, Nat.cast_one] using hint_each m (Finset.mem_range.mpr hm))
              simpa [Nat.cast_add, Nat.cast_one] using htel
      have hint_val : ∫ t in (0 : ℝ)..(K : ℝ), (B + L * t) ^ (-(N : ℤ)) ≤
          B ^ (1 - (N : ℤ)) / (L * ((N : ℝ) - 1)) := by
        let G : ℝ → ℝ := fun t => -(((B + L * t) ^ (N - 1))⁻¹ / (L * ((N : ℝ) - 1)))
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (K : ℝ),
            HasDerivAt G ((B + L * t) ^ (-(N : ℤ))) t := by
          intro t ht
          rw [Set.uIcc_of_le (Nat.cast_nonneg K)] at ht
          have hpos : 0 < B + L * t := by nlinarith [ht.1]
          have hlin : HasDerivAt (fun s : ℝ => B + L * s) L t := by
            have h1 := (hasDerivAt_const t B).add ((hasDerivAt_id t).const_mul L)
            have h2 : (0 : ℝ) + L * 1 = L := by ring
            rw [h2] at h1
            exact h1
          have hpow : HasDerivAt (fun s : ℝ => (B + L * s) ^ (N - 1))
              (((N - 1 : ℕ) : ℝ) * (B + L * t) ^ (N - 1 - 1) * L) t :=
            hlin.pow (N - 1)
          have hinv := (hpow.inv (pow_pos hpos (N - 1)).ne').div_const (L * ((N : ℝ) - 1)) |>.neg
          refine hinv.congr_deriv ?_
          have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          have hpow_split : ((B + L * t) ^ (N - 1)) ^ 2 =
              (B + L * t) ^ (N - 1 - 1) * (B + L * t) ^ N := by
            rw [← pow_mul, ← pow_add]
            congr 1; omega
          rw [zpow_neg, zpow_natCast, hN_cast, hpow_split]
          have hne1 : (B + L * t) ^ (N - 1 - 1) ≠ 0 := (pow_pos hpos _).ne'
          have hne2 : (B + L * t) ^ N ≠ 0 := (pow_pos hpos _).ne'
          field_simp [hL.ne', hN1.ne', hne1, hne2]
        have hint_K : IntervalIntegrable (fun t : ℝ => (B + L * t) ^ (-(N : ℤ))) volume 0 (K : ℝ) := by
          refine (ContinuousOn.zpow₀ (by fun_prop) _ ?_).intervalIntegrable
          intro t ht
          left
          rw [Set.uIcc_of_le (Nat.cast_nonneg K)] at ht
          exact (by nlinarith [ht.1] : 0 < B + L * t).ne'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_K]
        dsimp only [G]
        have hzpow : B ^ (1 - (N : ℤ)) = (B ^ (N - 1))⁻¹ := by
          have hexp : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
          rw [hexp, zpow_neg, zpow_natCast]
        rw [hzpow, mul_zero, add_zero]
        have hnonneg : 0 ≤ ((B + L * (K : ℝ)) ^ (N - 1))⁻¹ / (L * ((N : ℝ) - 1)) := by
          positivity
        linarith
      rw [h0]
      calc (∑ m ∈ Finset.range K, F (m + 1)) + C * B ^ (-(N : ℤ))
          ≤ C * (B ^ (1 - (N : ℤ)) / (L * ((N : ℝ) - 1))) + C * B ^ (-(N : ℤ)) := by
            have := htail.trans (mul_le_mul_of_nonneg_left hint_val hC)
            linarith
        _ = C * (B ^ (-(N : ℤ)) + B ^ (1 - (N : ℤ)) / (L * ((N : ℝ) - 1))) := by ring
  have hF_nonneg : ∀ m : ℕ, 0 ≤ F m := fun m => mul_nonneg hC (zpow_nonneg (by positivity) _)
  have hF_summ : Summable F := summable_of_sum_range_le hF_nonneg hpart
  have hF_tsum : ∑' m : ℕ, F m ≤
      C * (B ^ (-(N : ℤ)) + B ^ (1 - (N : ℤ)) / (L * ((N : ℝ) - 1))) :=
    hF_summ.tsum_le_of_sum_range_le hpart
  let emb : ℕ → ℤ := fun m => k₀ + (m : ℤ)
  have hemb_inj : Function.Injective emb := fun a b h => by dsimp [emb] at h; omega
  have hdom_nat : ∀ m : ℕ, (if B < L * ((emb m : ℝ) - α) then g (emb m) else 0) ≤ F m := by
    intro m
    have hgt : B < L * ((emb m : ℝ) - α) := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : B / L < (k₀ : ℝ) - α := by linarith
      have h2 : B < L * ((k₀ : ℝ) - α) := (div_lt_iff₀' hL).mp h1
      dsimp only [emb]; push_cast; nlinarith
    rw [ite_eq_left_iff.mpr (fun h => (h hgt).elim)]
    refine (hg (emb m) hgt).trans ?_
    dsimp only [F]
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hle : B + L * (m : ℝ) ≤ L * ((emb m : ℝ) - α) := by
      have h1 : B / L < (k₀ : ℝ) - α := by linarith
      have h2 : B < L * ((k₀ : ℝ) - α) := (div_lt_iff₀' hL).mp h1
      dsimp only [emb]; push_cast; nlinarith
    exact inv_anti₀ (pow_pos (by positivity) N) (pow_le_pow_left₀ (by positivity) hle N)
  have hzero_outside : ∀ n : ℤ, n ∉ Set.range emb →
      (if B < L * ((n : ℝ) - α) then g n else 0) = 0 := by
    intro n hn
    refine ite_eq_right_iff.mpr fun hgt => ?_
    exfalso
    have h1 : α + B / L < (n : ℝ) := by
      have := (div_lt_iff₀' hL).mpr hgt
      linarith
    have h2 : k₀ ≤ n := by
      have hfl : Int.floor (α + B / L) < n := (Int.floor_lt).mpr h1
      dsimp only [k₀]; omega
    exact hn ⟨(n - k₀).toNat, by dsimp only [emb]; omega⟩
  have hnat_summ : Summable (fun m : ℕ => if B < L * ((emb m : ℝ) - α) then g (emb m) else 0) :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> [exact hg0 _; exact le_rfl]) hdom_nat hF_summ
  have hint_summ : Summable (fun n : ℤ => if B < L * ((n : ℝ) - α) then g n else 0) :=
    (Function.Injective.summable_iff hemb_inj hzero_outside).mp hnat_summ
  refine ⟨hint_summ, ?_⟩
  have htsum_eq : (∑' n : ℤ, if B < L * ((n : ℝ) - α) then g n else 0) =
      ∑' m : ℕ, if B < L * ((emb m : ℝ) - α) then g (emb m) else 0 := by
    exact ((Function.Injective.hasSum_iff hemb_inj hzero_outside).mp hnat_summ.hasSum).tsum_eq
  rw [htsum_eq]
  exact (hnat_summ.tsum_le_tsum hdom_nat hF_summ).trans hF_tsum

lemma aff_tsum_tail_bound {L B C : ℝ} {N : ℕ}
    (hL : 0 < L) (hB : 1 ≤ B) (hC : 0 ≤ C) (hN : 2 ≤ N)
    (g : ℤ → ℝ) (α : ℝ)
    (hg0 : ∀ n : ℤ, 0 ≤ g n)
    (hg : ∀ n : ℤ, B < L * |(n : ℝ) - α| → g n ≤ C / (L * |(n : ℝ) - α|) ^ N) :
    Summable (fun n : ℤ => if B < L * |(n : ℝ) - α| then g n else 0) ∧
    ∑' n : ℤ, (if B < L * |(n : ℝ) - α| then g n else 0) ≤
      2 * C * (B ^ (-(N : ℤ)) + B ^ (1 - (N : ℤ)) / (L * ((N : ℝ) - 1))) := by
  have hpos := aff_tsum_tail_bound_one_side hL hB hC hN g α hg0 (fun n hn => by
    have hsub : 0 < (n : ℝ) - α := by nlinarith
    have hgt : B < L * |(n : ℝ) - α| := by rwa [abs_of_pos hsub]
    simpa [abs_of_pos hsub] using hg n hgt)
  have hneg := aff_tsum_tail_bound_one_side hL hB hC hN (fun n => g (-n)) (-α) (fun n => hg0 (-n))
    (fun n hn => by
      have hsub : 0 < (n : ℝ) - (-α) := by nlinarith
      have habs : |((-n : ℤ) : ℝ) - α| = (n : ℝ) - (-α) := by
        have : ((-n : ℤ) : ℝ) - α = -((n : ℝ) - (-α)) := by push_cast; ring
        rw [this, abs_neg, abs_of_pos hsub]
      have hgt : B < L * |((-n : ℤ) : ℝ) - α| := by rwa [habs]
      have h1 := hg (-n) hgt
      rwa [habs] at h1)
  have hneg_comp : Summable (fun n : ℤ => if B < L * (α - (n : ℝ)) then g n else 0) ∧
      ∑' n : ℤ, (if B < L * (α - (n : ℝ)) then g n else 0) ≤
        C * (B ^ (-(N : ℤ)) + B ^ (1 - (N : ℤ)) / (L * ((N : ℝ) - 1))) := by
    have heq : (fun n : ℤ => if B < L * (α - (n : ℝ)) then g n else 0) =
        (fun n : ℤ => if B < L * (((-n : ℤ) : ℝ) - (-α)) then g (-(-n)) else 0) := by
      ext n; simp only [neg_neg, Int.cast_neg, sub_neg_eq_add]; congr 2; ring
    constructor
    · rw [heq]; exact hneg.1.comp_injective neg_injective
    · rw [heq]
      have hts := Equiv.tsum_eq (Equiv.neg ℤ)
        (fun n : ℤ => if B < L * ((n : ℝ) - (-α)) then g (-n) else 0)
      simpa using hts.le.trans hneg.2
  have hsplit : ∀ n : ℤ, (if B < L * |(n : ℝ) - α| then g n else 0) ≤
      (if B < L * ((n : ℝ) - α) then g n else 0) +
      (if B < L * (α - (n : ℝ)) then g n else 0) := by
    intro n
    rcases le_or_gt 0 ((n : ℝ) - α) with h | h
    · rw [abs_of_nonneg h]
      by_cases h1 : B < L * ((n : ℝ) - α)
      · rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim)]
        have h2 : ¬(B < L * (α - (n : ℝ))) := by nlinarith
        rw [ite_eq_right_iff.mpr (fun hb => (h2 hb).elim)]
        linarith
      · rw [ite_eq_right_iff.mpr (fun hb => (h1 hb).elim)]
        have h2 : ¬(B < L * (α - (n : ℝ))) := by nlinarith
        rw [ite_eq_right_iff.mpr (fun hb => (h2 hb).elim)]
        linarith
    · rw [abs_of_neg h, neg_sub]
      have h1 : ¬(B < L * ((n : ℝ) - α)) := by nlinarith
      rw [ite_eq_right_iff.mpr (fun hb => (h1 hb).elim)]
      linarith
  have hsum_add := hpos.1.add hneg_comp.1
  have hsumm : Summable (fun n : ℤ => if B < L * |(n : ℝ) - α| then g n else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact hg0 n; exact le_rfl]) hsplit hsum_add
  refine ⟨hsumm, ?_⟩
  calc ∑' n : ℤ, (if B < L * |(n : ℝ) - α| then g n else 0)
      ≤ ∑' n : ℤ, ((if B < L * ((n : ℝ) - α) then g n else 0) +
          (if B < L * (α - (n : ℝ)) then g n else 0)) :=
        hsumm.tsum_le_tsum hsplit hsum_add
    _ = (∑' n : ℤ, if B < L * ((n : ℝ) - α) then g n else 0) +
        (∑' n : ℤ, if B < L * (α - (n : ℝ)) then g n else 0) :=
        hpos.1.tsum_add hneg_comp.1
    _ ≤ 2 * C * (B ^ (-(N : ℤ)) + B ^ (1 - (N : ℤ)) / (L * ((N : ℝ) - 1))) := by
        linarith [hpos.2, hneg_comp.2]

lemma aff_divisor_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  intro ε hε
  let P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε)) + 1
  let B₀ : ℝ := max 1 (1 / (ε * Real.log 2))
  have hB₀_ge1 : 1 ≤ B₀ := le_max_left _ _
  have hB₀_pos : 0 < B₀ := by linarith
  refine ⟨B₀ ^ P₀, pow_pos hB₀_pos P₀, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard : ((Nat.divisors n).card : ℝ) =
      ∏ p ∈ n.primeFactors, (((n.factorization p : ℕ) : ℝ) + 1) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
    congr 1 with p
    push_cast
    rfl
  have hprod_rpow : ∀ (s : Finset ℕ) (a : ℕ → ℝ), (∀ p ∈ s, 0 ≤ a p) →
      (∏ p ∈ s, a p) ^ ε = ∏ p ∈ s, (a p) ^ ε := by
    intro s a ha
    classical
    induction s using Finset.induction_on with
    | empty => simp [Real.one_rpow]
    | insert p s hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp,
        Real.mul_rpow (ha p (Finset.mem_insert_self p s))
          (Finset.prod_nonneg fun q hq => ha q (Finset.mem_insert_of_mem hq)),
        ih (fun q hq => ha q (Finset.mem_insert_of_mem hq))]
  have hn_prod : ((n : ℝ) ^ ε) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ε := by
    have hfac := Nat.prod_factorization_pow_eq_self hn0
    have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p : ℝ) := by
      have h1 : (n : ℝ) = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) := by
        rw [← Nat.support_factorization]
        exact_mod_cast hfac.symm
      rw [h1, Nat.cast_prod]
      congr 1 with p
      rw [Nat.cast_pow, Real.rpow_natCast]
    rw [hcast, hprod_rpow _ _ (fun p _ => by positivity)]
  have hfactor : ∀ p ∈ n.primeFactors,
      (((n.factorization p : ℕ) : ℝ) + 1) / ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ε ≤
        if p < P₀ then B₀ else 1 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set k : ℕ := n.factorization p
    have hpow_eq : ((p : ℝ) ^ (k : ℝ)) ^ ε = ((p : ℝ) ^ ε) ^ k := by
      rw [← Real.rpow_mul hp_pos.le, mul_comm, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
    rw [hpow_eq]
    split_ifs with hlt
    · have h2_le : ((2 : ℝ) ^ ε) ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
        pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by positivity) hp2 hε.le) k
      have hexp : 1 + (k : ℝ) * (ε * Real.log 2) ≤ ((2 : ℝ) ^ ε) ^ k := by
        have hrew : ((2 : ℝ) ^ ε) ^ k = Real.exp ((k : ℝ) * (ε * Real.log 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            Real.rpow_def_of_pos (by positivity)]
          ring_nf
        rw [hrew]
        linarith [Real.add_one_le_exp ((k : ℝ) * (ε * Real.log 2))]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hden_pos : 0 < ((p : ℝ) ^ ε) ^ k := by positivity
      rw [div_le_iff₀ hden_pos]
      have hB1 : 1 ≤ B₀ := hB₀_ge1
      have hB2 : 1 ≤ B₀ * (ε * Real.log 2) := by
        have : 1 / (ε * Real.log 2) ≤ B₀ := le_max_right _ _
        exact (div_le_iff₀ (mul_pos hε hlog2)).mp this
      calc (k : ℝ) + 1
          ≤ B₀ * (1 + (k : ℝ) * (ε * Real.log 2)) := by
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith
        _ ≤ B₀ * ((p : ℝ) ^ ε) ^ k :=
            mul_le_mul_of_nonneg_left (hexp.trans h2_le) hB₀_pos.le
    · have hge : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have h1 : P₀ ≤ p := not_lt.mp hlt
        have h2 : (Nat.ceil ((2 : ℝ) ^ (1 / ε)) : ℝ) ≤ (p : ℝ) := by
          have : Nat.ceil ((2 : ℝ) ^ (1 / ε)) ≤ p := by omega
          exact_mod_cast this
        exact (Nat.le_ceil _).trans h2
      have h2_le_pe : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have := Real.rpow_le_rpow (by positivity) hge hε.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at this
        exact this
      have hk_le : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
        have : k + 1 ≤ 2 ^ k := by
          induction k with
          | zero => simp
          | succ m ih =>
            have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
            calc m + 1 + 1 ≤ 2 ^ m + 2 ^ m := by omega
              _ = 2 ^ (m + 1) := by ring
        exact_mod_cast this
      have hden_pos : 0 < ((p : ℝ) ^ ε) ^ k := by positivity
      rw [div_le_one hden_pos]
      exact hk_le.trans (pow_le_pow_left₀ (by positivity) h2_le_pe k)
  have hden_pos : 0 < (n : ℝ) ^ ε := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  rw [← div_le_iff₀ hden_pos, hcard, hn_prod, ← Finset.prod_div_distrib]
  calc ∏ p ∈ n.primeFactors,
          (((n.factorization p : ℕ) : ℝ) + 1) / ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ε
      ≤ ∏ p ∈ n.primeFactors, (if p < P₀ then B₀ else 1) := by
        gcongr with p hp
        exact hfactor p hp
    _ = ∏ p ∈ n.primeFactors.filter (· < P₀), B₀ := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ = B₀ ^ (n.primeFactors.filter (· < P₀)).card := by
        rw [Finset.prod_const]
    _ ≤ B₀ ^ P₀ := by
        refine pow_le_pow_right₀ hB₀_ge1 ?_
        have hsub : n.primeFactors.filter (· < P₀) ⊆ Finset.range P₀ := by
          intro p hp
          rw [Finset.mem_filter] at hp
          exact Finset.mem_range.mpr hp.2
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀)

-- Layer 3: Smoothing kernel `aff_smooth` and preservation of `aff_Good`

def aff_phi0Obj : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

def aff_phi0 (x : ℝ) : ℝ := aff_phi0Obj x

def aff_I0 : ℝ := ∫ x : ℝ, aff_phi0 x

lemma aff_phi0_nonneg (x : ℝ) : 0 ≤ aff_phi0 x := aff_phi0Obj.nonneg

lemma aff_phi0_contDiff : ContDiff ℝ (⊤ : ℕ∞) aff_phi0 := aff_phi0Obj.contDiff

lemma aff_phi0_hasCompactSupport : HasCompactSupport aff_phi0 :=
  aff_phi0Obj.hasCompactSupport

lemma aff_phi0_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : aff_phi0 x = 1 := by
  apply aff_phi0Obj.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hx

lemma aff_phi0_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : aff_phi0 x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (aff_phi0Obj : ℝ → ℝ) := hne
  rw [aff_phi0Obj.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  change |x| < 1 at hmem
  linarith

lemma aff_I0_pos : 0 < aff_I0 := by
  unfold aff_I0
  have hint : Integrable aff_phi0 volume :=
    aff_phi0_contDiff.continuous.integrable_of_hasCompactSupport aff_phi0_hasCompactSupport
  have hge : (1 : ℝ) ≤ ∫ x in Set.Icc (-(1 / 2) : ℝ) (1 / 2), aff_phi0 x := by
    have hcongr : ∫ x in Set.Icc (-(1 / 2) : ℝ) (1 / 2), aff_phi0 x =
        ∫ _x in Set.Icc (-(1 / 2) : ℝ) (1 / 2), (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      exact aff_phi0_one_of_abs_le (abs_le.mpr hx)
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hle : ∫ x in Set.Icc (-(1 / 2) : ℝ) (1 / 2), aff_phi0 x ≤ ∫ x : ℝ, aff_phi0 x :=
    setIntegral_le_integral hint (ae_of_all _ aff_phi0_nonneg)
  linarith

def aff_psi0 (x : ℝ) : ℝ := aff_phi0 x / aff_I0

lemma aff_psi0_nonneg (x : ℝ) : 0 ≤ aff_psi0 x :=
  div_nonneg (aff_phi0_nonneg x) aff_I0_pos.le

lemma aff_psi0_continuous : Continuous aff_psi0 :=
  aff_phi0_contDiff.continuous.div_const aff_I0

lemma aff_psi0_hasCompactSupport : HasCompactSupport aff_psi0 := by
  have : aff_psi0 = fun x => aff_I0⁻¹ * aff_phi0 x := by
    ext x; simp [aff_psi0, div_eq_inv_mul]
  rw [this]
  exact aff_phi0_hasCompactSupport.mul_left

lemma aff_psi0_integrable : Integrable aff_psi0 volume :=
  aff_psi0_continuous.integrable_of_hasCompactSupport aff_psi0_hasCompactSupport

lemma aff_psi0_integral : ∫ x : ℝ, aff_psi0 x = 1 := by
  unfold aff_psi0
  rw [integral_div]
  exact div_self aff_I0_pos.ne'

lemma aff_psi0_eq_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    aff_psi0 x = 1 / aff_I0 := by
  rw [aff_psi0, aff_phi0_one_of_abs_le hx]

lemma aff_psi0_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    aff_psi0 x = 0 := by
  rw [aff_psi0, aff_phi0_zero_of_one_le_abs hx, zero_div]

def aff_kernel (T : ℝ) (y : ℝ) : ℝ := T * aff_psi0 (T * y)

lemma aff_kernel_nonneg {T : ℝ} (hT : 0 < T) (y : ℝ) : 0 ≤ aff_kernel T y :=
  mul_nonneg hT.le (aff_psi0_nonneg _)

lemma aff_kernel_integrable {T : ℝ} (hT : 0 < T) : Integrable (aff_kernel T) volume :=
  (aff_psi0_integrable.comp_mul_left' hT.ne').const_mul T

lemma aff_kernel_integral {T : ℝ} (hT : 0 < T) : ∫ y : ℝ, aff_kernel T y = 1 := by
  unfold aff_kernel
  rw [integral_const_mul, Measure.integral_comp_mul_left (g := aff_psi0) T,
    smul_eq_mul, abs_inv, abs_of_pos hT, aff_psi0_integral]
  field_simp [hT.ne']

def aff_smooth (T : ℝ) (f : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ u' : ℝ, aff_kernel T (w - u') * f u'

lemma aff_smooth_eq_sub {T : ℝ} (f : ℝ → ℝ) (w : ℝ) :
    aff_smooth T f w = ∫ y : ℝ, aff_kernel T y * f (w - y) := by
  unfold aff_smooth
  have h1 := integral_sub_left_eq_self (fun u' => aff_kernel T (w - u') * f u') volume w
  simpa using h1.symm

lemma aff_smooth_nonneg {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf : aff_Good T R K f) (w : ℝ) : 0 ≤ aff_smooth T f w :=
  integral_nonneg fun _ => mul_nonneg (aff_kernel_nonneg hT _) (hf.2.1 _)

lemma aff_smooth_continuous {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf : aff_Good T R K f) : Continuous (aff_smooth T f) := by
  unfold aff_smooth
  have hbd : ∀ x : ℝ, aff_psi0 x ≤ 1 / aff_I0 := fun x =>
    div_le_div_of_nonneg_right (aff_phi0Obj.le_one) aff_I0_pos.le
  refine continuous_of_dominated (bound := fun u' => (T / aff_I0) * f u') ?_ ?_ ?_ ?_
  · intro w
    exact ((aff_psi0_continuous.comp (by fun_prop)).const_mul T |>.mul hf.1).aestronglyMeasurable
  · intro w
    filter_upwards with u'
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (aff_kernel_nonneg hT _) (hf.2.1 _))]
    have hk : aff_kernel T (w - u') ≤ T / aff_I0 := by
      unfold aff_kernel
      calc T * aff_psi0 (T * (w - u'))
          ≤ T * (1 / aff_I0) := mul_le_mul_of_nonneg_left (hbd _) hT.le
        _ = T / aff_I0 := by ring
    exact mul_le_mul_of_nonneg_right hk (hf.2.1 u')
  · exact (aff_Good_integrable hf).const_mul (T / aff_I0)
  · filter_upwards with u'
    exact ((aff_psi0_continuous.comp (by fun_prop)).const_mul T).mul continuous_const

lemma aff_smooth_supp {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf : aff_Good T R K f) {w : ℝ}
    (hw : w ∉ Set.Icc (-(R + 1 / T)) (R + 1 / T)) : aff_smooth T f w = 0 := by
  unfold aff_smooth
  refine integral_eq_zero_of_ae (ae_of_all _ fun u' => ?_)
  dsimp only
  have hinvT : (0 : ℝ) < 1 / T := by positivity
  by_cases hu' : u' ∈ Set.Icc (-R) R
  · have hdiff : 1 / T ≤ |w - u'| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
      rcases hw with h1 | h2
      · have hgt : 1 / T < u' - w := by linarith [hu'.1]
        have hneg : w - u' < 0 := by linarith
        rw [abs_of_neg hneg]; linarith
      · have hgt : 1 / T < w - u' := by linarith [hu'.2]
        have hpos : 0 < w - u' := by linarith
        rw [abs_of_pos hpos]; linarith
    have hmul : 1 ≤ |T * (w - u')| := by
      rw [abs_mul, abs_of_pos hT]
      have := mul_le_mul_of_nonneg_left hdiff hT.le
      rwa [mul_one_div_cancel hT.ne'] at this
    rw [aff_kernel, aff_psi0_zero_of_one_le_abs hmul, mul_zero, zero_mul]
    rfl
  · rw [hf.2.2.1 u' hu', mul_zero]
    rfl

lemma aff_smooth_integral_eq {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf : aff_Good T R K f) :
    ∫ w : ℝ, aff_smooth T f w = ∫ u : ℝ, f u := by
  have hint_prod : Integrable (fun p : ℝ × ℝ => aff_kernel T (p.1 - p.2) * f p.2)
      (volume.prod volume) := by
    have hconv := (aff_Good_integrable hf).convolution_integrand
      (ContinuousLinearMap.mul ℝ ℝ) (aff_kernel_integrable hT)
    refine hconv.congr (ae_of_all _ fun p => ?_)
    simp [mul_comm]
  calc ∫ w : ℝ, aff_smooth T f w
      = ∫ w : ℝ, ∫ u' : ℝ, aff_kernel T (w - u') * f u' := rfl
    _ = ∫ u' : ℝ, ∫ w : ℝ, aff_kernel T (w - u') * f u' := integral_integral_swap hint_prod
    _ = ∫ u' : ℝ, (∫ w : ℝ, aff_kernel T (w - u')) * f u' := by
        congr 1 with u'; rw [integral_mul_const]
    _ = ∫ u' : ℝ, 1 * f u' := by
        congr 1 with u'
        rw [integral_sub_right_eq_self (aff_kernel T) u', aff_kernel_integral hT]
    _ = ∫ u : ℝ, f u := by simp

lemma aff_smooth_l2_le {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf : aff_Good T R K f) :
    ∫ w : ℝ, (aff_smooth T f w) ^ 2 ≤ ∫ u : ℝ, f u ^ 2 := by
  obtain ⟨Mf, hMf⟩ := (aff_Good_hasCompactSupport hf).exists_bound_of_continuous hf.1
  have hMf' : ∀ u : ℝ, f u ≤ Mf := fun u => (le_abs_self _).trans (hMf u)
  have hpt : ∀ w : ℝ, (aff_smooth T f w) ^ 2 ≤ ∫ y : ℝ, aff_kernel T y * f (w - y) ^ 2 := by
    intro w
    let c := aff_smooth T f w
    have hk := aff_kernel_integrable hT
    have h1 : Integrable (fun y : ℝ => aff_kernel T y * f (w - y) ^ 2) volume := by
      refine (hk.const_mul (Mf ^ 2)).mono' ?_ ?_
      · exact ((aff_psi0_continuous.comp (by fun_prop)).const_mul T |>.mul
          ((hf.1.comp (by fun_prop)).pow 2)).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (aff_kernel_nonneg hT _) (sq_nonneg _))]
        have hfy : f (w - y) ^ 2 ≤ Mf ^ 2 := by
          have := hf.2.1 (w - y)
          have := hMf' (w - y)
          nlinarith
        calc aff_kernel T y * f (w - y) ^ 2
            ≤ aff_kernel T y * Mf ^ 2 := mul_le_mul_of_nonneg_left hfy (aff_kernel_nonneg hT _)
          _ = Mf ^ 2 * aff_kernel T y := by ring
    have h2 : Integrable (fun y : ℝ => aff_kernel T y * f (w - y)) volume := by
      refine (hk.const_mul (max Mf 0)).mono' ?_ ?_
      · exact ((aff_psi0_continuous.comp (by fun_prop)).const_mul T |>.mul
          (hf.1.comp (by fun_prop))).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (aff_kernel_nonneg hT _) (hf.2.1 _))]
        calc aff_kernel T y * f (w - y)
            ≤ aff_kernel T y * max Mf 0 :=
              mul_le_mul_of_nonneg_left ((hMf' _).trans (le_max_left _ _)) (aff_kernel_nonneg hT _)
          _ = max Mf 0 * aff_kernel T y := by ring
    have h3 : Integrable (fun y : ℝ => aff_kernel T y * c ^ 2) volume := hk.mul_const _
    have h0 : 0 ≤ ∫ y : ℝ, aff_kernel T y * (f (w - y) - c) ^ 2 :=
      integral_nonneg fun y => mul_nonneg (aff_kernel_nonneg hT y) (sq_nonneg _)
    have hexp : ∫ y : ℝ, aff_kernel T y * (f (w - y) - c) ^ 2 =
        (∫ y : ℝ, aff_kernel T y * f (w - y) ^ 2) -
        (2 * c) * (∫ y : ℝ, aff_kernel T y * f (w - y)) +
        (∫ y : ℝ, aff_kernel T y) * c ^ 2 := by
      have hfun : (fun y : ℝ => aff_kernel T y * (f (w - y) - c) ^ 2) =
          (fun y : ℝ => (aff_kernel T y * f (w - y) ^ 2 -
            (2 * c) * (aff_kernel T y * f (w - y))) + aff_kernel T y * c ^ 2) := by
        ext y; ring
      have hsub := integral_sub h1 (h2.const_mul (2 * c))
      have hadd := integral_add (h1.sub (h2.const_mul (2 * c))) h3
      have hcm := integral_const_mul (μ := volume) (2 * c) (fun y : ℝ => aff_kernel T y * f (w - y))
      have hmc := integral_mul_const (μ := volume) (c ^ 2) (fun y : ℝ => aff_kernel T y)
      rw [hfun]
      change ∫ y : ℝ, ((fun y => aff_kernel T y * f (w - y) ^ 2) -
          (fun y => (2 * c) * (aff_kernel T y * f (w - y)))) y + (fun y => aff_kernel T y * c ^ 2) y = _
      rw [hadd]
      change (∫ y : ℝ, (fun y => aff_kernel T y * f (w - y) ^ 2) y -
          (fun y => (2 * c) * (aff_kernel T y * f (w - y))) y) + _ = _
      rw [hsub, hcm, hmc]
    rw [hexp, aff_kernel_integral hT, ← aff_smooth_eq_sub] at h0
    dsimp only [c] at h0
    linarith
  have hint_prod : Integrable (fun p : ℝ × ℝ => aff_kernel T p.2 * f (p.1 - p.2) ^ 2)
      (volume.prod volume) := by
    have hconv := (aff_kernel_integrable hT).convolution_integrand
      (ContinuousLinearMap.mul ℝ ℝ) (aff_Good_integrable_sq hf)
    refine hconv.congr (ae_of_all _ fun p => ?_)
    simp
  have hint_rhs : Integrable (fun w : ℝ => ∫ y : ℝ, aff_kernel T y * f (w - y) ^ 2) volume :=
    hint_prod.integral_prod_left
  have hint_lhs : Integrable (fun w : ℝ => (aff_smooth T f w) ^ 2) volume := by
    refine hint_rhs.mono' ((aff_smooth_continuous hT hf).pow 2).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt w
  calc ∫ w : ℝ, (aff_smooth T f w) ^ 2
      ≤ ∫ w : ℝ, ∫ y : ℝ, aff_kernel T y * f (w - y) ^ 2 :=
        integral_mono hint_lhs hint_rhs hpt
    _ = ∫ y : ℝ, ∫ w : ℝ, aff_kernel T y * f (w - y) ^ 2 := integral_integral_swap hint_prod
    _ = ∫ y : ℝ, aff_kernel T y * ∫ w : ℝ, f (w - y) ^ 2 := by
        congr 1 with y; rw [integral_const_mul]
    _ = (∫ y : ℝ, aff_kernel T y) * ∫ u : ℝ, f u ^ 2 := by
        simp_rw [integral_sub_right_eq_self (fun u => f u ^ 2)]
        rw [integral_mul_const]
    _ = ∫ u : ℝ, f u ^ 2 := by rw [aff_kernel_integral hT, one_mul]

lemma aff_smooth_norm_fourier_le {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf : aff_Good T R K f) (ξ : ℝ) :
    ‖gmFourier (fun w => (aff_smooth T f w : ℂ)) ξ‖ ≤
      ‖gmFourier (fun u => (f u : ℂ)) ξ‖ := by
  let kC : ℝ → ℂ := fun y => (aff_kernel T y : ℂ)
  let fC : ℝ → ℂ := fun u => (f u : ℂ)
  have hkC : Integrable kC volume := (aff_kernel_integrable hT).ofReal
  have hfC : Integrable fC volume := aff_Good_integrable_complex hf
  have hconv_eq : (fun w : ℝ => (aff_smooth T f w : ℂ)) =
      (fC ⋆[ContinuousLinearMap.mul ℂ ℂ] kC) := by
    ext w
    unfold aff_smooth
    have hint_w : Integrable (fun u' : ℝ => aff_kernel T (w - u') * f u') volume := by
      have hbd : ∀ x : ℝ, aff_psi0 x ≤ 1 / aff_I0 := fun x =>
        div_le_div_of_nonneg_right aff_phi0Obj.le_one aff_I0_pos.le
      refine ((aff_Good_integrable hf).const_mul (T / aff_I0)).mono' ?_ ?_
      · exact ((aff_psi0_continuous.comp (by fun_prop)).const_mul T |>.mul hf.1).aestronglyMeasurable
      · filter_upwards with u'
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (aff_kernel_nonneg hT _) (hf.2.1 _))]
        have hk : aff_kernel T (w - u') ≤ T / aff_I0 := by
          unfold aff_kernel
          calc T * aff_psi0 (T * (w - u'))
              ≤ T * (1 / aff_I0) := mul_le_mul_of_nonneg_left (hbd _) hT.le
            _ = T / aff_I0 := by ring
        exact mul_le_mul_of_nonneg_right hk (hf.2.1 u')
    rw [MeasureTheory.convolution_def]
    have hcomm := (Complex.ofRealCLM.integral_comp_comm hint_w).symm
    refine hcomm.trans ?_
    congr 1 with u'
    simp [fC, kC, mul_comm]
  have hF : gmFourier (fun w => (aff_smooth T f w : ℂ)) ξ =
      gmFourier fC ξ * gmFourier kC ξ := by
    unfold gmFourier
    rw [hconv_eq, Real.fourier_mul_convolution_eq hfC hkC ξ]
  rw [hF, norm_mul]
  have hk_norm : ‖gmFourier kC ξ‖ ≤ 1 := by
    unfold gmFourier
    calc ‖𝓕 kC ξ‖
        ≤ ∫ y : ℝ, ‖kC y‖ := Real.norm_fourier_le_integral_norm kC ξ
      _ = ∫ y : ℝ, aff_kernel T y := by
          congr 1 with y
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (aff_kernel_nonneg hT y)]
      _ = 1 := aff_kernel_integral hT
  calc ‖gmFourier fC ξ‖ * ‖gmFourier kC ξ‖
      ≤ ‖gmFourier fC ξ‖ * 1 := mul_le_mul_of_nonneg_left hk_norm (norm_nonneg _)
    _ = ‖gmFourier fC ξ‖ := mul_one _

lemma aff_smooth_Good {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf : aff_Good T R K f) :
    aff_Good T (R + 1 / T) K (aff_smooth T f) := by
  refine ⟨aff_smooth_continuous hT hf, aff_smooth_nonneg hT hf,
    fun w hw => aff_smooth_supp hT hf hw, ?_⟩
  intro j ε hε ξ hξ
  rw [aff_smooth_integral_eq hT hf]
  exact (aff_smooth_norm_fourier_le hT hf ξ).trans (hf.2.2.2 j ε hε ξ hξ)


end
end GMProof
