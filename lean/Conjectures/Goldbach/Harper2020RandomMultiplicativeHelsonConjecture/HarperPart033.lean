import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart028

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.RestrictedSecondMoment.Ranges -/
section HarperUnit125
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}

noncomputable def shiftLevel (a : ℝ) (r : ℕ) (hf : ℕ → ℝ) : ℝ :=
  2 * a + r + blockSlope 125 * r + |hf r| + 10 * Real.log (1 + r)

lemma le_shiftLevel {a : ℝ} (ha : 0 ≤ a) (r : ℕ) (hf : ℕ → ℝ) : a ≤ shiftLevel a r hf := by
  rw [shiftLevel]
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hB := (blockSlope_pos 125).le
  have hlog : (0 : ℝ) ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  nlinarith [abs_nonneg (hf r), hB, hr0, ha]

theorem barrierEventPair_subset_shiftLevel {Ω'' : Type*} {Z : ℕ → Ω'' → ℝ × ℝ} {n r : ℕ}
    {a : ℝ} {hf : ℕ → ℝ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hhf : ∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) :
    barrierEventPair Z n (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
        (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
      ⊆ barrierEventPair (fun m => Z (m + r)) (n - r)
          (fun m => -shiftLevel a r hf - blockSlope 125 * m)
          (fun m => shiftLevel a r hf + m + 10 * Real.log m)
          (fun m => -shiftLevel a r hf - blockSlope 125 * m)
          (fun m => shiftLevel a r hf + m + 10 * Real.log m) := by
  have hlog1r : (0 : ℝ) ≤ Real.log (1 + r) := by
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    exact Real.log_nonneg (by linarith)
  
  have hmono : ∀ (Y : ℕ → Ω'' → ℝ),
      barrierEvent (fun m => Y (m + r)) (n - r)
          (fun m => -(2 * a + r + blockSlope 125 * r + |hf r|) - blockSlope 125 * m)
          (fun m => (2 * a + r + blockSlope 125 * r + |hf r|) + m + hf (m + r))
        ⊆ barrierEvent (fun m => Y (m + r)) (n - r)
          (fun m => -shiftLevel a r hf - blockSlope 125 * m)
          (fun m => shiftLevel a r hf + m + 10 * Real.log m) := by
    intro Y
    refine barrierEvent_mono (fun j hj1 hjn => ?_) (fun j hj1 hjn => ?_)
    · rw [shiftLevel]
      linarith
    · 
      have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hjr : j + r ≤ n := by omega
      have habs := hhf (j + r) (by omega) hjr
      have hcast : ((j + r : ℕ) : ℝ) = (j : ℝ) + (r : ℝ) := by push_cast; ring
      have hprod : (j : ℝ) + (r : ℝ) ≤ (j : ℝ) * (1 + (r : ℝ)) := by nlinarith
      have hlogle : Real.log (((j + r : ℕ) : ℝ)) ≤ Real.log j + Real.log (1 + r) := by
        rw [hcast]
        calc Real.log ((j : ℝ) + (r : ℝ))
            ≤ Real.log ((j : ℝ) * (1 + (r : ℝ))) :=
              Real.log_le_log (by linarith) hprod
          _ = Real.log j + Real.log (1 + r) :=
              Real.log_mul (by linarith) (by linarith)
      rw [shiftLevel]
      linarith [(abs_le.1 habs).2, hlogle]
  exact Set.inter_subset_inter
    (le_trans (barrierEvent_subset_harper_shift hr hrn) (hmono (fun m ω => (Z m ω).1)))
    (le_trans (barrierEvent_subset_harper_shift hr hrn) (hmono (fun m ω => (Z m ω).2)))

lemma barrierEventPair_subset_of_le {Ω'' : Type*} {Z : ℕ → Ω'' → ℝ × ℝ} {n n' : ℕ}
    (h : n' ≤ n) {u₁ v₁ u₂ v₂ : ℕ → ℝ} :
    barrierEventPair Z n u₁ v₁ u₂ v₂ ⊆ barrierEventPair Z n' u₁ v₁ u₂ v₂ :=
  Set.inter_subset_inter (fun _ hω j hj1 hjn => hω j hj1 (hjn.trans h))
    (fun _ hω j hj1 hjn => hω j hj1 (hjn.trans h))

theorem le_measure_barrierEventPair_harper_of_prop7.{u} {Cst Tsh : ℝ}
    (hprop7 :
            ∀ (Ω' : Type u) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
        IsSteinhausPrimeValues X μ →
        ∀ (θ σ τ a : ℝ) (N r n : ℕ) (s₁ s₂ : ℂ) (hf : ℕ → ℝ),
          (125 : ℝ) ≤ θ → r + n ≤ N →
          s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
          |σ| * Real.log (blockScale θ (r + n + 1)) ≤ 1 →
          0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → Tsh ≤ τ * Real.exp ((r : ℝ) + θ) →
          (∀ m, m < n →
            boxEnvelope (blockSlope 125) m + boxEnvelope (blockSlope 125) (m + 1)
                + blockWindow m + blockWindow m + 13
              ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1)))) →
          max 1 (result1Threshold (1 / 18) (9 / 2)) ≤ a → 4 ≤ n →
          4 * Real.log n ^ 20 ≤ (n : ℝ) → 4 * Real.log n ^ 8 ≤ (n : ℝ) * (1 / 18) →
          (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω)
                (blockCutoff θ N) s₁ s₂ μ)
              (barrierEventPair
                (fun m ω => ∑ p ∈ primeBlockSub θ (m + r),
                  (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
                    localLog (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))) n
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
              ≤ Cst * min 1 (a / Real.sqrt n) ^ 2) :
          ∀ (Ω' : Type u) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
      IsSteinhausPrimeValues X μ →
      ∀ (θ σ τ a : ℝ) (N r d : ℕ) (s₁ s₂ : ℂ) (hf : ℕ → ℝ),
        (125 : ℝ) ≤ θ → 1 ≤ r → r + d + 4 ≤ N →
        s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
        |σ| * Real.log (blockScale θ (N - d + 1)) ≤ 1 →
        0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → Tsh ≤ τ * Real.exp ((r : ℝ) + θ) →
        (∀ m, m < N - d - r →
          boxEnvelope (blockSlope 125) m + boxEnvelope (blockSlope 125) (m + 1)
              + blockWindow m + blockWindow m + 13
            ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1)))) →
        max 1 (result1Threshold (1 / 18) (9 / 2)) ≤ a →
        4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 20 ≤ ((N - d - r : ℕ) : ℝ) →
        4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 8 ≤ ((N - d - r : ℕ) : ℝ) * (1 / 18) →
        (∀ j, 1 ≤ j → j ≤ N → |hf j| ≤ 10 * Real.log j) →
          ((tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω)
              (blockCutoff θ N) s₁ s₂ μ)
            (barrierEventPair
              (fun m ω => ∑ p ∈ primeBlockSub θ m,
                (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
                  localLog (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))) N
              (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
              (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
            ≤ Cst * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2 := by
  intro Ω' _ X μ hX θ σ τ a N r d s₁ s₂ hf hθ hr1 hrN hre₁ hre₂ hσtop hτ0 hτ1 hτeq hTshle
    henvc ha hbig hbig2 hhf
  have ha0 : (0 : ℝ) ≤ a := le_trans (le_trans zero_le_one (le_max_left _ _)) ha
  have hσm : ∀ m, m ≤ N - d → |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 :=
    hsigma_of_top hσtop
  have hm3 : (3 : ℝ) ≤ ((0 : ℕ) : ℝ) + θ := by
    push_cast
    linarith
  haveI hP : IsProbabilityMeasure (tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω)
      (blockCutoff θ N) s₁ s₂ μ) :=
    hX.isProbabilityMeasure_tiltedMeasure₂ (blockCutoff θ N)
      (re_pos_of_block hm3 hre₁ (hσm 0 (by omega)))
      (re_pos_of_block hm3 hre₂ (hσm 0 (by omega)))
  have hsub := barrierEventPair_subset_shiftLevel (a := a)
    (Z := fun m ω => (∑ p ∈ primeBlockSub θ m,
      (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
        localLog (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))))
    hr1 (by omega : r ≤ N) hhf
  have hsub' := le_trans hsub (barrierEventPair_subset_of_le (by omega : N - d - r ≤ N - r))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub')) ?_
  exact hprop7 Ω' X μ hX θ σ τ (shiftLevel a r hf) N r (N - d - r) s₁ s₂
    (fun m => 10 * Real.log m) hθ (by omega) hre₁ hre₂
    (by rw [show r + (N - d - r) = N - d from by omega]; exact hσtop)
    hτ0 hτ1 hτeq hTshle henvc
    (le_trans ha (le_shiftLevel ha0 r hf)) (by omega) hbig hbig2
    (fun j hj1 _ => by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 10 * Real.log j)])

theorem exists_measure_barrierEventPair_harper_le :
    ∃ Cst Tsh : ℝ, 0 < Cst ∧ 0 < Tsh ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
        IsSteinhausPrimeValues X μ →
        ∀ (θ σ τ a : ℝ) (N r d : ℕ) (s₁ s₂ : ℂ) (hf : ℕ → ℝ),
          (125 : ℝ) ≤ θ → 1 ≤ r → r + d + 4 ≤ N →
          s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
          |σ| * Real.log (blockScale θ (N - d + 1)) ≤ 1 →
          0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → Tsh ≤ τ * Real.exp ((r : ℝ) + θ) →
          (∀ m, m < N - d - r →
            boxEnvelope (blockSlope 125) m + boxEnvelope (blockSlope 125) (m + 1)
                + blockWindow m + blockWindow m + 13
              ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1)))) →
          max 1 (result1Threshold (1 / 18) (9 / 2)) ≤ a →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 20 ≤ ((N - d - r : ℕ) : ℝ) →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 8 ≤ ((N - d - r : ℕ) : ℝ) * (1 / 18) →
          (∀ j, 1 ≤ j → j ≤ N → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω)
                (blockCutoff θ N) s₁ s₂ μ)
              (barrierEventPair
                (fun m ω => ∑ p ∈ primeBlockSub θ m,
                  (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
                    localLog (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))) N
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
              ≤ Cst * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2 := by
  obtain ⟨Cst, Tsh, hCst, hTsh, hprop7⟩ := exists_proposition7_upper_steinhaus
  exact ⟨Cst, Tsh, hCst, hTsh,
    le_measure_barrierEventPair_harper_of_prop7 hprop7⟩

theorem integral_inv_mul_log_two_div_sq_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ t in ε..1, 1 / (t * Real.log (2 / t) ^ 2)) ≤ 1 / Real.log 2 := by
  have huIcc : Set.uIcc ε 1 = Set.Icc ε 1 := Set.uIcc_of_le hε1
  
  have hlogpos : ∀ t ∈ Set.Icc ε 1, 0 < Real.log (2 / t) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hε0 ht.1
    have h2t : (1 : ℝ) < 2 / t := by
      rw [lt_div_iff₀ ht0]
      linarith [ht.2]
    exact Real.log_pos h2t
  have hderiv : ∀ t ∈ Set.uIcc ε 1,
      HasDerivAt (fun x : ℝ => (Real.log (2 / x))⁻¹) (1 / (t * Real.log (2 / t) ^ 2)) t := by
    intro t ht
    rw [huIcc] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hε0 ht.1
    have htne : t ≠ 0 := ne_of_gt ht0
    have hL := hlogpos t ht
    
    have h1 : HasDerivAt (fun x : ℝ => 2 / x) (-(2 / t ^ 2)) t := by
      have h := (hasDerivAt_inv htne).const_mul (2 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_div_assoc] using h
    
    have h2 : HasDerivAt (fun x : ℝ => Real.log (2 / x)) (-(1 / t)) t := by
      have hne : (2 : ℝ) / t ≠ 0 := by positivity
      have h := (Real.hasDerivAt_log hne).comp t h1
      refine h.congr_deriv ?_
      field_simp
    
    have h3 := h2.inv (ne_of_gt hL)
    refine h3.congr_deriv ?_
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log (2 / t) ^ 2)) (Set.uIcc ε 1) := by
    rw [huIcc]
    have hne : ∀ t ∈ Set.Icc ε 1, (2 : ℝ) / t ≠ 0 := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hε0 ht.1
      positivity
    have hdiv : ContinuousOn (fun t : ℝ => (2 : ℝ) / t) (Set.Icc ε 1) :=
      continuousOn_const.div continuousOn_id
        (fun t ht => ne_of_gt (lt_of_lt_of_le hε0 ht.1))
    have hlog : ContinuousOn (fun t : ℝ => Real.log (2 / t)) (Set.Icc ε 1) :=
      Real.continuousOn_log.comp hdiv (fun t ht => hne t ht)
    refine ContinuousOn.div continuousOn_const (continuousOn_id.mul (hlog.pow 2)) ?_
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hε0 ht.1
    have hL := hlogpos t ht
    exact mul_ne_zero ht0.ne' (pow_ne_zero 2 hL.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1 : Real.log (2 / 1) = Real.log 2 := by norm_num
  have hLpos : 0 < Real.log (2 / ε) := hlogpos ε ⟨le_rfl, hε1⟩
  rw [h1]
  have hinvpos : (0 : ℝ) < (Real.log (2 / ε))⁻¹ := inv_pos.2 hLpos
  rw [one_div]
  linarith

theorem setIntegral_sub_le_of_subset {G : ℝ → ℝ} (hG0 : ∀ v, 0 ≤ G v)
    {T : Set ℝ} (hTsub : T ⊆ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (hint : IntegrableOn (fun v => G |v|) (Set.Icc (-2 : ℝ) 2)) :
    (∫ u in T, G |t - u|) ≤ ∫ v in Set.Icc (-2 : ℝ) 2, G |v| := by
  have hemb : MeasurableEmbedding (fun v : ℝ => t - v) := measurableEmbedding_subLeft t
  have hmp : MeasurePreserving (fun v : ℝ => t - v) volume volume :=
    volume.measurePreserving_sub_left t
  have h := hmp.setIntegral_preimage_emb hemb (fun u => G |t - u|) T
  simp only [show ∀ v : ℝ, t - (t - v) = v from fun v => by ring] at h
  rw [← h]
  refine setIntegral_mono_set hint (Filter.Eventually.of_forall fun v => hG0 _) ?_
  refine Filter.Eventually.of_forall ?_
  intro v hv
  obtain ⟨h1, h2⟩ := hTsub hv
  obtain ⟨h3, h4⟩ := ht
  exact ⟨by linarith, by linarith⟩

@[simp] lemma im_shiftLine (σ t : ℝ) : (shiftLine σ t).im = t := by
  simp [shiftLine]

lemma barrierEvent_inter_eq_barrierEventPair {Ω' : Type*} {Y : ℕ → Ω' → ℂ} {θ : ℝ} {N : ℕ}
    {s₁ s₂ : ℂ} {u₁ v₁ u₂ v₂ : ℕ → ℝ} :
    barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
          localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y (p : ℕ) ω)) N u₁ v₁
        ∩ barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
          localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y (p : ℕ) ω)) N u₂ v₂
      = barrierEventPair (fun m ω => ∑ p ∈ primeBlockSub θ m,
          (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y (p : ℕ) ω),
            localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y (p : ℕ) ω))) N u₁ v₁ u₂ v₂ := by
  have hpair : ∀ (m : ℕ) (ω : Ω'), (∑ p ∈ primeBlockSub θ m,
      (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y (p : ℕ) ω),
        localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y (p : ℕ) ω)))
      = ((∑ p ∈ primeBlockSub θ m, localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y (p : ℕ) ω)),
          ∑ p ∈ primeBlockSub θ m, localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y (p : ℕ) ω)) :=
    fun m ω => congrFun (sum_pair_eq (fun p ω =>
      (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y (p : ℕ) ω),
        localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y (p : ℕ) ω))) (primeBlockSub θ m)) ω
  rw [barrierEventPair]
  congr 1
  · congr 1
    funext m ω
    rw [hpair m ω]
  · congr 1
    funext m ω
    rw [hpair m ω]

lemma shiftLevel_mul_le {T a : ℝ} (hT : 1 ≤ T) (r : ℕ) (hf : ℕ → ℝ) :
    shiftLevel (T * a) r hf ≤ T * shiftLevel a r hf := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hB := (blockSlope_pos 125).le
  have hlog : (0 : ℝ) ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hc : (0 : ℝ) ≤ (r : ℝ) + blockSlope 125 * r + |hf r| + 10 * Real.log (1 + r) := by
    linarith [mul_nonneg hB hr0, abs_nonneg (hf r)]
  rw [shiftLevel, shiftLevel]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T - 1) hc]

lemma barrierEventPair_mono {Ω'' : Type*} {Z : ℕ → Ω'' → ℝ × ℝ} {n : ℕ}
    {u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂' : ℕ → ℝ}
    (hu₁ : ∀ j, 1 ≤ j → j ≤ n → u₁ j ≤ u₁' j) (hv₁ : ∀ j, 1 ≤ j → j ≤ n → v₁' j ≤ v₁ j)
    (hu₂ : ∀ j, 1 ≤ j → j ≤ n → u₂ j ≤ u₂' j) (hv₂ : ∀ j, 1 ≤ j → j ≤ n → v₂' j ≤ v₂ j) :
    barrierEventPair Z n u₁' v₁' u₂' v₂' ⊆ barrierEventPair Z n u₁ v₁ u₂ v₂ :=
  Set.inter_subset_inter (barrierEvent_mono hu₁ hv₁) (barrierEvent_mono hu₂ hv₂)

noncomputable def pairLevelFloor : ℝ := max 1 (result1Threshold (1 / 18) (9 / 2))

theorem le_measure_barrierEventPair_harper_one_of_pair.{u} {Cst Tsh : ℝ} (hCst : 0 < Cst)
    (hbound :
            ∀ (Ω' : Type u) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
        IsSteinhausPrimeValues X μ →
        ∀ (θ σ τ a : ℝ) (N r d : ℕ) (s₁ s₂ : ℂ) (hf : ℕ → ℝ),
          (125 : ℝ) ≤ θ → 1 ≤ r → r + d + 4 ≤ N →
          s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
          |σ| * Real.log (blockScale θ (N - d + 1)) ≤ 1 →
          0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → Tsh ≤ τ * Real.exp ((r : ℝ) + θ) →
          (∀ m, m < N - d - r →
            boxEnvelope (blockSlope 125) m + boxEnvelope (blockSlope 125) (m + 1)
                + blockWindow m + blockWindow m + 13
              ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1)))) →
          max 1 (result1Threshold (1 / 18) (9 / 2)) ≤ a →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 20 ≤ ((N - d - r : ℕ) : ℝ) →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 8 ≤ ((N - d - r : ℕ) : ℝ) * (1 / 18) →
          (∀ j, 1 ≤ j → j ≤ N → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω)
                (blockCutoff θ N) s₁ s₂ μ)
              (barrierEventPair
                (fun m ω => ∑ p ∈ primeBlockSub θ m,
                  (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
                    localLog (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))) N
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
              ≤ Cst * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2) :
          ∀ (Ω' : Type u) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
      IsSteinhausPrimeValues X μ →
      ∀ (θ σ τ a : ℝ) (N r d : ℕ) (s₁ s₂ : ℂ) (hf : ℕ → ℝ),
        (125 : ℝ) ≤ θ → 1 ≤ r → r + d + 4 ≤ N →
        s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
        |σ| * Real.log (blockScale θ (N - d + 1)) ≤ 1 →
        0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → Tsh ≤ τ * Real.exp ((r : ℝ) + θ) →
        (∀ m, m < N - d - r →
          boxEnvelope (blockSlope 125) m + boxEnvelope (blockSlope 125) (m + 1)
              + blockWindow m + blockWindow m + 13
            ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1)))) →
        (1 : ℝ) ≤ a →
        4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 20 ≤ ((N - d - r : ℕ) : ℝ) →
        4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 8 ≤ ((N - d - r : ℕ) : ℝ) * (1 / 18) →
        (∀ j, 1 ≤ j → j ≤ N → |hf j| ≤ 10 * Real.log j) →
          ((tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω)
              (blockCutoff θ N) s₁ s₂ μ)
            (barrierEventPair
              (fun m ω => ∑ p ∈ primeBlockSub θ m,
                (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
                  localLog (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))) N
              (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
              (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
            ≤ Cst * pairLevelFloor ^ 2
                * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2 := by
  set T : ℝ := pairLevelFloor with hTdef
  have hT1 : (1 : ℝ) ≤ T := le_max_left _ _
  intro Ω' _ X μ hX θ σ τ a N r d s₁ s₂ hf hθ hr1 hrN hre₁ hre₂ hσtop hτ0 hτ1 hτeq hTshle
    henvc ha hbig hbig2 hhf
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hTa : T ≤ T * a := by nlinarith
  have haTa : a ≤ T * a := le_mul_of_one_le_left ha0 hT1
  have hkey := hbound Ω' X μ hX θ σ τ (T * a) N r d s₁ s₂ hf hθ hr1 hrN hre₁ hre₂ hσtop hτ0
    hτ1 hτeq hTshle henvc hTa hbig hbig2 hhf
  
  have hσsm : |σ| ≤ 1 / 4 := by
    have hlog : (4 : ℝ) ≤ Real.log (blockScale θ (N - d + 1)) := by
      rw [log_blockScale]
      have h1 : (0 : ℝ) ≤ ((N - d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [Real.add_one_le_exp (((N - d + 1 : ℕ) : ℝ) + θ)]
    nlinarith [abs_nonneg σ, hσtop]
  have hs₁ : (0 : ℝ) < s₁.re := by rw [hre₁]; linarith [neg_abs_le σ, hσsm]
  have hs₂ : (0 : ℝ) < s₂.re := by rw [hre₂]; linarith [neg_abs_le σ, hσsm]
  have hPM := hX.isProbabilityMeasure_tiltedMeasure₂ (blockCutoff θ N) hs₁ hs₂
  
  have hsub := barrierEventPair_mono
    (Z := fun m ω => ∑ p ∈ primeBlockSub θ m,
      (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
        localLog (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))) (n := N)
    (u₁ := fun j => -(T * a) - blockSlope 125 * j) (v₁ := fun j => T * a + j + hf j)
    (u₂ := fun j => -(T * a) - blockSlope 125 * j) (v₂ := fun j => T * a + j + hf j)
    (u₁' := fun j => -a - blockSlope 125 * j) (v₁' := fun j => a + j + hf j)
    (u₂' := fun j => -a - blockSlope 125 * j) (v₂' := fun j => a + j + hf j)
    (fun j _ _ => by linarith) (fun j _ _ => by linarith)
    (fun j _ _ => by linarith) (fun j _ _ => by linarith)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
    (le_trans hkey ?_)
  
  have hsn : (0 : ℝ) ≤ Real.sqrt ((N - d - r : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hS0 : (0 : ℝ) ≤ shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ) :=
    div_nonneg (le_trans ha0 (le_shiftLevel ha0 r hf)) hsn
  have hlev : shiftLevel (T * a) r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)
      ≤ T * (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (shiftLevel_mul_le hT1 r hf) hsn
  have hmin : min 1 (shiftLevel (T * a) r hf / Real.sqrt ((N - d - r : ℕ) : ℝ))
      ≤ T * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) :=
    le_trans (min_le_min le_rfl hlev) (min_one_mul_le hT1)
  have hTa0 : (0 : ℝ) ≤ T * a := mul_nonneg (by linarith) ha0
  have hmin0 : (0 : ℝ) ≤ min 1 (shiftLevel (T * a) r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) :=
    le_min zero_le_one (div_nonneg (le_trans hTa0 (le_shiftLevel hTa0 r hf)) hsn)
  have hsq := pow_le_pow_left₀ hmin0 hmin 2
  rw [mul_pow] at hsq
  calc Cst * min 1 (shiftLevel (T * a) r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2
      ≤ Cst * (T ^ 2 * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hCst.le
    _ = Cst * T ^ 2 * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2 := by ring

theorem exists_measure_barrierEventPair_harper_one_le :
    ∃ Cst Tsh : ℝ, 0 < Cst ∧ 0 < Tsh ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
        IsSteinhausPrimeValues X μ →
        ∀ (θ σ τ a : ℝ) (N r d : ℕ) (s₁ s₂ : ℂ) (hf : ℕ → ℝ),
          (125 : ℝ) ≤ θ → 1 ≤ r → r + d + 4 ≤ N →
          s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
          |σ| * Real.log (blockScale θ (N - d + 1)) ≤ 1 →
          0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → Tsh ≤ τ * Real.exp ((r : ℝ) + θ) →
          (∀ m, m < N - d - r →
            boxEnvelope (blockSlope 125) m + boxEnvelope (blockSlope 125) (m + 1)
                + blockWindow m + blockWindow m + 13
              ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1)))) →
          (1 : ℝ) ≤ a →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 20 ≤ ((N - d - r : ℕ) : ℝ) →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 8 ≤ ((N - d - r : ℕ) : ℝ) * (1 / 18) →
          (∀ j, 1 ≤ j → j ≤ N → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω)
                (blockCutoff θ N) s₁ s₂ μ)
              (barrierEventPair
                (fun m ω => ∑ p ∈ primeBlockSub θ m,
                  (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
                    localLog (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))) N
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
              ≤ Cst * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2 := by
  obtain ⟨Cst, Tsh, hCst, hTsh, hbound⟩ := exists_measure_barrierEventPair_harper_le
  have hT1 : (1 : ℝ) ≤ pairLevelFloor := le_max_left _ _
  exact ⟨Cst * pairLevelFloor ^ 2, Tsh, by positivity, hTsh,
    le_measure_barrierEventPair_harper_one_of_pair hCst hbound⟩

theorem le_measure_barrier_inter_harper_of_pair.{u} {Cst Tsh : ℝ}
    (hbound :
            ∀ (Ω' : Type u) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
        IsSteinhausPrimeValues X μ →
        ∀ (θ σ τ a : ℝ) (N r d : ℕ) (s₁ s₂ : ℂ) (hf : ℕ → ℝ),
          (125 : ℝ) ≤ θ → 1 ≤ r → r + d + 4 ≤ N →
          s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
          |σ| * Real.log (blockScale θ (N - d + 1)) ≤ 1 →
          0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → Tsh ≤ τ * Real.exp ((r : ℝ) + θ) →
          (∀ m, m < N - d - r →
            boxEnvelope (blockSlope 125) m + boxEnvelope (blockSlope 125) (m + 1)
                + blockWindow m + blockWindow m + 13
              ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1)))) →
          (1 : ℝ) ≤ a →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 20 ≤ ((N - d - r : ℕ) : ℝ) →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 8 ≤ ((N - d - r : ℕ) : ℝ) * (1 / 18) →
          (∀ j, 1 ≤ j → j ≤ N → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω)
                (blockCutoff θ N) s₁ s₂ μ)
              (barrierEventPair
                (fun m ω => ∑ p ∈ primeBlockSub θ m,
                  (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
                    localLog (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))) N
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
              ≤ Cst * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2) :
          ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
      IsSteinhausPrimeValues Y ν →
      ∀ (θ σ a : ℝ) (N r d : ℕ) (t u : ℝ) (hf : ℕ → ℝ),
        (125 : ℝ) ≤ θ → 1 ≤ r → r + d + 4 ≤ N →
        |σ| * Real.log (blockScale θ (N - d + 1)) ≤ 1 →
        0 < |t - u| → |t - u| ≤ 1 → Tsh ≤ |t - u| * Real.exp ((r : ℝ) + θ) →
        (∀ m, m < N - d - r →
          boxEnvelope (blockSlope 125) m + boxEnvelope (blockSlope 125) (m + 1)
              + blockWindow m + blockWindow m + 13
            ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1)))) →
        (1 : ℝ) ≤ a →
        4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 20 ≤ ((N - d - r : ℕ) : ℝ) →
        4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 8 ≤ ((N - d - r : ℕ) : ℝ) * (1 / 18) →
        (∀ j, 1 ≤ j → j ≤ N → |hf j| ≤ 10 * Real.log j) →
          ((tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) (blockCutoff θ N)
              (shiftLine σ t) (shiftLine σ u) ν)
            (barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
                  localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω)) N
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
              ∩ barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
                  localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ u))) (Y (p : ℕ) ω)) N
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
            ≤ Cst * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2 := by
  intro Ω' _ Y ν hY θ σ a N r d t u hf hθ hr1 hrN hσtop hτ0 hτ1 hTshle henvc ha hbig hbig2 hhf
  rw [barrierEvent_inter_eq_barrierEventPair]
  exact hbound Ω' Y ν hY θ σ |t - u| a N r d (shiftLine σ t) (shiftLine σ u) hf hθ hr1 hrN
    (re_shiftLine σ t) (re_shiftLine σ u) hσtop hτ0 hτ1
    (by simp only [im_shiftLine]) hTshle henvc ha hbig hbig2 hhf

theorem exists_measure_barrier_inter_harper_le :
    ∃ Cst Tsh : ℝ, 0 < Cst ∧ 0 < Tsh ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (θ σ a : ℝ) (N r d : ℕ) (t u : ℝ) (hf : ℕ → ℝ),
          (125 : ℝ) ≤ θ → 1 ≤ r → r + d + 4 ≤ N →
          |σ| * Real.log (blockScale θ (N - d + 1)) ≤ 1 →
          0 < |t - u| → |t - u| ≤ 1 → Tsh ≤ |t - u| * Real.exp ((r : ℝ) + θ) →
          (∀ m, m < N - d - r →
            boxEnvelope (blockSlope 125) m + boxEnvelope (blockSlope 125) (m + 1)
                + blockWindow m + blockWindow m + 13
              ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1)))) →
          (1 : ℝ) ≤ a →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 20 ≤ ((N - d - r : ℕ) : ℝ) →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 8 ≤ ((N - d - r : ℕ) : ℝ) * (1 / 18) →
          (∀ j, 1 ≤ j → j ≤ N → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) (blockCutoff θ N)
                (shiftLine σ t) (shiftLine σ u) ν)
              (barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω)) N
                  (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
                ∩ barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ u))) (Y (p : ℕ) ω)) N
                  (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
              ≤ Cst * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2 := by
  obtain ⟨Cst, Tsh, hCst, hTsh, hbound⟩ := exists_measure_barrierEventPair_harper_one_le
  exact ⟨Cst, Tsh, hCst, hTsh, le_measure_barrier_inter_harper_of_pair hbound⟩

theorem setIntegral_le_of_le_const {F : ℝ → ℝ} {C : ℝ} {T : Set ℝ}
    (hT : MeasurableSet T) (hTfin : volume T ≠ ⊤) (hint : IntegrableOn F T)
    (hF : ∀ t ∈ T, F t ≤ C) :
    (∫ t in T, F t) ≤ (volume T).toReal * C := by
  have hconst : IntegrableOn (fun _ : ℝ => C) T :=
    integrableOn_const hTfin
  calc (∫ t in T, F t) ≤ ∫ _t in T, C := setIntegral_mono_on hint hconst hT hF
    _ = (volume T).toReal • C := setIntegral_const C
    _ = (volume T).toReal * C := smul_eq_mul _ _

theorem min_one_div_sqrt_sq_le {Λ a τ K q m c : ℝ} {n : ℕ}
    (hΛ : 1 ≤ Λ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hK : 0 ≤ K)
    (hn1 : 1 ≤ n) (hm0 : 0 ≤ m) (hmΛ : m ≤ Real.sqrt Λ) (hmq : m * (1 - q) ≤ 1)
    (ha0 : 0 ≤ a) (ha : a ≤ 2 * m + K * Real.log (2 / τ)) (hc : 0 < c)
    (hn : Λ ≤ c * (n : ℝ)) :
    min 1 (a / Real.sqrt n) ^ 2
      ≤ c * (4 / Real.log 2 + 2 * K) ^ 2 * Real.log (2 / τ) ^ 2
        / (1 + (1 - q) * Real.sqrt Λ) ^ 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2 / τ) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hτ0]
    linarith
  have hL0 : (0 : ℝ) < Real.log (2 / τ) := lt_of_lt_of_le hlog2 hL
  have hsΛ : 1 ≤ Real.sqrt Λ := by
    rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
    exact Real.sqrt_le_sqrt hΛ
  have hsΛ0 : (0 : ℝ) < Real.sqrt Λ := by linarith
  have hq' : (0 : ℝ) ≤ 1 - q := by linarith
  have hW0 : (0 : ℝ) < 1 + (1 - q) * Real.sqrt Λ := by nlinarith [hsΛ0, hq']
  have hW : 1 + (1 - q) * Real.sqrt Λ ≤ 2 * Real.sqrt Λ := by nlinarith [hsΛ, hq0, hq']
  have hmW : m * (1 + (1 - q) * Real.sqrt Λ) ≤ 2 * Real.sqrt Λ := by
    nlinarith [hmΛ, hmq, hsΛ0, hm0]
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hsn0 : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hs3 : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.2 hc
  have hs3sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hsn : Real.sqrt Λ ≤ Real.sqrt c * Real.sqrt n := by
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt hn
  set A : ℝ := 4 / Real.log 2 + 2 * K with hAdef
  have hA0 : (0 : ℝ) < A := by
    rw [hAdef]
    positivity
  have hkey : a / Real.sqrt n ≤ Real.sqrt c * A * Real.log (2 / τ)
      / (1 + (1 - q) * Real.sqrt Λ) := by
    rw [div_le_div_iff₀ hsn0 hW0]
    have h1 : a * (1 + (1 - q) * Real.sqrt Λ)
        ≤ (2 * m + K * Real.log (2 / τ)) * (1 + (1 - q) * Real.sqrt Λ) :=
      mul_le_mul_of_nonneg_right ha hW0.le
    have hKL : (0 : ℝ) ≤ K * Real.log (2 / τ) := mul_nonneg hK hL0.le
    have h2a : K * Real.log (2 / τ) * (1 + (1 - q) * Real.sqrt Λ)
        ≤ K * Real.log (2 / τ) * (2 * Real.sqrt Λ) := mul_le_mul_of_nonneg_left hW hKL
    have h2 : (2 * m + K * Real.log (2 / τ)) * (1 + (1 - q) * Real.sqrt Λ)
        ≤ 4 * Real.sqrt Λ + K * Real.log (2 / τ) * (2 * Real.sqrt Λ) := by
      nlinarith [hmW, h2a]
    have hfour : (4 : ℝ) ≤ 4 / Real.log 2 * Real.log (2 / τ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      nlinarith [hL, hlog2]
    have h3 : 4 * Real.sqrt Λ + K * Real.log (2 / τ) * (2 * Real.sqrt Λ)
        ≤ A * Real.log (2 / τ) * Real.sqrt Λ := by
      rw [hAdef]
      nlinarith [hfour, hsΛ0, hKL]
    have h4 : A * Real.log (2 / τ) * Real.sqrt Λ
        ≤ A * Real.log (2 / τ) * (Real.sqrt c * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hsn (by positivity)
    calc a * (1 + (1 - q) * Real.sqrt Λ)
        ≤ A * Real.log (2 / τ) * (Real.sqrt c * Real.sqrt n) := by linarith
      _ = Real.sqrt c * A * Real.log (2 / τ) * Real.sqrt n := by ring
  have hmin : min 1 (a / Real.sqrt n) ≤ a / Real.sqrt n := min_le_right _ _
  have hmin0 : (0 : ℝ) ≤ min 1 (a / Real.sqrt n) := le_min zero_le_one (by positivity)
  have hsq : min 1 (a / Real.sqrt n) ^ 2
      ≤ (Real.sqrt c * A * Real.log (2 / τ) / (1 + (1 - q) * Real.sqrt Λ)) ^ 2 :=
    pow_le_pow_left₀ hmin0 (le_trans hmin hkey) 2
  refine hsq.trans (le_of_eq ?_)
  rw [div_pow, mul_pow, mul_pow, hs3sq]

lemma shiftLevel_le_of_le {a τ : ℝ} {r : ℕ} {hf : ℕ → ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hr : (r : ℝ) ≤ 2 * Real.log (2 / τ) + 1)
    (hhf : |hf r| ≤ 10 * Real.log r) :
    shiftLevel a r hf
      ≤ 2 * a + (42 + 2 * blockSlope 125
          + (31 + blockSlope 125) / Real.log 2) * Real.log (2 / τ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2 / τ) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hτ0]
    linarith
  have hL0 : (0 : ℝ) < Real.log (2 / τ) := lt_of_lt_of_le hlog2 hL
  have hB := (blockSlope_pos 125).le
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlogr : Real.log r ≤ (r : ℝ) := by
    rcases Nat.eq_zero_or_pos r with h | h
    · simp [h]
    · have h1 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast h
      linarith [Real.log_le_sub_one_of_pos h1]
  have hlog1r : Real.log (1 + r) ≤ 1 + (r : ℝ) := by
    have h1 : (0 : ℝ) < 1 + (r : ℝ) := by linarith
    linarith [Real.log_le_sub_one_of_pos h1]
  have hconst : (31 : ℝ) + blockSlope 125
      ≤ (31 + blockSlope 125) / Real.log 2 * Real.log (2 / τ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    nlinarith [hL, hlog2, hB]
  rw [shiftLevel]
  nlinarith [hr, hlogr, hlog1r, hconst, hB, hL0, abs_nonneg (hf r), hhf]

noncomputable def displayWindowConst (κ : ℝ) : ℝ :=
  42 + 2 * blockSlope 125 + (31 + blockSlope 125) / Real.log 2 + 2 * κ

lemma displayWindowConst_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ displayWindowConst κ := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hB := (blockSlope_pos 125).le
  rw [displayWindowConst]
  positivity

theorem le_measure_barrier_inter_display_of_harper.{u} {κ Cst Tsh : ℝ}
    (hκ : 0 ≤ κ) (hCst : 0 < Cst)
    (hbound :
            ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (θ σ a : ℝ) (N r d : ℕ) (t u : ℝ) (hf : ℕ → ℝ),
          (125 : ℝ) ≤ θ → 1 ≤ r → r + d + 4 ≤ N →
          |σ| * Real.log (blockScale θ (N - d + 1)) ≤ 1 →
          0 < |t - u| → |t - u| ≤ 1 → Tsh ≤ |t - u| * Real.exp ((r : ℝ) + θ) →
          (∀ m, m < N - d - r →
            boxEnvelope (blockSlope 125) m + boxEnvelope (blockSlope 125) (m + 1)
                + blockWindow m + blockWindow m + 13
              ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1)))) →
          (1 : ℝ) ≤ a →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 20 ≤ ((N - d - r : ℕ) : ℝ) →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 8 ≤ ((N - d - r : ℕ) : ℝ) * (1 / 18) →
          (∀ j, 1 ≤ j → j ≤ N → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) (blockCutoff θ N)
                (shiftLine σ t) (shiftLine σ u) ν)
              (barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω)) N
                  (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
                ∩ barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ u))) (Y (p : ℕ) ω)) N
                  (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
              ≤ Cst * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2) :
          ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
      IsSteinhausPrimeValues Y ν →
      ∀ (θ σ a Λ q m : ℝ) (N r d : ℕ) (t u : ℝ) (hf : ℕ → ℝ),
        (125 : ℝ) ≤ θ → 1 ≤ r → r + d + 4 ≤ N →
        |σ| * Real.log (blockScale θ (N - d + 1)) ≤ 1 →
        0 < |t - u| → |t - u| ≤ 1 → Tsh ≤ |t - u| * Real.exp ((r : ℝ) + θ) →
        (∀ mm, mm < N - d - r →
          boxEnvelope (blockSlope 125) mm + boxEnvelope (blockSlope 125) (mm + 1)
              + blockWindow mm + blockWindow mm + 13
            ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (mm + 1)))) →
        (1 : ℝ) ≤ a →
        4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 20 ≤ ((N - d - r : ℕ) : ℝ) →
        4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 8 ≤ ((N - d - r : ℕ) : ℝ) * (1 / 18) →
        (∀ j, 1 ≤ j → j ≤ N → |hf j| ≤ 10 * Real.log j) →
        1 ≤ Λ → 0 ≤ q → q ≤ 1 → 0 ≤ m → m ≤ Real.sqrt Λ → m * (1 - q) ≤ 1 →
        a ≤ m + κ * Real.log (2 / |t - u|) →
        (r : ℝ) ≤ 2 * Real.log (2 / |t - u|) + 1 → Λ ≤ 4 * ((N - d - r : ℕ) : ℝ) →
          ((tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) (blockCutoff θ N)
              (shiftLine σ t) (shiftLine σ u) ν)
            (barrierEvent (fun mm ω => ∑ p ∈ primeBlockSub θ mm,
                  localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω)) N
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
              ∩ barrierEvent (fun mm ω => ∑ p ∈ primeBlockSub θ mm,
                  localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ u))) (Y (p : ℕ) ω)) N
                (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
            ≤ Cst * (4 * (4 / Real.log 2 + 2 * displayWindowConst κ) ^ 2)
                * Real.log (2 / |t - u|) ^ 2 / (1 + (1 - q) * Real.sqrt Λ) ^ 2 := by
  rw [displayWindowConst]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hB := (blockSlope_pos 125).le
  set K : ℝ := 42 + 2 * blockSlope 125 + (31 + blockSlope 125) / Real.log 2 + 2 * κ
    with hKdef
  have hK0 : (0 : ℝ) ≤ K := by
    rw [hKdef]
    positivity
  intro Ω' _ Y ν hY θ σ a Λ q m N r d t u hf hθ hr1 hrN hσtop hτ0 hτ1 hTshle henvc ha
    hbig hbig2 hhf hΛ hq0 hq1 hm0 hmΛ hmq ham hr hn3
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hn1 : 1 ≤ N - d - r := by omega
  have hlev : shiftLevel a r hf ≤ 2 * m + K * Real.log (2 / |t - u|) := by
    have h := shiftLevel_le_of_le (a := a) (hf := hf) hτ0 hτ1 hr (hhf r hr1 (by omega))
    have hKL : K * Real.log (2 / |t - u|)
        = (42 + 2 * blockSlope 125 + (31 + blockSlope 125) / Real.log 2)
            * Real.log (2 / |t - u|) + 2 * (κ * Real.log (2 / |t - u|)) := by
      rw [hKdef]
      ring
    linarith [h, ham, hKL]
  have harith := min_one_div_sqrt_sq_le (Λ := Λ) (a := shiftLevel a r hf)
    (τ := |t - u|) (K := K) (q := q) (m := m) (n := N - d - r)
    hΛ hq0 hq1 hτ0 hτ1 hK0 hn1 hm0 hmΛ hmq
    (le_trans ha0 (le_shiftLevel ha0 r hf)) hlev (by norm_num) hn3
  refine le_trans (hbound Ω' Y ν hY θ σ a N r d t u hf hθ hr1 hrN hσtop hτ0 hτ1 hTshle
    henvc ha hbig hbig2 hhf) ?_
  calc Cst * min 1 (shiftLevel a r hf / Real.sqrt ((N - d - r : ℕ) : ℝ)) ^ 2
      ≤ Cst * (4 * (4 / Real.log 2 + 2 * K) ^ 2 * Real.log (2 / |t - u|) ^ 2
          / (1 + (1 - q) * Real.sqrt Λ) ^ 2) := mul_le_mul_of_nonneg_left harith hCst.le
    _ = Cst * (4 * (4 / Real.log 2 + 2 * K) ^ 2) * Real.log (2 / |t - u|) ^ 2
          / (1 + (1 - q) * Real.sqrt Λ) ^ 2 := by ring

theorem exists_measure_barrier_inter_display_le (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ Cst Tsh : ℝ, 0 < Cst ∧ 0 < Tsh ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (θ σ a Λ q m : ℝ) (N r d : ℕ) (t u : ℝ) (hf : ℕ → ℝ),
          (125 : ℝ) ≤ θ → 1 ≤ r → r + d + 4 ≤ N →
          |σ| * Real.log (blockScale θ (N - d + 1)) ≤ 1 →
          0 < |t - u| → |t - u| ≤ 1 → Tsh ≤ |t - u| * Real.exp ((r : ℝ) + θ) →
          (∀ mm, mm < N - d - r →
            boxEnvelope (blockSlope 125) mm + boxEnvelope (blockSlope 125) (mm + 1)
                + blockWindow mm + blockWindow mm + 13
              ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (mm + 1)))) →
          (1 : ℝ) ≤ a →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 20 ≤ ((N - d - r : ℕ) : ℝ) →
          4 * Real.log ((N - d - r : ℕ) : ℝ) ^ 8 ≤ ((N - d - r : ℕ) : ℝ) * (1 / 18) →
          (∀ j, 1 ≤ j → j ≤ N → |hf j| ≤ 10 * Real.log j) →
          1 ≤ Λ → 0 ≤ q → q ≤ 1 → 0 ≤ m → m ≤ Real.sqrt Λ → m * (1 - q) ≤ 1 →
          a ≤ m + κ * Real.log (2 / |t - u|) →
          (r : ℝ) ≤ 2 * Real.log (2 / |t - u|) + 1 → Λ ≤ 4 * ((N - d - r : ℕ) : ℝ) →
            ((tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) (blockCutoff θ N)
                (shiftLine σ t) (shiftLine σ u) ν)
              (barrierEvent (fun mm ω => ∑ p ∈ primeBlockSub θ mm,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω)) N
                  (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)
                ∩ barrierEvent (fun mm ω => ∑ p ∈ primeBlockSub θ mm,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ u))) (Y (p : ℕ) ω)) N
                  (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
              ≤ Cst * Real.log (2 / |t - u|) ^ 2 / (1 + (1 - q) * Real.sqrt Λ) ^ 2 := by
  obtain ⟨Cst, Tsh, hCst, hTsh, hbound⟩ := exists_measure_barrier_inter_harper_le
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : (0 : ℝ) ≤ displayWindowConst κ := displayWindowConst_nonneg hκ
  exact ⟨Cst * (4 * (4 / Real.log 2 + 2 * displayWindowConst κ) ^ 2), Tsh, by positivity, hTsh,
    le_measure_barrier_inter_display_of_harper hκ hCst hbound⟩

theorem integral_abs_inv_mul_log_sq_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ t in Set.Ioc ε 1 ∪ Set.Ico (-1 : ℝ) (-ε), 1 / (|t| * Real.log (2 / |t|) ^ 2))
      ≤ 2 / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hmeas₁ : MeasurableSet (Set.Ioc ε 1) := measurableSet_Ioc
  have hmeas₂ : MeasurableSet (Set.Ico (-1 : ℝ) (-ε)) := measurableSet_Ico
  
  have hcontOn : ∀ a b : ℝ, (∀ t ∈ Set.Icc a b, ε ≤ |t| ∧ |t| ≤ 1) →
      ContinuousOn (fun t : ℝ => 1 / (|t| * Real.log (2 / |t|) ^ 2)) (Set.Icc a b) := by
    intro a b hab
    have habs : ContinuousOn (fun t : ℝ => |t|) (Set.Icc a b) := continuous_abs.continuousOn
    have hpos : ∀ t ∈ Set.Icc a b, (0 : ℝ) < |t| :=
      fun t ht => lt_of_lt_of_le hε0 (hab t ht).1
    have hdiv : ContinuousOn (fun t : ℝ => (2 : ℝ) / |t|) (Set.Icc a b) :=
      continuousOn_const.div habs (fun t ht => ne_of_gt (hpos t ht))
    have hne : ∀ t ∈ Set.Icc a b, (2 : ℝ) / |t| ≠ 0 := by
      intro t ht
      have := hpos t ht
      positivity
    have hlog : ContinuousOn (fun t : ℝ => Real.log (2 / |t|)) (Set.Icc a b) :=
      Real.continuousOn_log.comp hdiv (fun t ht => hne t ht)
    refine ContinuousOn.div continuousOn_const (habs.mul (hlog.pow 2)) ?_
    intro t ht
    have h1 := hpos t ht
    have h2 : (1 : ℝ) < 2 / |t| := by
      rw [lt_div_iff₀ h1]
      linarith [(hab t ht).2]
    have hL := Real.log_pos h2
    exact mul_ne_zero h1.ne' (pow_ne_zero 2 hL.ne')
  have hint₁ : IntegrableOn (fun t : ℝ => 1 / (|t| * Real.log (2 / |t|) ^ 2))
      (Set.Ioc ε 1) := by
    refine IntegrableOn.mono_set ((hcontOn ε 1 ?_).integrableOn_Icc) Set.Ioc_subset_Icc_self
    intro t ht
    rw [abs_of_pos (lt_of_lt_of_le hε0 ht.1)]
    exact ⟨ht.1, ht.2⟩
  have hint₂ : IntegrableOn (fun t : ℝ => 1 / (|t| * Real.log (2 / |t|) ^ 2))
      (Set.Ico (-1 : ℝ) (-ε)) := by
    refine IntegrableOn.mono_set ((hcontOn (-1) (-ε) ?_).integrableOn_Icc) Set.Ico_subset_Icc_self
    intro t ht
    rw [abs_of_nonpos (by linarith [ht.2] : t ≤ 0)]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  
  have hpos : (∫ t in Set.Ioc ε 1, 1 / (|t| * Real.log (2 / |t|) ^ 2)) ≤ 1 / Real.log 2 := by
    have hcongr : (∫ t in Set.Ioc ε 1, 1 / (|t| * Real.log (2 / |t|) ^ 2))
        = ∫ t in Set.Ioc ε 1, 1 / (t * Real.log (2 / t) ^ 2) := by
      refine setIntegral_congr_fun hmeas₁ fun t ht => ?_
      rw [abs_of_pos (hε0.trans ht.1)]
    rw [hcongr, ← intervalIntegral.integral_of_le hε1]
    exact integral_inv_mul_log_two_div_sq_le hε0 hε1
  
  have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ico (-1 : ℝ) (-ε) = Set.Ioc ε 1 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hneg : (∫ t in Set.Ico (-1 : ℝ) (-ε), 1 / (|t| * Real.log (2 / |t|) ^ 2))
      ≤ 1 / Real.log 2 := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      measurableEmbedding_neg (fun t => 1 / (|t| * Real.log (2 / |t|) ^ 2))
      (Set.Ico (-1 : ℝ) (-ε))
    simp only [abs_neg, hpre] at h
    rw [← h]
    exact hpos
  have hdisj : Disjoint (Set.Ioc ε 1) (Set.Ico (-1 : ℝ) (-ε)) := by
    rw [Set.disjoint_left]
    rintro t ⟨ht1, _⟩ ⟨_, ht4⟩
    linarith
  rw [setIntegral_union hdisj hmeas₂ hint₁ hint₂]
  exact le_trans (add_le_add hpos hneg) (le_of_eq (by ring))

theorem measure_tilted_preimage_eq_of_indep {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] {ν : Measure Ω} [IsProbabilityMeasure ν] {u : Ω → β} {v : Ω → γ}
    (huv : IndepFun u v ν) (hu : Measurable u) (hv : Measurable v) {B : Set β}
    (hB : MeasurableSet B) {h : γ → ℝ} (hh : Measurable h)
    (hint : Integrable (fun ω => Real.exp (h (v ω))) ν) :
    ν.tilted (fun ω => h (v ω)) (u ⁻¹' B) = ν (u ⁻¹' B) := by
  have hS : MeasurableSet (u ⁻¹' B) := hu hB
  have hZ : (0 : ℝ) < ∫ ω, Real.exp (h (v ω)) ∂ν := integral_exp_pos hint
  have hEm : Measurable (fun ω => Real.exp (h (v ω))) := Real.measurable_exp.comp (hh.comp hv)
  
  have hind : (u ⁻¹' B).indicator (fun _ => (1 : ℝ))
      = (fun b => B.indicator (fun _ => (1 : ℝ)) b) ∘ u := by
    funext ω
    by_cases hb : u ω ∈ B
    · rw [Set.indicator_of_mem (by exact hb : ω ∈ u ⁻¹' B)]
      simp [Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem (by exact hb : ω ∉ u ⁻¹' B)]
      simp [Set.indicator_of_notMem hb]
  have hindep : IndepFun ((u ⁻¹' B).indicator (fun _ => (1 : ℝ)))
      (fun ω => Real.exp (h (v ω))) ν := by
    rw [hind, show (fun ω => Real.exp (h (v ω))) = (fun c => Real.exp (h c)) ∘ v from rfl]
    exact huv.comp (measurable_const.indicator hB) (Real.measurable_exp.comp hh)
  have hprod : ∫ ω, ((u ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω) * Real.exp (h (v ω)) ∂ν
      = (∫ ω, (u ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂ν) * ∫ ω, Real.exp (h (v ω)) ∂ν :=
    hindep.integral_mul_eq_mul_integral
      (measurable_const.indicator hS).aestronglyMeasurable hEm.aestronglyMeasurable
  have hsplit : ∀ ω, (u ⁻¹' B).indicator (fun ω => Real.exp (h (v ω))) ω
      = (u ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω * Real.exp (h (v ω)) := by
    intro ω
    by_cases hb : ω ∈ u ⁻¹' B
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, one_mul]
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, zero_mul]
  have hsetint : (∫ ω in u ⁻¹' B, Real.exp (h (v ω)) ∂ν)
      = ν.real (u ⁻¹' B) * ∫ ω, Real.exp (h (v ω)) ∂ν := by
    rw [← integral_indicator hS]
    simp only [hsplit]
    rw [hprod, integral_indicator_const _ hS, smul_eq_mul, mul_one]
  rw [tilted_apply_eq_ofReal_integral' _ hS, integral_div, hsetint,
    mul_div_assoc, div_self hZ.ne', mul_one]
  exact ENNReal.ofReal_toReal (measure_ne_top ν _)

theorem measure_tilted_preimage_eq_of_indep' {β : Type*} [MeasurableSpace β]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {u : Ω → β} {g : Ω → ℝ}
    (hug : IndepFun u g ν) (hu : Measurable u) (hg : Measurable g)
    {B : Set β} (hB : MeasurableSet B) (hint : Integrable (fun ω => Real.exp (g ω)) ν) :
    ν.tilted g (u ⁻¹' B) = ν (u ⁻¹' B) :=
  measure_tilted_preimage_eq_of_indep (v := g) (h := id) hug hu hg hB measurable_id hint

lemma integrable_exp_sum_localTilt₂ {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (S : Finset Nat.Primes) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) (ν : Measure Ω) [IsFiniteMeasure ν] (hν : ν ≪ μ) :
    Integrable (fun ω => Real.exp (∑ p ∈ S, localTilt₂ s₁ s₂ p (X (p : ℕ) ω))) ν := by
  classical
  haveI := hX.isProbabilityMeasure
  
  have hae : ∀ p : Nat.Primes, ∀ᵐ ω ∂ν, ‖X (p : ℕ) ω‖ = 1 := by
    intro p
    refine hν.ae_le ?_
    refine ((hX.hasLaw (p : ℕ) p.2).ae_iff ?_).2 norm_eq_one_steinhausLaw
    exact measurableSet_setOf.1 (measurableSet_eq_fun measurable_norm measurable_const)
  have haeS : ∀ᵐ ω ∂ν, ∀ p ∈ S, ‖X (p : ℕ) ω‖ = 1 :=
    (ae_ball_iff S.countable_toSet).2 fun p _ => hae p
  set C : ℝ := ∏ p ∈ S, ((1 - ‖((p : ℕ) : ℂ) ^ (-s₁)‖)⁻¹ ^ 2
    * (1 - ‖((p : ℕ) : ℂ) ^ (-s₂)‖)⁻¹ ^ 2) with hCdef
  refine (memLp_top_of_bound ?_ C ?_).integrable le_top
  · refine Measurable.aestronglyMeasurable (Real.measurable_exp.comp ?_)
    exact Finset.measurable_sum _ fun p _ =>
      (measurable_localTilt₂ s₁ s₂ p).comp (hX.measurable (p : ℕ) p.2)
  · filter_upwards [haeS] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_sum, hCdef]
    refine Finset.prod_le_prod₀ (fun p _ => (Real.exp_nonneg _)) fun p hp => ?_
    have hw₁ : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ < 1 := norm_prime_cpow_neg_lt_one p.2 hs₁
    have hw₂ : ‖((p : ℕ) : ℂ) ^ (-s₂)‖ < 1 := norm_prime_cpow_neg_lt_one p.2 hs₂
    rw [localTilt₂_apply, Real.exp_add]
    exact mul_le_mul (exp_two_localLog_le (hω p hp) hw₁) (exp_two_localLog_le (hω p hp) hw₂)
      (Real.exp_nonneg _) (by positivity)

theorem tilted_sum_localTilt₂_eq_tilted_sdiff {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) {S S₁ : Finset Nat.Primes} (hS : S₁ ⊆ S)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    μ.tilted (fun ω => ∑ p ∈ S, localTilt₂ s₁ s₂ p (X (p : ℕ) ω))
      = (μ.tilted (fun ω => ∑ p ∈ S₁, localTilt₂ s₁ s₂ p (X (p : ℕ) ω))).tilted
          (fun ω => ∑ p ∈ S \ S₁, localTilt₂ s₁ s₂ p (X (p : ℕ) ω)) := by
  classical
  haveI := hX.isProbabilityMeasure
  rw [tilted_tilted (integrable_exp_sum_localTilt₂ hX S₁ hs₁ hs₂ μ
    (Measure.AbsolutelyContinuous.refl μ))]
  congr 1
  funext ω
  simp only [Pi.add_apply]
  rw [← Finset.sum_sdiff hS]
  exact add_comm _ _

theorem measure_tilted_sum_localTilt₂_congr {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) {S S₁ : Finset Nat.Primes} (hS : S₁ ⊆ S)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {β : Type*} [MeasurableSpace β]
    {u : Ω → β} (hu : Measurable u) {B : Set β} (hB : MeasurableSet B)
    (hindep : IndepFun u (fun ω => ∑ p ∈ S \ S₁, localTilt₂ s₁ s₂ p (X (p : ℕ) ω))
      (μ.tilted (fun ω => ∑ p ∈ S₁, localTilt₂ s₁ s₂ p (X (p : ℕ) ω)))) :
    μ.tilted (fun ω => ∑ p ∈ S, localTilt₂ s₁ s₂ p (X (p : ℕ) ω)) (u ⁻¹' B)
      = μ.tilted (fun ω => ∑ p ∈ S₁, localTilt₂ s₁ s₂ p (X (p : ℕ) ω)) (u ⁻¹' B) := by
  classical
  haveI := hX.isProbabilityMeasure
  haveI : IsProbabilityMeasure
      (μ.tilted (fun ω => ∑ p ∈ S₁, localTilt₂ s₁ s₂ p (X (p : ℕ) ω))) :=
    isProbabilityMeasure_tilted (integrable_exp_sum_localTilt₂ hX S₁ hs₁ hs₂ μ
      (Measure.AbsolutelyContinuous.refl μ))
  have hvm : Measurable (fun ω => ∑ p ∈ S \ S₁, localTilt₂ s₁ s₂ p (X (p : ℕ) ω)) :=
    Finset.measurable_sum _ fun p _ =>
      (measurable_localTilt₂ s₁ s₂ p).comp (hX.measurable (p : ℕ) p.2)
  rw [tilted_sum_localTilt₂_eq_tilted_sdiff hX hS hs₁ hs₂]
  exact measure_tilted_preimage_eq_of_indep' hindep hu hvm hB
    (integrable_exp_sum_localTilt₂ hX (S \ S₁) hs₁ hs₂ _
      (tilted_absolutelyContinuous μ _))

theorem indepFun_of_disjoint_groups {ι E : Type*} [MeasurableSpace E] {ν : Measure Ω}
    {Z : ι → Ω → E} (hZ : iIndepFun Z ν) (hZm : ∀ m, Measurable (Z m))
    {S T : Finset ι} (hST : Disjoint S T) {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {φ : (S → E) → β} {ψ : (T → E) → γ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun ω => φ fun m : S => Z (m : ι) ω)
      (fun ω => ψ fun m : T => Z (m : ι) ω) ν :=
  (hZ.indepFun_finset S T hST hZm).comp hφ hψ

def barrierSet (n : ℕ) (u₁ v₁ u₂ v₂ : ℕ → ℝ) : Set (ℕ → ℝ × ℝ) :=
  {w | ∀ j, 1 ≤ j → j ≤ n →
    (∑ m ∈ Finset.range j, (w m).1) ∈ Set.Icc (u₁ j) (v₁ j) ∧
      (∑ m ∈ Finset.range j, (w m).2) ∈ Set.Icc (u₂ j) (v₂ j)}

lemma measurableSet_barrierSet (n : ℕ) (u₁ v₁ u₂ v₂ : ℕ → ℝ) :
    MeasurableSet (barrierSet n u₁ v₁ u₂ v₂) := by
  have hrw : barrierSet n u₁ v₁ u₂ v₂ = ⋂ j ∈ Set.Icc 1 n,
      ((fun w : ℕ → ℝ × ℝ => ∑ m ∈ Finset.range j, (w m).1) ⁻¹' Set.Icc (u₁ j) (v₁ j)
        ∩ (fun w : ℕ → ℝ × ℝ => ∑ m ∈ Finset.range j, (w m).2) ⁻¹' Set.Icc (u₂ j) (v₂ j)) := by
    ext w
    simp only [barrierSet, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun h j hj => ⟨h j hj.1 hj.2 |>.1, h j hj.1 hj.2 |>.2⟩,
      fun h j hj1 hjn => ⟨(h j ⟨hj1, hjn⟩).1, (h j ⟨hj1, hjn⟩).2⟩⟩
  rw [hrw]
  refine MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
  have h₁ : Measurable fun w : ℕ → ℝ × ℝ => ∑ m ∈ Finset.range j, (w m).1 :=
    Finset.measurable_sum _ fun m _ => (measurable_pi_apply m).fst
  have h₂ : Measurable fun w : ℕ → ℝ × ℝ => ∑ m ∈ Finset.range j, (w m).2 :=
    Finset.measurable_sum _ fun m _ => (measurable_pi_apply m).snd
  exact (h₁ measurableSet_Icc).inter (h₂ measurableSet_Icc)

lemma mem_barrierSet_congr {n : ℕ} {u₁ v₁ u₂ v₂ : ℕ → ℝ} {w w' : ℕ → ℝ × ℝ}
    (h : ∀ m, m < n → w m = w' m) :
    w ∈ barrierSet n u₁ v₁ u₂ v₂ ↔ w' ∈ barrierSet n u₁ v₁ u₂ v₂ := by
  have hsum : ∀ j, j ≤ n → (∑ m ∈ Finset.range j, (w m).1) = ∑ m ∈ Finset.range j, (w' m).1
      ∧ (∑ m ∈ Finset.range j, (w m).2) = ∑ m ∈ Finset.range j, (w' m).2 := by
    intro j hj
    constructor <;>
      exact Finset.sum_congr rfl fun m hm => by
        rw [h m (lt_of_lt_of_le (Finset.mem_range.1 hm) hj)]
  constructor
  · intro hw j hj1 hjn
    obtain ⟨e₁, e₂⟩ := hsum j hjn
    rw [← e₁, ← e₂]
    exact hw j hj1 hjn
  · intro hw j hj1 hjn
    obtain ⟨e₁, e₂⟩ := hsum j hjn
    rw [e₁, e₂]
    exact hw j hj1 hjn

lemma barrierEventPair_eq_preimage {Ω' : Type*} (Y : ℕ → Ω' → ℝ × ℝ) (n : ℕ)
    (u₁ v₁ u₂ v₂ : ℕ → ℝ) :
    barrierEventPair Y n u₁ v₁ u₂ v₂
      = (fun ω => fun m => Y m ω) ⁻¹' barrierSet n u₁ v₁ u₂ v₂ := by
  ext ω
  simp only [barrierEventPair, barrierEvent, barrierSet, Set.mem_inter_iff, Set.mem_setOf_eq,
    Set.mem_preimage, walk_apply]
  exact ⟨fun h j hj1 hjn => ⟨h.1 j hj1 hjn, h.2 j hj1 hjn⟩,
    fun h => ⟨fun j hj1 hjn => (h j hj1 hjn).1, fun j hj1 hjn => (h j hj1 hjn).2⟩⟩

noncomputable def shiftExtend (r n : ℕ) (w : ↑(Finset.Ico r (r + n)) → ℝ × ℝ) : ℕ → ℝ × ℝ :=
  fun m => if h : m + r ∈ Finset.Ico r (r + n) then w ⟨m + r, h⟩ else 0

lemma measurable_shiftExtend (r n : ℕ) : Measurable (shiftExtend r n) := by
  refine measurable_pi_lambda fun m => ?_
  by_cases h : m + r ∈ Finset.Ico r (r + n)
  · simp only [shiftExtend, dif_pos h]
    exact measurable_pi_apply _
  · simp only [shiftExtend, dif_neg h]
    exact measurable_const

lemma barrierEventPair_shift_eq_preimage {Ω' : Type*} (Z : ℕ → Ω' → ℝ × ℝ) (n r : ℕ)
    (u₁ v₁ u₂ v₂ : ℕ → ℝ) :
    barrierEventPair (fun m => Z (m + r)) n u₁ v₁ u₂ v₂
      = (fun ω => shiftExtend r n fun p : ↑(Finset.Ico r (r + n)) => Z (p : ℕ) ω)
          ⁻¹' barrierSet n u₁ v₁ u₂ v₂ := by
  rw [barrierEventPair_eq_preimage]
  ext ω
  simp only [Set.mem_preimage]
  refine mem_barrierSet_congr fun m hm => ?_
  have h : m + r ∈ Finset.Ico r (r + n) := by
    rw [Finset.mem_Ico]
    omega
  simp only [shiftExtend, dif_pos h]

theorem indepFun_barrierShift_lowBlocks {ν : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hZ : iIndepFun Z ν) (hZm : ∀ m, Measurable (Z m)) {n r k : ℕ} (hkr : k < r) :
    IndepFun (fun ω => shiftExtend r n fun p : ↑(Finset.Ico r (r + n)) => Z (p : ℕ) ω)
      (fun ω => ∑ m ∈ Finset.range (k + 1), (2 * (Z m ω).1 + 2 * (Z m ω).2)) ν := by
  classical
  have hdisj : Disjoint (Finset.Ico r (r + n)) (Finset.range (k + 1)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_Ico] at ha
    rw [Finset.mem_range] at hb
    omega
  have hψ : Measurable fun w : ↑(Finset.range (k + 1)) → ℝ × ℝ =>
      ∑ m ∈ Finset.univ, (2 * (w m).1 + 2 * (w m).2) :=
    Finset.measurable_sum _ fun m _ =>
      (((measurable_pi_apply m).fst).const_mul 2).add (((measurable_pi_apply m).snd).const_mul 2)
  have h := indepFun_of_disjoint_groups hZ hZm hdisj (measurable_shiftExtend r n) hψ
  have hfun : (fun ω => ∑ m ∈ (Finset.univ : Finset ↑(Finset.range (k + 1))),
        (2 * (Z (m : ℕ) ω).1 + 2 * (Z (m : ℕ) ω).2))
      = fun ω => ∑ m ∈ Finset.range (k + 1), (2 * (Z m ω).1 + 2 * (Z m ω).2) := by
    funext ω
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach _ fun m => 2 * (Z m ω).1 + 2 * (Z m ω).2
  rw [← hfun]
  exact h

noncomputable def eulerClosedIco (x : Nat.Primes → ℂ) (y₀ y₁ : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ primesIco y₀ y₁, (1 - primeExtend x p * (p : ℂ) ^ (-s))⁻¹

lemma measurable_eulerClosedIco (y₀ y₁ : ℕ) (s : ℂ) :
    Measurable fun x : Nat.Primes → ℂ => eulerClosedIco x y₀ y₁ s := by
  unfold eulerClosedIco
  exact Finset.measurable_prod _ fun p _ =>
    (measurable_const.sub ((measurable_primeExtend p).mul measurable_const)).inv

omit [MeasurableSpace Ω] in

lemma eulerClosedIco_eq {X : ℕ → Ω → ℂ} {y₀ y₁ : ℕ} {s : ℂ} (hs : 0 < s.re) {ω : Ω}
    (hω : ∀ p ∈ primesIco y₀ y₁, ‖X p ω‖ ≤ 1) :
    eulerClosedIco (fun p : Nat.Primes => X (p : ℕ) ω) y₀ y₁ s
      = randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y₁ s ω := by
  rw [randomEulerProductIco_compMult_eq hs hω, eulerClosedIco]
  exact Finset.prod_congr rfl fun p hp => by
    rw [primeExtend_apply _ (prime_of_mem_primesIco hp)]

set_option maxHeartbeats 1600000 in

lemma eulerClosedIco_shift (x : Nat.Primes → ℂ) (y₀ y₁ : ℕ) (s : ℂ) (n : ℝ) :
    eulerClosedIco x y₀ y₁ (s + (n : ℂ) * Complex.I)
      = eulerClosedIco (fun p => shiftConst n (p : ℕ) * x p) y₀ y₁ s := by
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := prime_of_mem_primesIco hp
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp'.pos.ne'
  congr 1
  congr 1
  rw [primeExtend_apply _ hp', primeExtend_apply _ hp', shiftConst,
    show -(s + (n : ℂ) * Complex.I) = -s + -(n : ℂ) * Complex.I by ring,
    Complex.cpow_add _ _ hp0]
  ring

lemma shiftLine_zero_height (σ : ℝ) : shiftLine σ 0 = ((1 / 2 + σ : ℝ) : ℂ) := by
  simp [shiftLine]

lemma shiftLine_add_mul_I (σ v n : ℝ) :
    shiftLine σ v + (n : ℂ) * Complex.I = shiftLine σ (v + n) := by
  rw [shiftLine, shiftLine]
  push_cast
  ring

theorem integral_normSq_ico_triple_shift {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (y₀ N₁ N₂ : ℕ) {σ : ℝ} (hσ : 0 < 1 / 2 + σ) (t u : ℝ) :
    (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ N₁
            (shiftLine σ t) ω‖ ^ 2
        * (‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) N₁ N₂
              (shiftLine σ t) ω‖ ^ 2
          * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) N₁ N₂
              (shiftLine σ u) ω‖ ^ 2) ∂μ)
      = ∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ N₁
            (shiftLine σ 0) ω‖ ^ 2
        * (‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) N₁ N₂
              (shiftLine σ 0) ω‖ ^ 2
          * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) N₁ N₂
              (shiftLine σ (u - t)) ω‖ ^ 2) ∂μ := by
  classical
  have hre : ∀ v : ℝ, 0 < (shiftLine σ v).re := fun v => by rw [re_shiftLine]; exact hσ
  set Φ : (Nat.Primes → ℂ) → ℝ := fun x =>
    ‖eulerClosedIco x y₀ N₁ (shiftLine σ 0)‖ ^ 2
      * (‖eulerClosedIco x N₁ N₂ (shiftLine σ 0)‖ ^ 2
        * ‖eulerClosedIco x N₁ N₂ (shiftLine σ (u - t))‖ ^ 2) with hΦdef
  have hΦm : Measurable Φ := by
    rw [hΦdef]
    exact (((measurable_eulerClosedIco y₀ N₁ (shiftLine σ 0)).norm.pow_const 2).mul
      ((((measurable_eulerClosedIco N₁ N₂ (shiftLine σ 0)).norm.pow_const 2)).mul
        ((measurable_eulerClosedIco N₁ N₂ (shiftLine σ (u - t))).norm.pow_const 2)))
  have hrot := hX.integral_comp_rotate (c := shiftConst t)
    (fun p hp => norm_shiftConst t hp) hΦm
  
  have hleft : ∀ ω : Ω, Φ (fun p => shiftConst t (p : ℕ) * X (p : ℕ) ω)
      = ‖eulerClosedIco (fun p : Nat.Primes => X (p : ℕ) ω) y₀ N₁ (shiftLine σ t)‖ ^ 2
        * (‖eulerClosedIco (fun p : Nat.Primes => X (p : ℕ) ω) N₁ N₂ (shiftLine σ t)‖ ^ 2
          * ‖eulerClosedIco (fun p : Nat.Primes => X (p : ℕ) ω) N₁ N₂ (shiftLine σ u)‖ ^ 2) := by
    intro ω
    rw [hΦdef]
    simp only
    rw [← eulerClosedIco_shift, ← eulerClosedIco_shift, ← eulerClosedIco_shift,
      shiftLine_add_mul_I, shiftLine_add_mul_I, zero_add,
      show u - t + t = u from by ring]
  simp only [hleft] at hrot
  
  have hae₁ := ae_forall_norm_le_one_primesIco hX norm_le_one_steinhausLaw y₀ N₁
  have hae₂ := ae_forall_norm_le_one_primesIco hX norm_le_one_steinhausLaw N₁ N₂
  refine Eq.trans (integral_congr_ae ?_) (Eq.trans hrot (integral_congr_ae ?_))
  · filter_upwards [hae₁, hae₂] with ω h₁ h₂
    rw [eulerClosedIco_eq (hre t) h₁, eulerClosedIco_eq (hre t) h₂,
      eulerClosedIco_eq (hre u) h₂]
  · filter_upwards [hae₁, hae₂] with ω h₁ h₂
    rw [hΦdef]
    simp only
    rw [eulerClosedIco_eq (hre 0) h₁, eulerClosedIco_eq (hre 0) h₂,
      eulerClosedIco_eq (hre (u - t)) h₂]

theorem IsSteinhausRMF.integral_normSq_mul_normSq_Ico_split {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsSteinhausRMF f μ) {y₀ c y : ℕ}
    (h₀ : y₀ ≤ c) (h₁ : c ≤ y) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    (∫ ω, ‖randomEulerProductIco f y₀ y s₁ ω‖ ^ 2
        * ‖randomEulerProductIco f y₀ y s₂ ω‖ ^ 2 ∂μ)
      = (∫ ω, ‖randomEulerProductIco f y₀ c s₁ ω‖ ^ 2
            * ‖randomEulerProductIco f y₀ c s₂ ω‖ ^ 2 ∂μ)
        * ∫ ω, ‖randomEulerProductIco f c y s₁ ω‖ ^ 2
            * ‖randomEulerProductIco f c y s₂ ω‖ ^ 2 ∂μ := by
  rw [hf.integral_norm_randomEulerProductIco_sq_mul_sq y₀ y hs₁ hs₂,
    hf.integral_norm_randomEulerProductIco_sq_mul_sq y₀ c hs₁ hs₂,
    hf.integral_norm_randomEulerProductIco_sq_mul_sq c y hs₁ hs₂,
    ← primesIco_union h₀ h₁, Finset.prod_union (disjoint_primesIco y₀ c y)]

theorem exists_sum_two_add_two_cos_rpow_low_le :
    ∃ D > 0, ∀ (t σ : ℝ), 0 ≤ σ → ∀ N₁ N₂ : ℕ, 2 ≤ N₁ → N₁ ≤ N₂ →
      (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
          (2 + 2 * Real.cos (t * Real.log p)) * (p : ℝ) ^ (-1 - 2 * σ))
        ≤ 4 * (Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + D := by
  obtain ⟨C, hC, hmert⟩ := exists_abs_sum_primesIco_inv_sub_le
  refine ⟨4 * C, by positivity, fun t σ hσ N₁ N₂ hN₁ hN12 => ?_⟩
  have hterm : ∀ p ∈ primesIco (N₁ + 1) (N₂ + 1),
      (2 + 2 * Real.cos (t * Real.log p)) * (p : ℝ) ^ (-1 - 2 * σ) ≤ 4 * ((p : ℝ))⁻¹ := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (prime_of_mem_primesIco hp).one_lt.le
    have hrpow : (p : ℝ) ^ (-1 - 2 * σ) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hcos : (2 : ℝ) + 2 * Real.cos (t * Real.log p) ≤ 4 := by
      linarith [Real.cos_le_one (t * Real.log p)]
    calc (2 + 2 * Real.cos (t * Real.log p)) * (p : ℝ) ^ (-1 - 2 * σ)
        ≤ 4 * (p : ℝ) ^ (-1 : ℝ) :=
          mul_le_mul hcos hrpow (by positivity) (by norm_num)
      _ = 4 * ((p : ℝ))⁻¹ := by rw [Real.rpow_neg_one]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have h := hmert N₁ N₂ hN₁ hN12
  rw [abs_le] at h
  linarith [hsum, h.2]

theorem exists_integral_normSq_pairIco_le :
    ∃ K > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ (σ t : ℝ) (N₁ N₂ : ℕ), 0 ≤ σ → 400 ≤ (N₁ : ℝ) → N₁ ≤ N₂ →
        (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
            * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
                (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
          ≤ K * (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)) ^ 4 := by
  obtain ⟨C, hC, h51⟩ := exists_abs_log_integral_two_point_le (Ω := Ω)
  obtain ⟨D, hD, hsum⟩ := exists_sum_two_add_two_cos_rpow_low_le
  refine ⟨Real.exp (D + C), Real.exp_pos _, fun f μ hf σ t N₁ N₂ hσ hN₁ hN12 => ?_⟩
  have hexp4 : ∀ r : ℝ, 0 < r → Real.exp (4 * Real.log r) = r ^ 4 := by
    intro r hr
    rw [show (4 : ℝ) * Real.log r = Real.log r + Real.log r + Real.log r + Real.log r by ring,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hr]
    ring
  have hN₁pos : (0 : ℝ) < (N₁ : ℝ) := by linarith
  have hlogN : (1 : ℝ) ≤ Real.log (N₁ : ℝ) := by
    rw [Real.le_log_iff_exp_le hN₁pos]
    linarith [Real.exp_one_lt_d9]
  have hN₂R : ((N₁ : ℕ) : ℝ) ≤ ((N₂ : ℕ) : ℝ) := by exact_mod_cast hN12
  have hlogN₂ : (1 : ℝ) ≤ Real.log (N₂ : ℝ) := le_trans hlogN (Real.log_le_log hN₁pos hN₂R)
  have hre : (0 : ℝ) < 1 / 2 + σ := by linarith
  have hs₁ : (0 : ℝ) < (((1 / 2 + σ : ℝ) : ℂ)).re := by simpa using hre
  have hs₂ : (0 : ℝ) < ((((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by simpa using hre
  have hσ' : -(1 / Real.log ((N₂ : ℕ) : ℝ)) ≤ σ := by
    have hpos : (0 : ℝ) < Real.log ((N₂ : ℕ) : ℝ) := by linarith
    have : (0 : ℝ) ≤ 1 / Real.log ((N₂ : ℕ) : ℝ) := by positivity
    linarith
  have h := h51 f μ hf σ t ((N₁ : ℕ) : ℝ) ((N₂ : ℕ) : ℝ) (by exact_mod_cast hN₁) hN₂R hσ'
  rw [Nat.floor_natCast, Nat.floor_natCast] at h
  have herr : C / (Real.sqrt ((N₁ : ℕ) : ℝ) * Real.log ((N₁ : ℕ) : ℝ)) ≤ C := by
    have hsq : (1 : ℝ) ≤ Real.sqrt ((N₁ : ℕ) : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith)
    have hden : (1 : ℝ) ≤ Real.sqrt ((N₁ : ℕ) : ℝ) * Real.log ((N₁ : ℕ) : ℝ) := by nlinarith
    calc C / (Real.sqrt ((N₁ : ℕ) : ℝ) * Real.log ((N₁ : ℕ) : ℝ)) ≤ C / 1 :=
          div_le_div_of_nonneg_left hC.le (by norm_num) hden
      _ = C := by ring
  have hps := hsum t σ hσ N₁ N₂ (by exact_mod_cast (by linarith : (2 : ℝ) ≤ (N₁ : ℝ))) hN12
  rw [filter_prime_Ioc_eq_primesIco] at h
  rw [abs_le] at h
  have hlogE : Real.log (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
        ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
      * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
          (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
      ≤ 4 * (Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + (D + C) := by
    linarith [h.2, hps, herr]
  have hEpos := hf.integral_normSq_mul_normSq_Ico_pos (N₁ + 1) (N₂ + 1) hs₁ hs₂
  have hratio : (0 : ℝ) < Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ) := by
    apply div_pos <;> linarith
  have hconv : Real.exp (4 * (Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)))
      + (D + C)) = Real.exp (D + C) * (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)) ^ 4 := by
    rw [← Real.log_div (by linarith) (by linarith), Real.exp_add, hexp4 _ hratio]
    ring
  calc (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
        * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
            (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
      = Real.exp (Real.log (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
            ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
          * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
              (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)) :=
        (Real.exp_log hEpos).symm
    _ ≤ Real.exp (4 * (Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + (D + C)) :=
        Real.exp_le_exp.2 hlogE
    _ = Real.exp (D + C) * (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)) ^ 4 := hconv

theorem exists_sum_two_add_two_cos_rpow_split4_le :
    ∃ D > 0, ∀ (t σ : ℝ), 0 ≤ σ → ∀ N₁ M N₂ : ℕ,
      2 ≤ N₁ → N₁ ≤ M → M ≤ N₂ → 1 ≤ 2 * σ * Real.log M →
      (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
          (2 + 2 * Real.cos (t * Real.log p)) * (p : ℝ) ^ (-1 - 2 * σ))
        ≤ 4 * (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + D := by
  obtain ⟨D₀, hD₀, hlow⟩ := exists_sum_two_add_two_cos_rpow_low_le
  obtain ⟨C, hC, htail⟩ := exists_sum_prime_Ioc_rpow_tail_le
  refine ⟨D₀ + 4 * C, by positivity, fun t σ hσ N₁ M N₂ hN₁ hNM hMN₂ hM => ?_⟩
  have hsplit : (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
        (2 + 2 * Real.cos (t * Real.log p)) * (p : ℝ) ^ (-1 - 2 * σ))
      = (∑ p ∈ primesIco (N₁ + 1) (M + 1),
          (2 + 2 * Real.cos (t * Real.log p)) * (p : ℝ) ^ (-1 - 2 * σ))
        + ∑ p ∈ primesIco (M + 1) (N₂ + 1),
            (2 + 2 * Real.cos (t * Real.log p)) * (p : ℝ) ^ (-1 - 2 * σ) := by
    rw [← primesIco_union (by omega : N₁ + 1 ≤ M + 1) (by omega : M + 1 ≤ N₂ + 1),
      Finset.sum_union (disjoint_primesIco _ _ _)]
  rw [hsplit]
  have hbelow := hlow t σ hσ N₁ M hN₁ hNM
  have habove : (∑ p ∈ primesIco (M + 1) (N₂ + 1),
      (2 + 2 * Real.cos (t * Real.log p)) * (p : ℝ) ^ (-1 - 2 * σ)) ≤ 4 * C := by
    have hterm : ∀ p ∈ primesIco (M + 1) (N₂ + 1),
        (2 + 2 * Real.cos (t * Real.log p)) * (p : ℝ) ^ (-1 - 2 * σ)
          ≤ 4 * (p : ℝ) ^ (-1 - 2 * σ) := by
      intro p _
      have hc := Real.cos_le_one (t * Real.log p)
      have hnn : (0 : ℝ) ≤ (p : ℝ) ^ (-1 - 2 * σ) := Real.rpow_nonneg (by positivity) _
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    have hconv : (∑ p ∈ primesIco (M + 1) (N₂ + 1), (p : ℝ) ^ (-1 - 2 * σ))
        = ∑ p ∈ Finset.Ioc ⌊(M : ℝ)⌋₊ ⌊(N₂ : ℝ)⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - 2 * σ) := by
      rw [Nat.floor_natCast, Nat.floor_natCast, filter_prime_Ioc_eq_primesIco]
    have hMR : (2 : ℝ) ≤ (M : ℝ) := by
      have : (2 : ℕ) ≤ M := le_trans hN₁ hNM
      exact_mod_cast this
    have hMN₂R : ((M : ℕ) : ℝ) ≤ ((N₂ : ℕ) : ℝ) := by exact_mod_cast hMN₂
    have hbound := htail (2 * σ) (M : ℝ) (N₂ : ℝ) (by linarith) hMR hMN₂R hM
    rw [hconv] at hsum
    linarith
  linarith

theorem exists_integral_normSq_pairIco_split_le :
    ∃ K > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ (σ t : ℝ) (N₁ M N₂ : ℕ), 0 ≤ σ → 400 ≤ (N₁ : ℝ) → N₁ ≤ M → M ≤ N₂ →
        1 ≤ 2 * σ * Real.log (M : ℝ) →
        (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
            * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
                (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
          ≤ K * (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) ^ 4 := by
  obtain ⟨C, hC, h51⟩ := exists_abs_log_integral_two_point_le (Ω := Ω)
  obtain ⟨D, hD, hsum⟩ := exists_sum_two_add_two_cos_rpow_split4_le
  refine ⟨Real.exp (D + C), Real.exp_pos _, fun f μ hf σ t N₁ M N₂ hσ hN₁ hNM hMN₂ hM => ?_⟩
  have hexp4 : ∀ r : ℝ, 0 < r → Real.exp (4 * Real.log r) = r ^ 4 := by
    intro r hr
    rw [show (4 : ℝ) * Real.log r = Real.log r + Real.log r + Real.log r + Real.log r by ring,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hr]
    ring
  have hN12 : N₁ ≤ N₂ := le_trans hNM hMN₂
  have hN₁pos : (0 : ℝ) < (N₁ : ℝ) := by linarith
  have hlogN : (1 : ℝ) ≤ Real.log (N₁ : ℝ) := by
    rw [Real.le_log_iff_exp_le hN₁pos]
    linarith [Real.exp_one_lt_d9]
  have hMR : ((N₁ : ℕ) : ℝ) ≤ ((M : ℕ) : ℝ) := by exact_mod_cast hNM
  have hN₂R : ((N₁ : ℕ) : ℝ) ≤ ((N₂ : ℕ) : ℝ) := by exact_mod_cast hN12
  have hlogM : (1 : ℝ) ≤ Real.log (M : ℝ) := le_trans hlogN (Real.log_le_log hN₁pos hMR)
  have hlogN₂ : (1 : ℝ) ≤ Real.log (N₂ : ℝ) := le_trans hlogN (Real.log_le_log hN₁pos hN₂R)
  have hre : (0 : ℝ) < 1 / 2 + σ := by linarith
  have hs₁ : (0 : ℝ) < (((1 / 2 + σ : ℝ) : ℂ)).re := by simpa using hre
  have hs₂ : (0 : ℝ) < ((((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by simpa using hre
  have hσ' : -(1 / Real.log ((N₂ : ℕ) : ℝ)) ≤ σ := by
    have hpos : (0 : ℝ) < Real.log ((N₂ : ℕ) : ℝ) := by linarith
    have : (0 : ℝ) ≤ 1 / Real.log ((N₂ : ℕ) : ℝ) := by positivity
    linarith
  have h := h51 f μ hf σ t ((N₁ : ℕ) : ℝ) ((N₂ : ℕ) : ℝ) (by exact_mod_cast hN₁) hN₂R hσ'
  rw [Nat.floor_natCast, Nat.floor_natCast] at h
  have herr : C / (Real.sqrt ((N₁ : ℕ) : ℝ) * Real.log ((N₁ : ℕ) : ℝ)) ≤ C := by
    have hsq : (1 : ℝ) ≤ Real.sqrt ((N₁ : ℕ) : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith)
    have hden : (1 : ℝ) ≤ Real.sqrt ((N₁ : ℕ) : ℝ) * Real.log ((N₁ : ℕ) : ℝ) := by nlinarith
    calc C / (Real.sqrt ((N₁ : ℕ) : ℝ) * Real.log ((N₁ : ℕ) : ℝ)) ≤ C / 1 :=
          div_le_div_of_nonneg_left hC.le (by norm_num) hden
      _ = C := by ring
  have hps := hsum t σ hσ N₁ M N₂ (by exact_mod_cast (by linarith : (2 : ℝ) ≤ (N₁ : ℝ)))
    hNM hMN₂ hM
  rw [filter_prime_Ioc_eq_primesIco] at h
  rw [abs_le] at h
  have hlogE : Real.log (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
        ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
      * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
          (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
      ≤ 4 * (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + (D + C) := by
    linarith [h.2, hps, herr]
  have hEpos := hf.integral_normSq_mul_normSq_Ico_pos (N₁ + 1) (N₂ + 1) hs₁ hs₂
  have hratio : (0 : ℝ) < Real.log (M : ℝ) / Real.log (N₁ : ℝ) := by
    apply div_pos <;> linarith
  have hconv : Real.exp (4 * (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N₁ : ℝ)))
      + (D + C)) = Real.exp (D + C) * (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) ^ 4 := by
    rw [← Real.log_div (by linarith) (by linarith), Real.exp_add, hexp4 _ hratio]
    ring
  calc (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
        * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
            (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
      = Real.exp (Real.log (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
            ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
          * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
              (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)) :=
        (Real.exp_log hEpos).symm
    _ ≤ Real.exp (4 * (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + (D + C)) :=
        Real.exp_le_exp.2 hlogE
    _ = Real.exp (D + C) * (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) ^ 4 := hconv

lemma mul_log_two_div_pow_four_le {ε τ : ℝ} (hε : 0 < ε) (hετ : ε ≤ τ) (hτ1 : τ ≤ 1) :
    τ * Real.log (2 / τ) ^ 4 ≤ Real.log (2 / ε) ^ 4 := by
  have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hε hετ
  have hge : (1 : ℝ) ≤ 2 / τ := by
    rw [le_div_iff₀ hτ0]
    linarith
  have h2 : (0 : ℝ) ≤ Real.log (2 / τ) := Real.log_nonneg hge
  have hdiv : 2 / τ ≤ 2 / ε := by
    rw [div_le_div_iff₀ hτ0 hε]
    nlinarith
  have hmono : Real.log (2 / τ) ≤ Real.log (2 / ε) :=
    Real.log_le_log (by linarith) hdiv
  have hpow : Real.log (2 / τ) ^ 4 ≤ Real.log (2 / ε) ^ 4 := pow_le_pow_left₀ h2 hmono 4
  nlinarith [pow_nonneg h2 4]

set_option maxRecDepth 4096 in

theorem exists_integral_normSq_pair_full_le :
    ∃ K > 0, ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
      ∀ (σ t : ℝ) (N₁ M N₂ : ℕ), 0 ≤ σ → 0 < |t| → |t| ≤ 1 →
        400 ≤ (N₁ : ℝ) → N₁ ≤ M → M ≤ N₂ →
        1 / |t| ≤ Real.log (N₁ : ℝ) → 1 ≤ 2 * σ * Real.log (M : ℝ) →
        (∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) (N₂ + 1)
                ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) (N₂ + 1)
                (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
          ≤ K * Real.log (N₁ : ℝ) ^ 4 * (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) ^ 2 := by
  obtain ⟨K₁, hK₁, hlow⟩ := exists_integral_normSq_pairIco_le (Ω := Ω)
  obtain ⟨K₂, hK₂, hhigh⟩ := exists_integral_normSq_high_le (Ω := Ω)
  have hlog400 : (0 : ℝ) < Real.log 400 := Real.log_pos (by norm_num)
  refine ⟨(1 + eulerBound 401 ^ 4) * K₁ * K₂ / Real.log 400 ^ 4, by positivity,
    fun X μ hX σ t N₁ M N₂ hσ ht ht1 hN₁ hNM hMN₂ hlg hM => ?_⟩
  haveI := hX.isProbabilityMeasure
  have hf : IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ := hX.isSteinhausRMF
  have hre : (0 : ℝ) < 1 / 2 + σ := by linarith
  have hs₁ : (0 : ℝ) < (((1 / 2 + σ : ℝ) : ℂ)).re := by simpa using hre
  have hs₂ : (0 : ℝ) < ((((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by simpa using hre
  have hh₁ : (1 : ℝ) / 2 ≤ (((1 / 2 + σ : ℝ) : ℂ)).re := by
    simpa using (by linarith : (1 : ℝ) / 2 ≤ 1 / 2 + σ)
  have hh₂ : (1 : ℝ) / 2 ≤ ((((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by
    simpa using (by linarith : (1:ℝ)/2 ≤ 1/2 + σ)
  have hN₁N : 400 ≤ N₁ := by exact_mod_cast hN₁
  
  simp only [← randomEulerProductIco_zero]
  rw [hf.integral_normSq_mul_normSq_Ico_split (Nat.zero_le 401) (by omega : 401 ≤ N₂ + 1)
      hs₁ hs₂,
    hf.integral_normSq_mul_normSq_Ico_split (by omega : (400 : ℕ) + 1 ≤ N₁ + 1)
      (by omega : N₁ + 1 ≤ N₂ + 1) hs₁ hs₂]
  
  have hbot : (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) 0 401
          ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
        * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) 0 401
            (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
      ≤ 1 + eulerBound 401 ^ 4 := by
    have hae : ∀ᵐ ω ∂μ,
        ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) 0 401
              ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) 0 401
                (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2
          ≤ 1 + eulerBound 401 ^ 4 := by
      filter_upwards [ae_forall_norm_le_one hX norm_le_one_steinhausLaw 401] with ω hω
      rw [randomEulerProductIco_zero, randomEulerProductIco_zero]
      have h1 := norm_randomEulerProduct_le hω hh₁
      have h2 := norm_randomEulerProduct_le hω hh₂
      have hE : (0 : ℝ) ≤ eulerBound 401 := eulerBound_nonneg 401
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2,
        pow_nonneg (norm_nonneg (randomEulerProduct
          (fun ω => compMultExtension fun p => X p ω) 401 ((1 / 2 + σ : ℝ) : ℂ) ω)) 2,
        pow_nonneg hE 2, sq_nonneg (eulerBound 401 ^ 2)]
    refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
      (integrable_const _) hae) ?_
    simp
  have hmid := hlow (fun ω => compMultExtension fun p => X p ω) μ hf σ t 400 N₁ hσ
    (by norm_num) hN₁N
  have htop := hhigh (fun ω => compMultExtension fun p => X p ω) μ hf σ t N₁ M N₂ hσ ht ht1
    hN₁ hNM hMN₂ hlg hM
  have hmid0 := (hf.integral_normSq_mul_normSq_Ico_pos (400 + 1) (N₁ + 1) hs₁ hs₂).le
  have htop0 := (hf.integral_normSq_mul_normSq_Ico_pos (N₁ + 1) (N₂ + 1) hs₁ hs₂).le
  have hbot0 := (hf.integral_normSq_mul_normSq_Ico_pos 0 401 hs₁ hs₂).le
  calc (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) 0 401
            ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
          * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) 0 401
              (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
        * ((∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) (400 + 1)
              (N₁ + 1) ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) (400 + 1)
                (N₁ + 1) (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
          * ∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) (N₁ + 1)
                (N₂ + 1) ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
              * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) (N₁ + 1)
                  (N₂ + 1) (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
      ≤ (1 + eulerBound 401 ^ 4)
          * ((K₁ * (Real.log (N₁ : ℝ) / Real.log ((400 : ℕ) : ℝ)) ^ 4)
            * (K₂ * (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) ^ 2)) :=
        mul_le_mul hbot (mul_le_mul hmid htop htop0 (by positivity))
          (by positivity) (by positivity)
    _ = (1 + eulerBound 401 ^ 4) * K₁ * K₂ / Real.log 400 ^ 4 * Real.log (N₁ : ℝ) ^ 4
          * (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) ^ 2 := by
        rw [show (((400 : ℕ) : ℝ)) = (400 : ℝ) by norm_num, div_pow]
        field_simp

lemma harper_far_collapse {P E Cst K Θ ℓ L W τ : ℝ}
    (hCst : 0 ≤ Cst) (hK : 0 ≤ K) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hℓ : 1 / τ ≤ ℓ) (hℓΘ : ℓ ≤ Θ) (hE0 : 0 ≤ E)
    (hP : P ≤ Cst * Real.log (2 / τ) ^ 2 / W ^ 2)
    (hE : E ≤ K * ℓ ^ 4 * (L / ℓ) ^ 2) :
    P * E ≤ Cst * K * Θ ^ 2 * Real.log (2 * Θ) ^ 4 * (L ^ 2 / W ^ 2)
        * (1 / (τ * Real.log (2 / τ) ^ 2)) := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := le_trans (by rw [le_div_iff₀ hτ0]; linarith) hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hΘ0 : (0 : ℝ) < Θ := by linarith
  have hlog0 : (0 : ℝ) < Real.log (2 / τ) := Real.log_pos (by rw [lt_div_iff₀ hτ0]; linarith)
  have hεle : 1 / Θ ≤ τ := by
    have h1 : 1 / τ ≤ Θ := le_trans hℓ hℓΘ
    rw [div_le_iff₀ hτ0] at h1
    rw [div_le_iff₀ hΘ0]
    linarith
  have harith : τ * Real.log (2 / τ) ^ 4 ≤ Real.log (2 * Θ) ^ 4 := by
    have h := mul_log_two_div_pow_four_le (ε := 1 / Θ) (by positivity) hεle hτ1
    rwa [show (2 : ℝ) / (1 / Θ) = 2 * Θ by field_simp] at h
  have hEΘ : E ≤ K * Θ ^ 2 * L ^ 2 := by
    have hrw : K * ℓ ^ 4 * (L / ℓ) ^ 2 = K * ℓ ^ 2 * L ^ 2 := by
      field_simp
    rw [hrw] at hE
    have hsq : ℓ ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by linarith) hℓΘ 2
    have hKL : (0 : ℝ) ≤ K * L ^ 2 := by positivity
    have hprod : (0 : ℝ) ≤ K * L ^ 2 * (Θ ^ 2 - ℓ ^ 2) := mul_nonneg hKL (by linarith)
    nlinarith [hprod]
  have hPE : P * E ≤ (Cst * Real.log (2 / τ) ^ 2 / W ^ 2) * (K * Θ ^ 2 * L ^ 2) :=
    mul_le_mul hP hEΘ hE0 (by positivity)
  have hcoef : (0 : ℝ) ≤ Cst * K * Θ ^ 2 * L ^ 2 / W ^ 2 := by positivity
  have hstep : Real.log (2 / τ) ^ 2 ≤ Real.log (2 * Θ) ^ 4 / (τ * Real.log (2 / τ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.log (2 / τ) ^ 2 * (τ * Real.log (2 / τ) ^ 2) = τ * Real.log (2 / τ) ^ 4 := by ring
      _ ≤ Real.log (2 * Θ) ^ 4 := harith
  calc P * E ≤ (Cst * Real.log (2 / τ) ^ 2 / W ^ 2) * (K * Θ ^ 2 * L ^ 2) := hPE
    _ = (Cst * K * Θ ^ 2 * L ^ 2 / W ^ 2) * Real.log (2 / τ) ^ 2 := by ring
    _ ≤ (Cst * K * Θ ^ 2 * L ^ 2 / W ^ 2)
          * (Real.log (2 * Θ) ^ 4 / (τ * Real.log (2 / τ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep hcoef
    _ = Cst * K * Θ ^ 2 * Real.log (2 * Θ) ^ 4 * (L ^ 2 / W ^ 2)
          * (1 / (τ * Real.log (2 / τ) ^ 2)) := by ring

noncomputable def icoExtend (a b : ℕ) (w : ↑(Finset.Ico a b) → ℝ × ℝ) : ℕ → ℝ × ℝ :=
  fun m => if h : m ∈ Finset.Ico a b then w ⟨m, h⟩ else 0

lemma measurable_icoExtend (a b : ℕ) : Measurable (icoExtend a b) := by
  refine measurable_pi_lambda fun m => ?_
  by_cases h : m ∈ Finset.Ico a b
  · simp only [icoExtend, dif_pos h]
    exact measurable_pi_apply _
  · simp only [icoExtend, dif_neg h]
    exact measurable_const

lemma icoExtend_apply {a b m : ℕ} (h : m ∈ Finset.Ico a b) (w : ↑(Finset.Ico a b) → ℝ × ℝ) :
    icoExtend a b w m = w ⟨m, h⟩ := dif_pos h

theorem indepFun_barrierHighProd_lowBlocks {ν : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hZ : iIndepFun Z ν) (hZm : ∀ m, Measurable (Z m)) {n r k N : ℕ} (hkr : k < r)
    (hrn : r + n ≤ N + 1) (u₁ v₁ u₂ v₂ : ℕ → ℝ) (c₁ c₂ : ℝ) :
    IndepFun
      (Set.indicator (barrierEventPair (fun m => Z (m + r)) n u₁ v₁ u₂ v₂)
        (fun ω => Real.exp (∑ m ∈ Finset.Ico (k + 1) (N + 1),
          (2 * (Z m ω).1 + 2 * (Z m ω).2))))
      (fun ω => ∑ m ∈ Finset.range (k + 1), (c₁ * (Z m ω).1 + c₂ * (Z m ω).2)) ν := by
  classical
  have hdisj : Disjoint (Finset.Ico (k + 1) (N + 1)) (Finset.range (k + 1)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_Ico] at ha
    rw [Finset.mem_range] at hb
    omega
  
  set g : (↑(Finset.Ico (k + 1) (N + 1)) → ℝ × ℝ) → (ℕ → ℝ × ℝ) := fun w =>
    shiftExtend r n fun p : ↑(Finset.Ico r (r + n)) => icoExtend (k + 1) (N + 1) w (p : ℕ)
    with hgdef
  have hg : Measurable g := by
    rw [hgdef]
    exact (measurable_shiftExtend r n).comp (measurable_pi_lambda fun p =>
      (measurable_pi_apply ((p : ℕ))).comp (measurable_icoExtend (k + 1) (N + 1)))
  have hh : Measurable fun w : ↑(Finset.Ico (k + 1) (N + 1)) → ℝ × ℝ =>
      Real.exp (∑ m ∈ Finset.univ, (2 * (w m).1 + 2 * (w m).2)) :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun m _ =>
      (((measurable_pi_apply m).fst).const_mul 2).add (((measurable_pi_apply m).snd).const_mul 2))
  have hφ : Measurable (Set.indicator (g ⁻¹' barrierSet n u₁ v₁ u₂ v₂)
      fun w : ↑(Finset.Ico (k + 1) (N + 1)) → ℝ × ℝ =>
        Real.exp (∑ m ∈ Finset.univ, (2 * (w m).1 + 2 * (w m).2))) :=
    hh.indicator (hg (measurableSet_barrierSet n u₁ v₁ u₂ v₂))
  have hψ : Measurable fun w : ↑(Finset.range (k + 1)) → ℝ × ℝ =>
      ∑ m ∈ Finset.univ, (c₁ * (w m).1 + c₂ * (w m).2) :=
    Finset.measurable_sum _ fun m _ =>
      (((measurable_pi_apply m).fst).const_mul c₁).add
        (((measurable_pi_apply m).snd).const_mul c₂)
  have h := indepFun_of_disjoint_groups hZ hZm hdisj hφ hψ
  
  have hlowfun : (fun ω => ∑ m ∈ (Finset.univ : Finset ↑(Finset.range (k + 1))),
        (c₁ * (Z (m : ℕ) ω).1 + c₂ * (Z (m : ℕ) ω).2))
      = fun ω => ∑ m ∈ Finset.range (k + 1), (c₁ * (Z m ω).1 + c₂ * (Z m ω).2) := by
    funext ω
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach _ fun m => c₁ * (Z m ω).1 + c₂ * (Z m ω).2
  have hrestr : ∀ ω : Ω, g (fun p : ↑(Finset.Ico (k + 1) (N + 1)) => Z (p : ℕ) ω)
      = shiftExtend r n fun p : ↑(Finset.Ico r (r + n)) => Z (p : ℕ) ω := by
    intro ω
    have heq : (fun p : ↑(Finset.Ico r (r + n)) =>
          icoExtend (k + 1) (N + 1) (fun q : ↑(Finset.Ico (k + 1) (N + 1)) => Z (q : ℕ) ω)
            (p : ℕ))
        = fun p : ↑(Finset.Ico r (r + n)) => Z (p : ℕ) ω := by
      funext p
      have hp2 := p.2
      have hp : ((p : ℕ)) ∈ Finset.Ico (k + 1) (N + 1) := by
        rw [Finset.mem_Ico] at hp2 ⊢
        omega
      rw [icoExtend_apply hp]
    rw [hgdef]
    simp only
    rw [heq]
  have hhighfun : (fun ω => Set.indicator (g ⁻¹' barrierSet n u₁ v₁ u₂ v₂)
        (fun w : ↑(Finset.Ico (k + 1) (N + 1)) → ℝ × ℝ =>
          Real.exp (∑ m ∈ Finset.univ, (2 * (w m).1 + 2 * (w m).2)))
        (fun p : ↑(Finset.Ico (k + 1) (N + 1)) => Z (p : ℕ) ω))
      = Set.indicator (barrierEventPair (fun m => Z (m + r)) n u₁ v₁ u₂ v₂)
        (fun ω => Real.exp (∑ m ∈ Finset.Ico (k + 1) (N + 1),
          (2 * (Z m ω).1 + 2 * (Z m ω).2))) := by
    funext ω
    rw [barrierEventPair_shift_eq_preimage]
    by_cases hmem : (fun ω => shiftExtend r n fun p : ↑(Finset.Ico r (r + n)) => Z (p : ℕ) ω) ω
        ∈ barrierSet n u₁ v₁ u₂ v₂
    · rw [Set.indicator_of_mem (by rw [Set.mem_preimage, hrestr ω]; exact hmem),
        Set.indicator_of_mem (by rw [Set.mem_preimage]; exact hmem)]
      simp only
      congr 1
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach _ fun m => 2 * (Z m ω).1 + 2 * (Z m ω).2
    · rw [Set.indicator_of_notMem (by rw [Set.mem_preimage, hrestr ω]; exact hmem),
        Set.indicator_of_notMem (by rw [Set.mem_preimage]; exact hmem)]
  rw [← hlowfun, ← hhighfun]
  exact h

theorem integral_barrierHighProd_mul_lowBlocks {ν : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hZ : iIndepFun Z ν) (hZm : ∀ m, Measurable (Z m)) {n r k N : ℕ} (hkr : k < r)
    (hrn : r + n ≤ N + 1) (u₁ v₁ u₂ v₂ : ℕ → ℝ) (c₁ c₂ : ℝ) :
    (∫ ω, Set.indicator (barrierEventPair (fun m => Z (m + r)) n u₁ v₁ u₂ v₂)
          (fun ω => Real.exp (∑ m ∈ Finset.Ico (k + 1) (N + 1),
            (2 * (Z m ω).1 + 2 * (Z m ω).2))) ω
        * Real.exp (∑ m ∈ Finset.range (k + 1), (c₁ * (Z m ω).1 + c₂ * (Z m ω).2)) ∂ν)
      = (∫ ω, Set.indicator (barrierEventPair (fun m => Z (m + r)) n u₁ v₁ u₂ v₂)
            (fun ω => Real.exp (∑ m ∈ Finset.Ico (k + 1) (N + 1),
              (2 * (Z m ω).1 + 2 * (Z m ω).2))) ω ∂ν)
        * ∫ ω, Real.exp (∑ m ∈ Finset.range (k + 1),
            (c₁ * (Z m ω).1 + c₂ * (Z m ω).2)) ∂ν := by
  classical
  have hind := (indepFun_barrierHighProd_lowBlocks hZ hZm hkr hrn u₁ v₁ u₂ v₂ c₁ c₂).comp
    (measurable_id (α := ℝ)) Real.measurable_exp
  have hhm : Measurable (Set.indicator (barrierEventPair (fun m => Z (m + r)) n u₁ v₁ u₂ v₂)
      fun ω => Real.exp (∑ m ∈ Finset.Ico (k + 1) (N + 1),
        (2 * (Z m ω).1 + 2 * (Z m ω).2))) := by
    refine Measurable.indicator ?_ ?_
    · exact Real.measurable_exp.comp (Finset.measurable_sum _ fun m _ =>
        (((hZm m).fst).const_mul 2).add (((hZm m).snd).const_mul 2))
    · rw [barrierEventPair_shift_eq_preimage]
      exact ((measurable_shiftExtend r n).comp
        (measurable_pi_lambda fun p => hZm (p : ℕ))) (measurableSet_barrierSet n u₁ v₁ u₂ v₂)
  have hlm : Measurable fun ω => Real.exp (∑ m ∈ Finset.range (k + 1),
      (c₁ * (Z m ω).1 + c₂ * (Z m ω).2)) :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun m _ =>
      (((hZm m).fst).const_mul c₁).add (((hZm m).snd).const_mul c₂))
  exact hind.integral_mul_eq_mul_integral hhm.aestronglyMeasurable hlm.aestronglyMeasurable

lemma log_norm_randomEulerProductIco_eq_sum {Ω : Type*} {Y : ℕ → Ω → ℂ} (θ : ℝ) {a b : ℕ}
    (hab : a ≤ b) {s : ℂ} (hs : 0 < s.re) {ω : Ω}
    (hω : ∀ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1), ‖Y p ω‖ ≤ 1) :
    Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
        (⌊blockScale θ a⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1) s ω‖
      = ∑ m ∈ Finset.Ico a b, ∑ p ∈ primeBlockSub θ m,
          localLog (((p : ℕ) : ℂ) ^ (-s)) (Y ((p : Nat.Primes) : ℕ) ω) := by
  have hfa : ⌊blockScale θ 0⌋₊ + 1 ≤ ⌊blockScale θ a⌋₊ + 1 :=
    Nat.succ_le_succ (Nat.floor_le_floor (blockScale_mono θ (Nat.zero_le a)))
  have hab' : ⌊blockScale θ a⌋₊ + 1 ≤ ⌊blockScale θ b⌋₊ + 1 :=
    Nat.succ_le_succ (Nat.floor_le_floor (blockScale_mono θ hab))
  have hωa : ∀ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ a⌋₊ + 1), ‖Y p ω‖ ≤ 1 := by
    intro p hp
    refine hω p ?_
    rw [mem_primesIco] at hp ⊢
    exact ⟨hp.1, hp.2.1, lt_of_lt_of_le hp.2.2 hab'⟩
  have hωmid : ∀ p ∈ primesIco (⌊blockScale θ a⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1), ‖Y p ω‖ ≤ 1 := by
    intro p hp
    refine hω p ?_
    rw [mem_primesIco] at hp ⊢
    exact ⟨hp.1, le_trans hfa hp.2.1, hp.2.2⟩
  have hpa := norm_randomEulerProductIco_pos (Y := Y) hs hωa
  have hpm := norm_randomEulerProductIco_pos (Y := Y) hs hωmid
  have hmul : ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
        (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ a⌋₊ + 1) s ω‖
      * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
        (⌊blockScale θ a⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1) s ω‖
      = ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
        (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1) s ω‖ := by
    rw [← norm_mul]
    simp only [randomEulerProductIco]
    rw [eulerProductIco_mul _ hfa hab']
  have hlogsplit := congrArg Real.log hmul
  rw [Real.log_mul hpa.ne' hpm.ne'] at hlogsplit
  have hkey : Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
        (⌊blockScale θ a⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1) s ω‖
      = Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
          (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1) s ω‖
        - Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
          (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ a⌋₊ + 1) s ω‖ := by
    rw [← hlogsplit]
    ring
  rw [hkey, log_norm_randomEulerProductIco_eq_walk θ b hs hω,
    log_norm_randomEulerProductIco_eq_walk θ a hs hωa, walk_apply, walk_apply,
    Finset.sum_Ico_eq_sub _ hab]

lemma normSq_mul_normSq_randomEulerProductIco_eq_exp {Ω : Type*} {Y : ℕ → Ω → ℂ} (θ : ℝ)
    {a b : ℕ} (hab : a ≤ b) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {ω : Ω}
    (hω : ∀ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1), ‖Y p ω‖ ≤ 1) :
    ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
          (⌊blockScale θ a⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1) s₁ ω‖ ^ 2
        * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
          (⌊blockScale θ a⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1) s₂ ω‖ ^ 2
      = Real.exp (∑ m ∈ Finset.Ico a b,
          (2 * (∑ p ∈ primeBlockSub θ m,
                localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω))
            + 2 * ∑ p ∈ primeBlockSub θ m,
                localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω))) := by
  have hab' : ⌊blockScale θ a⌋₊ + 1 ≤ ⌊blockScale θ b⌋₊ + 1 :=
    Nat.succ_le_succ (Nat.floor_le_floor (blockScale_mono θ hab))
  have hfa : ⌊blockScale θ 0⌋₊ + 1 ≤ ⌊blockScale θ a⌋₊ + 1 :=
    Nat.succ_le_succ (Nat.floor_le_floor (blockScale_mono θ (Nat.zero_le a)))
  have hωmid : ∀ p ∈ primesIco (⌊blockScale θ a⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1), ‖Y p ω‖ ≤ 1 := by
    intro p hp
    refine hω p ?_
    rw [mem_primesIco] at hp ⊢
    exact ⟨hp.1, le_trans hfa hp.2.1, hp.2.2⟩
  have hexp2 : ∀ x : ℝ, 0 < x → Real.exp (2 * Real.log x) = x ^ 2 := by
    intro x hx
    rw [show (2 : ℝ) * Real.log x = Real.log x + Real.log x by ring, Real.exp_add,
      Real.exp_log hx]
    ring
  have hsplit : (∑ m ∈ Finset.Ico a b,
        (2 * (∑ p ∈ primeBlockSub θ m,
              localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω))
          + 2 * ∑ p ∈ primeBlockSub θ m,
              localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω)))
      = 2 * (∑ m ∈ Finset.Ico a b, ∑ p ∈ primeBlockSub θ m,
            localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω))
        + 2 * ∑ m ∈ Finset.Ico a b, ∑ p ∈ primeBlockSub θ m,
            localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit, ← log_norm_randomEulerProductIco_eq_sum θ hab hs₁ hω,
    ← log_norm_randomEulerProductIco_eq_sum θ hab hs₂ hω, Real.exp_add,
    hexp2 _ (norm_randomEulerProductIco_pos (Y := Y) hs₁ hωmid),
    hexp2 _ (norm_randomEulerProductIco_pos (Y := Y) hs₂ hωmid)]

noncomputable def blockPair {Ω' : Type*} (θ : ℝ) (s₁ s₂ : ℂ) (Y : ℕ → Ω' → ℂ) :
    ℕ → Ω' → ℝ × ℝ := fun m ω =>
  (∑ p ∈ primeBlockSub θ m, localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω),
    ∑ p ∈ primeBlockSub θ m, localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω))

lemma measurable_blockPair {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'}
    (hY : IsSteinhausPrimeValues Y ν) (θ : ℝ) (s₁ s₂ : ℂ) (m : ℕ) :
    Measurable (blockPair θ s₁ s₂ Y m) := by
  refine Measurable.prodMk ?_ ?_ <;>
    exact Finset.measurable_sum _ fun p _ =>
      (measurable_localLog _).comp (hY.measurable (p : ℕ) p.2)

lemma IsSteinhausRMF.integrable_normSq_triple_Ico {Ω' : Type*} [MeasurableSpace Ω']
    {f : Ω' → ArithmeticFunction ℂ} {μ : Measure Ω'} [IsFiniteMeasure μ]
    (hf : IsSteinhausRMF f μ) (a b c d : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    Integrable (fun ω => ‖randomEulerProductIco f a b s₁ ω‖ ^ 2
      * (‖randomEulerProductIco f c d s₁ ω‖ ^ 2
        * ‖randomEulerProductIco f c d s₂ ω‖ ^ 2)) μ := by
  have hpos : ∀ (y₀ y₁ : ℕ) (s : ℂ), 0 < s.re →
      (0 : ℝ) ≤ ∏ p ∈ primesIco y₀ y₁, (1 - ‖((p : ℕ) : ℂ) ^ (-s)‖)⁻¹ := by
    intro y₀ y₁ s hs
    refine Finset.prod_nonneg fun p hp => ?_
    have := norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs
    positivity
  refine Integrable.mono' (integrable_const
    ((∏ p ∈ primesIco a b, (1 - ‖((p : ℕ) : ℂ) ^ (-s₁)‖)⁻¹) ^ 2
      * (((∏ p ∈ primesIco c d, (1 - ‖((p : ℕ) : ℂ) ^ (-s₁)‖)⁻¹) ^ 2)
        * ((∏ p ∈ primesIco c d, (1 - ‖((p : ℕ) : ℂ) ^ (-s₂)‖)⁻¹) ^ 2)))) ?_ ?_
  · exact ((((hf.aemeasurable_randomEulerProductIco a b hs₁).norm.pow_const 2).mul
      ((((hf.aemeasurable_randomEulerProductIco c d hs₁).norm.pow_const 2)).mul
        ((hf.aemeasurable_randomEulerProductIco c d hs₂).norm.pow_const 2)))).aestronglyMeasurable
  · filter_upwards [hf.ae_norm_randomEulerProductIco_le a b hs₁,
      hf.ae_norm_randomEulerProductIco_le c d hs₁,
      hf.ae_norm_randomEulerProductIco_le c d hs₂] with ω h₁ h₂ h₃
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
        (pow_le_pow_left₀ (norm_nonneg _) h₃ 2) (by positivity)
        (pow_nonneg (hpos c d s₁ hs₁) 2))
      (by positivity) (pow_nonneg (hpos a b s₁ hs₁) 2)

theorem setIntegral_normSq_pair_le_indicator {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (θ : ℝ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {N b k : ℕ} (hkb : k + 1 ≤ b) (hbN : b ≤ N)
    {u₁ v₁ u₂ v₂ : ℕ → ℝ} {R : Set Ω'} (hRm : MeasurableSet R)
    (hAR : barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂ ⊆ R) :
    (∫ ω in barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂,
        ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
          * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν)
      ≤ Real.exp (v₂ (k + 1)) ^ 2
        * ∫ ω, Set.indicator R (fun ω =>
            ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s₁ ω‖ ^ 2
              * (‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                    (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
                * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                    (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2))
              ω ∂ν := by
  classical
  haveI := hY.isProbabilityMeasure
  have hf : IsSteinhausRMF (fun ω => compMultExtension fun p => Y p ω) ν := hY.isSteinhausRMF
  have hf0 : ⌊blockScale θ 0⌋₊ + 1 ≤ ⌊blockScale θ (k + 1)⌋₊ + 1 :=
    Nat.succ_le_succ (Nat.floor_le_floor (blockScale_mono θ (Nat.zero_le _)))
  have hfk : ⌊blockScale θ (k + 1)⌋₊ + 1 ≤ ⌊blockScale θ (N + 1)⌋₊ + 1 :=
    Nat.succ_le_succ (Nat.floor_le_floor (blockScale_mono θ (by omega)))
  have hAm : MeasurableSet (barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂) :=
    measurableSet_barrierEventPair (measurable_blockPair hY θ s₁ s₂) b u₁ v₁ u₂ v₂
  have hGint := hf.integrable_normSq_triple_Ico (⌊blockScale θ 0⌋₊ + 1)
    (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1)
    (⌊blockScale θ (N + 1)⌋₊ + 1) hs₁ hs₂
  have hae := ae_forall_norm_le_one_primesIco hY norm_le_one_steinhausLaw
    (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1)
  have hkey : ∀ᵐ ω ∂ν, Set.indicator (barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂)
        (fun ω => ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2) ω
      ≤ Real.exp (v₂ (k + 1)) ^ 2 * Set.indicator R (fun ω =>
          ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s₁ ω‖ ^ 2
            * (‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                  (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
              * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                  (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2)) ω := by
    filter_upwards [hae] with ω hω
    have hRnn : (0 : ℝ) ≤ Set.indicator R (fun ω =>
        ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s₁ ω‖ ^ 2
          * (‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2)) ω :=
      Set.indicator_nonneg (fun _ _ => by positivity) ω
    by_cases hmem : ω ∈ barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hAR hmem)]
      
      have hmul : ∀ s : ℂ, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s ω‖
          = ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s ω‖
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s ω‖ := by
        intro s
        rw [← norm_mul]
        simp only [randomEulerProductIco]
        rw [eulerProductIco_mul _ hf0 hfk]
      
      have hωk : ∀ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1),
          ‖Y p ω‖ ≤ 1 := by
        intro p hp
        refine hω p ?_
        rw [mem_primesIco] at hp ⊢
        exact ⟨hp.1, hp.2.1, lt_of_lt_of_le hp.2.2 hfk⟩
      have h52 := normSq_randomEulerProductIco_le_of_mem_barrierEvent θ hs₂ hωk hmem.2
        (Nat.le_add_left 1 k) hkb
      rw [hmul s₁, hmul s₂, mul_pow, mul_pow]
      have hnn : (0 : ℝ) ≤ ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s₁ ω‖ ^ 2
          * (‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2) := by
        positivity
      nlinarith [mul_nonneg (sub_nonneg.2 h52) hnn]
    · rw [Set.indicator_of_notMem hmem]
      have : (0 : ℝ) ≤ Real.exp (v₂ (k + 1)) ^ 2 := by positivity
      exact mul_nonneg this hRnn
  calc (∫ ω in barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂,
          ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν)
      = ∫ ω, Set.indicator (barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂)
          (fun ω => ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
              * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2) ω ∂ν :=
        (integral_indicator hAm).symm
    _ ≤ ∫ ω, Real.exp (v₂ (k + 1)) ^ 2 * Set.indicator R (fun ω =>
          ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s₁ ω‖ ^ 2
            * (‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                  (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
              * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                  (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2)) ω ∂ν :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω =>
            Set.indicator_nonneg (fun _ _ => by positivity) ω)
          ((hGint.indicator hRm).const_mul _) hkey
    _ = _ := integral_const_mul _ _

@[simp] lemma blockPair_fst {Ω' : Type*} (θ : ℝ) (s₁ s₂ : ℂ) (Y : ℕ → Ω' → ℂ) (m : ℕ)
    (ω : Ω') : (blockPair θ s₁ s₂ Y m ω).1
      = ∑ p ∈ primeBlockSub θ m,
          localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω) := rfl

@[simp] lemma blockPair_snd {Ω' : Type*} (θ : ℝ) (s₁ s₂ : ℂ) (Y : ℕ → Ω' → ℂ) (m : ℕ)
    (ω : Ω') : (blockPair θ s₁ s₂ Y m ω).2
      = ∑ p ∈ primeBlockSub θ m,
          localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω) := rfl

lemma iIndepFun_blockPair {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'}
    (hY : IsSteinhausPrimeValues Y ν) (θ : ℝ) (s₁ s₂ : ℂ) :
    iIndepFun (blockPair θ s₁ s₂ Y) ν := by
  have h := iIndepFun_finsetSum_of_pairwiseDisjoint
    (f := fun (p : Nat.Primes) (ω : Ω') =>
      (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω),
        localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω)))
    (fun p => ((measurable_localLog _).comp (hY.measurable (p : ℕ) p.2)).prodMk
      ((measurable_localLog _).comp (hY.measurable (p : ℕ) p.2)))
    (hY.iIndep.comp
      (fun (p : Nat.Primes) (z : ℂ) => (localLog (((p : ℕ) : ℂ) ^ (-s₁)) z,
        localLog (((p : ℕ) : ℂ) ^ (-s₂)) z))
      fun _ => (measurable_localLog _).prodMk (measurable_localLog _))
    (S := fun m => primeBlockSub θ m) (pairwise_disjoint_primeBlockSub θ)
  have heq : (fun m (ω : Ω') => ∑ p ∈ primeBlockSub θ m,
        (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω),
          localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω)))
      = blockPair θ s₁ s₂ Y := by
    funext m
    exact sum_pair_eq _ _
  rwa [heq] at h

lemma normSq_randomEulerProductIco_eq_exp {Ω' : Type*} {Y : ℕ → Ω' → ℂ} (θ : ℝ) {a b : ℕ}
    (hab : a ≤ b) {s : ℂ} (hs : 0 < s.re) {ω : Ω'}
    (hω : ∀ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1), ‖Y p ω‖ ≤ 1) :
    ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
          (⌊blockScale θ a⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1) s ω‖ ^ 2
      = Real.exp (2 * ∑ m ∈ Finset.Ico a b, ∑ p ∈ primeBlockSub θ m,
          localLog (((p : ℕ) : ℂ) ^ (-s)) (Y ((p : Nat.Primes) : ℕ) ω)) := by
  have hfa : ⌊blockScale θ 0⌋₊ + 1 ≤ ⌊blockScale θ a⌋₊ + 1 :=
    Nat.succ_le_succ (Nat.floor_le_floor (blockScale_mono θ (Nat.zero_le a)))
  have hωmid : ∀ p ∈ primesIco (⌊blockScale θ a⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1), ‖Y p ω‖ ≤ 1 := by
    intro p hp
    refine hω p ?_
    rw [mem_primesIco] at hp ⊢
    exact ⟨hp.1, le_trans hfa hp.2.1, hp.2.2⟩
  rw [← log_norm_randomEulerProductIco_eq_sum θ hab hs hω,
    show (2 : ℝ) * Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
          (⌊blockScale θ a⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1) s ω‖
        = Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ a⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1) s ω‖
          + Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ a⌋₊ + 1) (⌊blockScale θ b⌋₊ + 1) s ω‖ by ring,
    Real.exp_add, Real.exp_log (norm_randomEulerProductIco_pos (Y := Y) hs hωmid)]
  ring

theorem setIntegral_normSq_pair_le_pullout {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (θ : ℝ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {N b k r n : ℕ} (hkb : k + 1 ≤ b) (hbN : b ≤ N)
    (hkr : k < r) (hrn : r + n ≤ N + 1) {u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂' : ℕ → ℝ}
    (hAR : barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂
      ⊆ barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂') :
    (∫ ω in barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂,
        ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
          * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν)
      ≤ Real.exp (v₂ (k + 1)) ^ 2
        * ((∫ ω, Set.indicator
              (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂')
              (fun ω => ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                    (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
                  * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                      (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2)
              ω ∂ν)
          * ∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s₁ ω‖ ^ 2 ∂ν) := by
  classical
  haveI := hY.isProbabilityMeasure
  have hRm : MeasurableSet
      (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂') :=
    measurableSet_barrierEventPair (fun m => measurable_blockPair hY θ s₁ s₂ (m + r))
      n u₁' v₁' u₂' v₂'
  refine le_trans (setIntegral_normSq_pair_le_indicator hY θ hs₁ hs₂ hkb hbN hRm hAR) ?_
  have hfk : ⌊blockScale θ (k + 1)⌋₊ + 1 ≤ ⌊blockScale θ (N + 1)⌋₊ + 1 :=
    Nat.succ_le_succ (Nat.floor_le_floor (blockScale_mono θ (by omega)))
  have hae := ae_forall_norm_le_one_primesIco hY norm_le_one_steinhausLaw
    (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1)
  have hrestrict : ∀ ω : Ω',
      (∀ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1), ‖Y p ω‖ ≤ 1) →
      ∀ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1), ‖Y p ω‖ ≤ 1 := by
    intro ω hω p hp
    refine hω p ?_
    rw [mem_primesIco] at hp ⊢
    exact ⟨hp.1, hp.2.1, lt_of_lt_of_le hp.2.2 hfk⟩
  have hlowrw : ∀ ω : Ω', (∑ m ∈ Finset.range (k + 1),
        (2 * (∑ p ∈ primeBlockSub θ m,
              localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω))
          + 0 * ∑ p ∈ primeBlockSub θ m,
              localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω)))
      = 2 * ∑ m ∈ Finset.Ico 0 (k + 1), ∑ p ∈ primeBlockSub θ m,
          localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω) := by
    intro ω
    rw [← Finset.range_eq_Ico, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hform : (∫ ω, Set.indicator
        (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂')
        (fun ω => ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s₁ ω‖ ^ 2
            * (‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                  (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
              * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                  (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2))
            ω ∂ν)
      = ∫ ω, Set.indicator
            (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂')
            (fun ω => Real.exp (∑ m ∈ Finset.Ico (k + 1) (N + 1),
              (2 * (blockPair θ s₁ s₂ Y m ω).1 + 2 * (blockPair θ s₁ s₂ Y m ω).2))) ω
          * Real.exp (∑ m ∈ Finset.range (k + 1),
              (2 * (blockPair θ s₁ s₂ Y m ω).1 + 0 * (blockPair θ s₁ s₂ Y m ω).2)) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    by_cases hmem : ω ∈ barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂'
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      simp only [blockPair_fst, blockPair_snd]
      rw [hlowrw ω,
        normSq_randomEulerProductIco_eq_exp θ (Nat.zero_le (k + 1)) hs₁ (hrestrict ω hω),
        normSq_mul_normSq_randomEulerProductIco_eq_exp θ (by omega : k + 1 ≤ N + 1) hs₁ hs₂ hω]
      ring
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]
  rw [hform, integral_barrierHighProd_mul_lowBlocks (iIndepFun_blockPair hY θ s₁ s₂)
    (measurable_blockPair hY θ s₁ s₂) hkr hrn u₁' v₁' u₂' v₂' 2 0]
  have hQback : (∫ ω, Set.indicator
        (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂')
        (fun ω => Real.exp (∑ m ∈ Finset.Ico (k + 1) (N + 1),
          (2 * (blockPair θ s₁ s₂ Y m ω).1 + 2 * (blockPair θ s₁ s₂ Y m ω).2))) ω ∂ν)
      = ∫ ω, Set.indicator
            (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂')
            (fun ω => ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                  (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
                * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                    (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2)
            ω ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    by_cases hmem : ω ∈ barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂'
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      simp only [blockPair_fst, blockPair_snd]
      rw [normSq_mul_normSq_randomEulerProductIco_eq_exp θ (by omega : k + 1 ≤ N + 1)
        hs₁ hs₂ hω]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hPback : (∫ ω, Real.exp (∑ m ∈ Finset.range (k + 1),
        (2 * (blockPair θ s₁ s₂ Y m ω).1 + 0 * (blockPair θ s₁ s₂ Y m ω).2)) ∂ν)
      = ∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
          (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s₁ ω‖ ^ 2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    simp only [blockPair_fst, blockPair_snd]
    rw [hlowrw ω,
      normSq_randomEulerProductIco_eq_exp θ (Nat.zero_le (k + 1)) hs₁ (hrestrict ω hω)]
  rw [hQback, hPback]

lemma biUnion_primeBlockSub_Ico_eq_sdiff (θ : ℝ) {a b : ℕ} (hab : a ≤ b) :
    (Finset.Ico a b).biUnion (primeBlockSub θ)
      = primesBelowSub (⌊blockScale θ b⌋₊ + 1) \ primesBelowSub (⌊blockScale θ a⌋₊ + 1) := by
  classical
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hins : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hins, Finset.biUnion_insert, ih, primeBlockSub_eq_sdiff]
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, fun hc => h2 (primesBelowSub_floor_mono hab hc)⟩
      · exact ⟨primesBelowSub_floor_mono (Nat.le_succ b) h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hj : p ∈ primesBelowSub (⌊blockScale θ b⌋₊ + 1)
      · exact Or.inr ⟨hj, h2⟩
      · exact Or.inl ⟨h1, hj⟩

end RMF
end HarperUnit125
