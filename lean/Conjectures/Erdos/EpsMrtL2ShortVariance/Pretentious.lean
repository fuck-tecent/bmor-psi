import Conjectures.Erdos.P1201

namespace MrtShortVariance

open Complex Filter Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical ComplexConjugate Topology

noncomputable section

def distanceSquared (f : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℝ :=
  squaredDistance f (mrtArchimedeanTwist t) N

def cosineDistance (N : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ primesUpTo N, (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ)

theorem continuous_distanceSquared (f : ℕ → ℂ) (N : ℕ) :
    Continuous (distanceSquared f N) := by
  unfold distanceSquared squaredDistance
  refine continuous_finsetSum _ fun p _ => ?_
  unfold mrtArchimedeanTwist
  fun_prop

theorem exists_distance_minimizer (f : ℕ → ℂ) (N : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t : ℝ, |t| ≤ R ∧ ∀ u : ℝ, |u| ≤ R → distanceSquared f N t ≤ distanceSquared f N u := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show -R ≤ R by linarith))
    (continuous_distanceSquared f N).continuousOn
  exact ⟨t, abs_le.mpr ht, fun u hu => hmin (abs_le.mp hu)⟩

private theorem re_twist_product (v w : ℝ) (p : ℕ) :
    (mrtArchimedeanTwist v p * conj (mrtArchimedeanTwist w p)).re =
      Real.cos ((v - w) * Real.log (p : ℝ)) := by
  have hphase :
      mrtArchimedeanTwist v p * conj (mrtArchimedeanTwist w p) =
        mrtArchimedeanTwist (v - w) p := by
    unfold mrtArchimedeanTwist
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub,
      sub_mul]
    push_cast
    ring
  rw [hphase, mrtArchimedeanTwist, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    Real.exp_zero, one_mul]

private theorem unit_defect_le (a b z : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hz : ‖z‖ ≤ 1) :
    1 - (a * conj b).re ≤ 2 * ((1 - (z * conj a).re) + (1 - (z * conj b).re)) := by
  have ha' : ‖a‖ ^ 2 = 1 := by rw [ha]; norm_num
  have hb' : ‖b‖ ^ 2 = 1 := by rw [hb]; norm_num
  have hz' := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.sq_norm, Complex.normSq_apply] at ha' hb' hz'
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith only [ha', hb', hz', sq_nonneg (2 * z.re - a.re - b.re),
    sq_nonneg (2 * z.im - a.im - b.im)]

theorem cosineDistance_le (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) (v w : ℝ) :
    cosineDistance N (v - w) ≤ 2 * (distanceSquared f N v + distanceSquared f N w) := by
  have hterm (p : ℕ) (hp : p ∈ primesUpTo N) :
      (1 - Real.cos ((v - w) * Real.log (p : ℝ))) / (p : ℝ) ≤
        2 * ((1 - (f p * conj (mrtArchimedeanTwist v p)).re) / (p : ℝ) +
          (1 - (f p * conj (mrtArchimedeanTwist w p)).re) / (p : ℝ)) := by
    rw [← re_twist_product, ← add_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact unit_defect_le _ _ _ (mrtArchimedeanTwist_norm _ _) (mrtArchimedeanTwist_norm _ _)
      (hf p (mem_filter.mp hp).2.pos)
  have hsum := sum_le_sum hterm
  simpa only [cosineDistance, distanceSquared, squaredDistance, ← mul_sum,
    sum_add_distrib] using hsum

theorem cosineDistance_le_of_minimizer (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ)
    {t₀ t : ℝ} (hmin : distanceSquared f N t₀ ≤ distanceSquared f N t) :
    cosineDistance N (t - t₀) ≤ 4 * distanceSquared f N t := by
  linarith only [cosineDistance_le f hf N t t₀, hmin]

theorem cosineDistance_ge_log_sub_zeta :
    ∃ C : ℝ, ∀ X : ℝ, max 2 (Real.exp 1) ≤ X → ∀ t : ℝ,
      Real.log (Real.log X) -
        Real.log ‖riemannZeta (((1 + 1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * I)‖ - C ≤
        cosineDistance ⌊X⌋₊ t := by
  obtain ⟨C, hC⟩ := characterDistance_ge_log_sub_L
  refine ⟨C, fun X hX t => ?_⟩
  have h := hC 1 (1 : DirichletCharacter ℂ 1) X hX t
  rw [DirichletCharacter.LFunction_modOne_eq, principalDistance_eq_cosine] at h
  have hprimes : primesUpTo ⌊X⌋₊ = (Icc 2 ⌊X⌋₊).filter Nat.Prime := by
    ext p
    simp only [primesUpTo, mem_filter, mem_range, mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.two_le, by omega⟩, h.2⟩,
      fun h => ⟨by omega, h.2⟩⟩
  simpa only [cosineDistance, hprimes] using h

theorem eventual_cosineDistance_of_zeta_bound {A a b : ℝ} (hab : a + b < 1)
    (hzeta : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X ^ A →
        ‖riemannZeta (((1 + 1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          C * (Real.log X) ^ a) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X ^ A →
      b * Real.log (Real.log X) ≤ cosineDistance ⌊X⌋₊ t := by
  obtain ⟨C, hC, hbound⟩ := hzeta
  obtain ⟨K, hK⟩ := cosineDistance_ge_log_sub_zeta
  have hgap : 0 < 1 - a - b := by linarith
  have hlogs := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
    ((Real.log C + K) / (1 - a - b))
  filter_upwards [hbound, hlogs, eventually_ge_atTop (max 2 (Real.exp 1))]
    with X hbound hlogs hX
  intro t ht htmax
  have hX0 : 0 < X := (by norm_num : (0 : ℝ) < 2).trans_le ((le_max_left _ _).trans hX)
  have hlog : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).mpr ((le_max_right _ _).trans hX)
  have hlog0 : 0 < Real.log X := by linarith
  let s : ℂ := ((1 + 1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * I
  have hs : 1 < s.re := by
    dsimp [s]
    simp only [ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul,
      sub_zero, add_zero]
    linarith [one_div_pos.mpr hlog0]
  have hpos := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs)
  have hl := Real.log_le_log hpos (hbound t ht htmax)
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hlog0 a).ne', Real.log_rpow hlog0] at hl
  have hg := (div_le_iff₀ hgap).mp hlogs
  change Real.log C + K ≤ Real.log (Real.log X) * (1 - a - b) at hg
  have hd := hK X hX t
  change Real.log ‖riemannZeta s‖ ≤ _ at hl
  change Real.log (Real.log X) - Real.log ‖riemannZeta s‖ - K ≤ _ at hd
  nlinarith only [hl, hg, hd]

end

end MrtShortVariance
