import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortUnmask
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.MinorArc

/-!
The approximation argument is adapted from bebr2 in the Goldbach project,
MatomakiRadziwill2016ShortIntervalsAndMrtChowla/MainProof.lean, Apache-2.0,
revision e4d2f4d50e949d0054c5dc30eca2ed18ab1e05ce.
-/

namespace GranTwist

open Mr2016 Filter

private theorem arc_choice (H W α : ℝ) (hW : 0 < W) (hWH : W ≤ H) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ Int.gcd a q = 1 ∧
      (((q:ℝ) ≤ W ∧ |α - (a:ℝ) / (q:ℝ)| ≤ W / ((q:ℝ) * H)) ∨
        (W < (q:ℝ) ∧ (q:ℝ) ≤ H / W ∧ |α - (a:ℝ) / (q:ℝ)| ≤ 1 / (q:ℝ)^2)) := by
  have hH := hW.trans_le hWH
  obtain ⟨r, hr, hq⟩ := Real.exists_rat_abs_sub_le_and_den_le α
    (Nat.floor_pos.mpr ((one_le_div hW).mpr hWH))
  rw [Rat.cast_def] at hr
  have hq0 : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  refine ⟨r.num, r.den, r.den_pos, r.reduced, ?_⟩
  rcases le_or_gt (r.den:ℝ) W with h | h
  · refine Or.inl ⟨h, hr.trans ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := (div_lt_iff₀ hW).mp (Nat.lt_floor_add_one (H/W))
    linarith only [mul_le_mul_of_nonneg_right hh.le hq0.le]
  · have hqn : (r.den:ℝ) ≤ ⌊H / W⌋₊ := by exact_mod_cast hq
    refine Or.inr ⟨h, hqn.trans (Nat.floor_le (by positivity)), hr.trans ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hqn]) hq0.le

private theorem arc_scales (H₁ : ℝ) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧ ∀ H : ℝ, shortRange X H →
      H₁ ≤ H ∧ H ≤ X ∧ 0 < wPar H ∧ wPar H ≤ H := by
  have hw : ∀ᶠ H : ℝ in atTop, wPar H ≤ H := by
    filter_upwards [eventually_ge_atTop (1:ℝ),
      (isLittleO_log_rpow_rpow_atTop 20 (show (0:ℝ) < 1 by norm_num)).eventuallyLE] with H hH hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hH) _),
      Real.rpow_one, Real.norm_of_nonneg (by linarith : 0 ≤ H),
      ← Nat.cast_ofNat (n := 20), Real.rpow_natCast] at hr
    exact hr
  obtain ⟨V, hV⟩ := eventually_atTop.1 hw
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      ((eventually_ge_atTop (1:ℝ)).and ((eventually_ge_atTop H₁).and (eventually_ge_atTop V)))]
    with X hx hx'
  obtain ⟨hll, h₁, h₂⟩ := hx'
  refine ⟨hx, ?_⟩
  intro H hH
  have hH₀ : 1 < H := by linarith only [hH.1]
  have hllH : Real.log (Real.log X) ≤ H := by
    refine le_trans ?_ (hH.2.2.trans (Real.log_le_self (by linarith)))
    exact le_self_pow₀ hll (by norm_num)
  refine ⟨h₁.trans hllH, hH.2.1.trans ?_, pow_pos (Real.log_pos hH₀) _, ?_⟩
  · simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/100:ℝ) ≤ 1)
  · exact hV H (h₂.trans hllH)

theorem short_all (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, shortRange X H →
      ∀ T : ℝ, X ^ (21/20:ℝ) ≤ |T| → |T| ≤ X^4 →
      ∀ g : ℕ → ℂ, good g → primePhase g H T → ∀ α : ℝ,
        expL2 g ⌊X⌋₊ ⌊H⌋₊ α ≤ C * Real.log H ^ (-3/4 : ℝ) * H^2 * X := by
  obtain ⟨C, hC, hmajor⟩ := major_arcs hGRH
  obtain ⟨B, H₁, hB, _, hminor⟩ := minor_arcs
  refine ⟨C + B, by positivity, ?_⟩
  filter_upwards [hmajor, arc_scales H₁] with X hmaj hX
  intro H hH T hT hT' f hf hp α
  obtain ⟨hh, hHX, hw, hwH⟩ := hX.2 H hH
  have hX0 : 0 ≤ X := zero_le_one.trans hX.1
  have hl := Real.log_nonneg (show 1 ≤ H by linarith only [hH.1])
  obtain ⟨a, q, hq, hc, h | h⟩ := arc_choice H (wPar H) α hw hwH
  · refine (hmaj H hH T hT hT' f hf hp α a q hq h.1 hc h.2).trans ?_
    gcongr
    linarith
  · refine (hminor X H hh hHX f hf.1 hf.2 α a q h.1 h.2.1 hc h.2.2).trans ?_
    gcongr
    linarith

end GranTwist
