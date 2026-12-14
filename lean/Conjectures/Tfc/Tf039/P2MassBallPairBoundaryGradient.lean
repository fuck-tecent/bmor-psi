import Conjectures.Tfc.Tf039.P2MassBallPairCurvature
import Conjectures.Tfc.Tf039.P2MassBallPairGlobalCalculus
import Conjectures.Tfc.Tf039.P2MassBallPairTail

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Actual non-lens interaction and its affine time consumers

The true tail set is empty when R+r<=1. If R>=r+1, its actual near set
equals the already checked total near set, hence the genuine interaction is
1-R^(-n). Actual product symmetry gives the other containment case. These
three configurations exhaust the positive quadrant outside the strict lens.
The paid inverse-volume ballRadius identity turns each strict non-lens case
into a genuinely affine time function, for every ambient n>=1 including one.
No interaction formula/derivative premise or global convexity is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem ballPairInteraction_eq_zero_of_sum_le (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hsum : R + r ≤ 1) :
    ballPairInteraction N R r = 0 := by
  have he : ballPairClosedTailSet N R r = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    change (z.1 ∈ Metric.ball (0 : Space N) R ∧
      z.2 ∈ Metric.ball (0 : Space N) r) ∧ ¬‖z.1 - z.2‖ < 1 at hz
    have hx : ‖z.1‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1.1
    have hy : ‖z.2‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1.2
    have hnorm : ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      simpa only [norm_neg, sub_eq_add_neg] using norm_add_le z.1 (-z.2)
    exact hz.2 (by linarith)
  unfold ballPairInteraction
  rw [he]
  simp

theorem ballPairInteraction_eq_one_sub_inv_of_contains (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hcover : r + 1 ≤ R) :
    ballPairInteraction N R r = 1 - (R ^ N)⁻¹ := by
  have he : ballPairNearSet N R r = ballPairNearSet N (r + 1) r := by
    ext z
    constructor
    · intro hz
      change (z.1 ∈ Metric.ball (0 : Space N) R ∧
        z.2 ∈ Metric.ball (0 : Space N) r) ∧ ‖z.1 - z.2‖ < 1 at hz
      have hy : ‖z.2‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1.2
      have hnorm : ‖z.1‖ ≤ ‖z.1 - z.2‖ + ‖z.2‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z.1 - z.2) z.2
      have hx : z.1 ∈ Metric.ball (0 : Space N) (r + 1) := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      exact ⟨⟨hx, hz.1.2⟩, hz.2⟩
    · intro hz
      exact ⟨⟨Metric.ball_subset_ball hcover hz.1.1, hz.1.2⟩, hz.2⟩
  rw [ballPairInteraction_eq_one_sub_near hR hr, he, ballPairNear_total hr,
    ball_real_mass hR, ball_real_mass hr]
  field_simp [(unitBallMass_pos N).ne', pow_ne_zero N hR.ne', pow_ne_zero N hr.ne'] <;> ring

theorem ballPairInteraction_eq_one_sub_inv_of_second_contains (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hcover : R + 1 ≤ r) :
    ballPairInteraction N R r = 1 - (r ^ N)⁻¹ := by
  rw [ballPairInteraction_symm N R r]
  exact ballPairInteraction_eq_one_sub_inv_of_contains N hr hR hcover

theorem ballPairLensDomain_compl_iff {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (R, r) ∉ ballPairLensDomain ↔ R + r ≤ 1 ∨ r + 1 ≤ R ∨ R + 1 ≤ r := by
  constructor
  · intro hn
    by_cases hs : R + r ≤ 1
    · exact Or.inl hs
    by_cases hl : r + 1 ≤ R
    · exact Or.inr (Or.inl hl)
    by_cases hh : R + 1 ≤ r
    · exact Or.inr (Or.inr hh)
    exact False.elim (hn ⟨hR, hr, abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩)
  · rintro (hs | hl | hh) h
    · have ha := (abs_lt.mp h.2.2.1).1
      linarith
    · linarith [h.2.2.2]
    · have ha := (abs_lt.mp h.2.2.1).2
      linarith

theorem ballRadius_inv_pow {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    (ballRadius N a ^ N)⁻¹ = unitBallMass N * a := by
  have h := ballRadius_ball_mass hN ha
  rw [ball_real_mass (ballRadius_pos ha)] at h
  have hm : unitBallMass N * ballRadius N a ^ N * a = 1 := by
    rw [mul_comm (unitBallMass N) (ballRadius N a ^ N), h, inv_mul_cancel₀ ha.ne']
  field_simp [pow_ne_zero N (ballRadius_pos ha).ne']
  nlinarith only [hm]

private theorem affine_input_hasDerivAt (a0 a1 t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 - s) * a0 + s * a1) (a1 - a0) t := by
  have h := ((hasDerivAt_id t).const_sub 1).mul_const a0
    |>.add ((hasDerivAt_id t).mul_const a1)
  apply h.congr_deriv
  simp only [id_eq, one_mul]
  ring

theorem affineBallPair_hasDerivAt_zero_of_sum_lt {N : ℕ} (hN : 1 ≤ N)
    {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hsum : affineBallRadius N a0 a1 t + affineBallRadius N b0 b1 t < 1) :
    HasDerivAt (affineBallPair N a0 a1 b0 b1) 0 t := by
  have hA := affine_input_hasDerivAt a0 a1 t
  have hB := affine_input_hasDerivAt b0 b1 t
  have hR := ballRadius_affine_hasDerivAt hN ha
  have hr := ballRadius_affine_hasDerivAt hN hb
  have he : affineBallPair N a0 a1 b0 b1 =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [hA.continuousAt.tendsto.eventually (eventually_gt_nhds ha),
      hB.continuousAt.tendsto.eventually (eventually_gt_nhds hb),
      (hR.continuousAt.add hr.continuousAt).tendsto.eventually
        (eventually_lt_nhds hsum)] with s hsA hsB hsSum
    exact ballPairInteraction_eq_zero_of_sum_le N (ballRadius_pos hsA)
      (ballRadius_pos hsB) hsSum.le
  exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he

theorem affineBallPair_hasDerivAt_of_contains {N : ℕ} (hN : 1 ≤ N)
    {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hcover : affineBallRadius N b0 b1 t + 1 < affineBallRadius N a0 a1 t) :
    HasDerivAt (affineBallPair N a0 a1 b0 b1)
      (-unitBallMass N * (a1 - a0)) t := by
  have hA := affine_input_hasDerivAt a0 a1 t
  have hB := affine_input_hasDerivAt b0 b1 t
  have hR := ballRadius_affine_hasDerivAt hN ha
  have hr := ballRadius_affine_hasDerivAt hN hb
  let U : Set (ℝ × ℝ) := {z | z.2 + 1 < z.1}
  have hU : IsOpen U := isOpen_lt (continuous_snd.add continuous_const) continuous_fst
  have he : affineBallPair N a0 a1 b0 b1 =ᶠ[𝓝 t]
      (fun s => 1 - unitBallMass N * ((1 - s) * a0 + s * a1)) := by
    filter_upwards [hA.continuousAt.tendsto.eventually (eventually_gt_nhds ha),
      hB.continuousAt.tendsto.eventually (eventually_gt_nhds hb),
      (hR.continuousAt.prodMk hr.continuousAt).tendsto.eventually
        (hU.mem_nhds hcover)] with s hsA hsB hsCover
    change ballPairInteraction N (ballRadius N ((1 - s) * a0 + s * a1))
      (ballRadius N ((1 - s) * b0 + s * b1)) = _
    rw [ballPairInteraction_eq_one_sub_inv_of_contains N (ballRadius_pos hsA)
      (ballRadius_pos hsB) hsCover.le, ballRadius_inv_pow hN hsA]
  have hmodel := (hA.const_mul (unitBallMass N)).const_sub 1
  apply (hmodel.congr_of_eventuallyEq he).congr_deriv
  ring

theorem affineBallPair_hasDerivAt_of_second_contains {N : ℕ} (hN : 1 ≤ N)
    {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hcover : affineBallRadius N a0 a1 t + 1 < affineBallRadius N b0 b1 t) :
    HasDerivAt (affineBallPair N a0 a1 b0 b1)
      (-unitBallMass N * (b1 - b0)) t := by
  have hs : affineBallPair N a0 a1 b0 b1 = affineBallPair N b0 b1 a0 a1 := by
    funext s
    exact ballPairInteraction_symm N _ _
  rw [hs]
  exact affineBallPair_hasDerivAt_of_contains hN hb ha hcover

end TfcTf000.P2Mass
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Actual closed non-lens gradients and continuous affine first variation

The globally checked physical derivative is compared to genuine geometric
formulas on a radius half-neighborhood. Unique differentiation on Iic/Ici
pays the values even at lens boundaries. The resulting actual affine time
derivative is continuous on the positive-input domain and takes only three
constant values outside the strict lens. Ambient dimension is N+1>=1.
These are kernel geometry derivatives, not energy endpoint stationarity.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem globalBallPairRadiusGradient_eq_zero_of_sum_le (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hsum : R + r ≤ 1) :
    globalBallPairRadiusGradient N R r = 0 := by
  have he : (fun s => ballPairInteraction (N + 1) s r) =ᶠ[𝓝[Iic R] R]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hR),
      (show ∀ᶠ s : ℝ in 𝓝[Iic R] R, s ∈ Iic R from self_mem_nhdsWithin)] with s hs hsR
    change s ≤ R at hsR
    exact ballPairInteraction_eq_zero_of_sum_le (N + 1) hs hr (by linarith)
  have hd : HasDerivWithinAt (fun s => ballPairInteraction (N + 1) s r) 0 (Iic R) R :=
    (hasDerivAt_const R (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq he
      (ballPairInteraction_eq_zero_of_sum_le (N + 1) hR hr hsum)
  exact (uniqueDiffWithinAt_Iic R).eq_deriv (Iic R)
    (ballPairInteraction_hasDerivAt_radius_positive N hR hr).hasDerivWithinAt hd

theorem globalBallPairRadiusGradient_eq_zero_of_second_contains (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hcover : R + 1 ≤ r) :
    globalBallPairRadiusGradient N R r = 0 := by
  have he : (fun s => ballPairInteraction (N + 1) s r) =ᶠ[𝓝[Iic R] R]
      (fun _ => 1 - (r ^ (N + 1))⁻¹) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hR),
      (show ∀ᶠ s : ℝ in 𝓝[Iic R] R, s ∈ Iic R from self_mem_nhdsWithin)] with s hs hsR
    change s ≤ R at hsR
    exact ballPairInteraction_eq_one_sub_inv_of_second_contains (N + 1) hs hr (by linarith)
  have hd : HasDerivWithinAt (fun s => ballPairInteraction (N + 1) s r) 0 (Iic R) R :=
    (hasDerivAt_const R (1 - (r ^ (N + 1))⁻¹)).hasDerivWithinAt.congr_of_eventuallyEq he
      (ballPairInteraction_eq_one_sub_inv_of_second_contains (N + 1) hR hr hcover)
  exact (uniqueDiffWithinAt_Iic R).eq_deriv (Iic R)
    (ballPairInteraction_hasDerivAt_radius_positive N hR hr).hasDerivWithinAt hd

theorem globalBallPairRadiusGradient_eq_of_contains (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hcover : r + 1 ≤ R) :
    globalBallPairRadiusGradient N R r = ((N + 1 : ℕ) : ℝ) / R ^ (N + 2) := by
  have hp : HasDerivAt (fun s : ℝ => s ^ (N + 1))
      (((N + 1 : ℕ) : ℝ) * R ^ N) R := by
    simpa only [id_eq, Nat.add_sub_cancel, mul_one] using! (hasDerivAt_id R).fun_pow (N + 1)
  have hm : HasDerivAt (fun s : ℝ => 1 - (s ^ (N + 1))⁻¹)
      (((N + 1 : ℕ) : ℝ) / R ^ (N + 2)) R := by
    apply ((hp.inv (pow_ne_zero (N + 1) hR.ne')).const_sub 1).congr_deriv
    simp only [neg_div, neg_neg]
    simp only [pow_succ]
    field_simp [hR.ne', pow_ne_zero N hR.ne'] <;> ring
  have hd : HasDerivWithinAt (fun s => ballPairInteraction (N + 1) s r)
      (((N + 1 : ℕ) : ℝ) / R ^ (N + 2)) (Ici R) R :=
    hm.hasDerivWithinAt.congr_of_mem
      (fun s hs => ballPairInteraction_eq_one_sub_inv_of_contains (N + 1)
        (hR.trans_le hs) hr (hcover.trans hs)) self_mem_Ici
  exact (uniqueDiffWithinAt_Ici R).eq_deriv (Ici R)
    (ballPairInteraction_hasDerivAt_radius_positive N hR hr).hasDerivWithinAt hd

def affineBallPairGlobalGradient (N : ℕ) (a0 a1 b0 b1 t : ℝ) : ℝ :=
  globalBallPairRadiusGradient N (affineBallRadius (N + 1) a0 a1 t)
      (affineBallRadius (N + 1) b0 b1 t) *
    (-(unitBallMass (N + 1) * (a1 - a0) / ((N + 1 : ℕ) : ℝ)) *
      affineBallRadius (N + 1) a0 a1 t ^ (N + 2)) +
  globalBallPairRadiusGradient N (affineBallRadius (N + 1) b0 b1 t)
      (affineBallRadius (N + 1) a0 a1 t) *
    (-(unitBallMass (N + 1) * (b1 - b0) / ((N + 1 : ℕ) : ℝ)) *
      affineBallRadius (N + 1) b0 b1 t ^ (N + 2))

theorem affineBallPair_hasDerivAt_positive (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1) :
    HasDerivAt (affineBallPair (N + 1) a0 a1 b0 b1)
      (affineBallPairGlobalGradient N a0 a1 b0 b1 t) t := by
  exact ballPairInteraction_path_hasDerivAt_positive N
    (ballRadius_affine_hasDerivAt (by omega) ha)
    (ballRadius_affine_hasDerivAt (by omega) hb) (ballRadius_pos ha) (ballRadius_pos hb)

theorem affineBallPairGlobalGradient_continuousAt (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1) :
    ContinuousAt (affineBallPairGlobalGradient N a0 a1 b0 b1) t := by
  have hR : ContinuousAt (affineBallRadius (N + 1) a0 a1) t :=
    (ballRadius_affine_hasDerivAt (by omega) ha).continuousAt
  have hr : ContinuousAt (affineBallRadius (N + 1) b0 b1) t :=
    (ballRadius_affine_hasDerivAt (by omega) hb).continuousAt
  have hz : (affineBallRadius (N + 1) a0 a1 t, affineBallRadius (N + 1) b0 b1 t) ∈
      ballPairPositiveDomain := ⟨ballRadius_pos ha, ballRadius_pos hb⟩
  have hs : (affineBallRadius (N + 1) b0 b1 t, affineBallRadius (N + 1) a0 a1 t) ∈
      ballPairPositiveDomain := ⟨ballRadius_pos hb, ballRadius_pos ha⟩
  have hg₁ := (globalBallPairRadiusGradient_continuousOn_positive N).continuousAt
    (ballPairPositiveDomain_isOpen.mem_nhds hz)
  have hg₂ := (globalBallPairRadiusGradient_continuousOn_positive N).continuousAt
    (ballPairPositiveDomain_isOpen.mem_nhds hs)
  have hc₁ : ContinuousAt (fun s => globalBallPairRadiusGradient N
      (affineBallRadius (N + 1) a0 a1 s) (affineBallRadius (N + 1) b0 b1 s)) t :=
    ContinuousAt.comp (f := fun s : ℝ =>
      (affineBallRadius (N + 1) a0 a1 s, affineBallRadius (N + 1) b0 b1 s))
      (x := t) hg₁ (hR.prodMk hr)
  have hc₂ : ContinuousAt (fun s => globalBallPairRadiusGradient N
      (affineBallRadius (N + 1) b0 b1 s) (affineBallRadius (N + 1) a0 a1 s)) t :=
    ContinuousAt.comp (f := fun s : ℝ =>
      (affineBallRadius (N + 1) b0 b1 s, affineBallRadius (N + 1) a0 a1 s))
      (x := t) hg₂ (hr.prodMk hR)
  exact (hc₁.mul (continuousAt_const.mul (hR.pow (N + 2)))).add
    (hc₂.mul (continuousAt_const.mul (hr.pow (N + 2))))

theorem affineBallPair_deriv_continuousAt (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1) :
    ContinuousAt (deriv (affineBallPair (N + 1) a0 a1 b0 b1)) t := by
  have hcA : ContinuousAt (fun s : ℝ => (1 - s) * a0 + s * a1) t := by fun_prop
  have hcB : ContinuousAt (fun s : ℝ => (1 - s) * b0 + s * b1) t := by fun_prop
  apply (affineBallPairGlobalGradient_continuousAt N ha hb).congr_of_eventuallyEq
  filter_upwards [hcA.tendsto.eventually (eventually_gt_nhds ha),
    hcB.tendsto.eventually (eventually_gt_nhds hb)] with s hsA hsB
  exact (affineBallPair_hasDerivAt_positive N hsA hsB).deriv

theorem affineBallPair_deriv_eq_zero_of_sum_le (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hsum : affineBallRadius (N + 1) a0 a1 t + affineBallRadius (N + 1) b0 b1 t ≤ 1) :
    deriv (affineBallPair (N + 1) a0 a1 b0 b1) t = 0 := by
  rw [(affineBallPair_hasDerivAt_positive N ha hb).deriv]
  unfold affineBallPairGlobalGradient
  dsimp only [affineBallRadius] at hsum ⊢
  rw [globalBallPairRadiusGradient_eq_zero_of_sum_le N (ballRadius_pos ha)
    (ballRadius_pos hb) hsum,
    globalBallPairRadiusGradient_eq_zero_of_sum_le N (ballRadius_pos hb)
      (ballRadius_pos ha) (by linarith)]
  simp

theorem affineBallPair_deriv_eq_of_contains (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hcover : affineBallRadius (N + 1) b0 b1 t + 1 ≤ affineBallRadius (N + 1) a0 a1 t) :
    deriv (affineBallPair (N + 1) a0 a1 b0 b1) t = -unitBallMass (N + 1) * (a1 - a0) := by
  rw [(affineBallPair_hasDerivAt_positive N ha hb).deriv]
  unfold affineBallPairGlobalGradient
  dsimp only [affineBallRadius] at hcover ⊢
  rw [globalBallPairRadiusGradient_eq_of_contains N (ballRadius_pos ha)
    (ballRadius_pos hb) hcover,
    globalBallPairRadiusGradient_eq_zero_of_second_contains N (ballRadius_pos hb)
      (ballRadius_pos ha) hcover]
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn, pow_ne_zero (N + 2) (ballRadius_pos ha).ne'] <;> ring

theorem affineBallPair_deriv_eq_of_second_contains (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hcover : affineBallRadius (N + 1) a0 a1 t + 1 ≤ affineBallRadius (N + 1) b0 b1 t) :
    deriv (affineBallPair (N + 1) a0 a1 b0 b1) t = -unitBallMass (N + 1) * (b1 - b0) := by
  have hs : affineBallPair (N + 1) a0 a1 b0 b1 = affineBallPair (N + 1) b0 b1 a0 a1 := by
    funext s
    exact ballPairInteraction_symm (N + 1) _ _
  rw [hs]
  exact affineBallPair_deriv_eq_of_contains N hb ha hcover

theorem affineBallPair_deriv_mem_nonlens_levels (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hnlens : (affineBallRadius (N + 1) a0 a1 t, affineBallRadius (N + 1) b0 b1 t) ∉
      ballPairLensDomain) :
    deriv (affineBallPair (N + 1) a0 a1 b0 b1) t ∈
      ({0, -unitBallMass (N + 1) * (a1 - a0),
        -unitBallMass (N + 1) * (b1 - b0)} : Set ℝ) := by
  rcases (ballPairLensDomain_compl_iff (ballRadius_pos ha) (ballRadius_pos hb)).mp hnlens with
    hs | hl | hh
  · change _ = 0 ∨ _ = _ ∨ _ = _
    exact Or.inl (affineBallPair_deriv_eq_zero_of_sum_le N ha hb hs)
  · change _ = 0 ∨ _ = _ ∨ _ = _
    exact Or.inr (Or.inl (affineBallPair_deriv_eq_of_contains N ha hb hl))
  · change _ = 0 ∨ _ = _ ∨ _ = _
    exact Or.inr (Or.inr (affineBallPair_deriv_eq_of_second_contains N ha hb hh))

end TfcTf000.P2Mass
end
end
