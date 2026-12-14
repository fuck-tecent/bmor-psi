import Conjectures.Tfc.Tf000.ReflectionDirection
import Conjectures.Tfc.Tf028.CriticalLogRadialOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The actual strict logarithmic reflection pairing

F045 / TF028, original Section 4, (4.4). The true full-space rows pay
absolute integrability before the halfspace partition. Strict same-side
distances and the actual radial density order make the paired integrand
nonnegative. A zero pairing would give a displaced reflection symmetry,
whose composition with the origin reflection makes a nonzero L1 function
periodic. The frozen generic translation theorem excludes that case.
The original maximizer consumer supplies all analytic inputs internally.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.CriticalLog
open HalfspacePolarization ReflectionMass

set_option maxHeartbeats 800000 in
/-- The halfspace identity includes genuine row and paired integrability;
the null-plane correction is paid by the frozen generic reflection law. -/
theorem logPotential_reflection_pairing {N : ℕ} {rho : Profile N}
    {n : Space N} (hn : ‖n‖ = 1) (t : ℝ) (a : Space N)
    (hrows : ∀ x : Space N,
      Integrable (fun y => (-Real.log ‖x - y‖) * rho y) (lebesgue N)) :
    Integrable (fun y =>
      (Real.log ‖a - y‖ - Real.log ‖reflection n t a - y‖) *
      (rho (reflection n t y) - rho y)) (lebesgue N) ∧
    logPotential rho a - logPotential rho (reflection n t a) =
      ∫ y in side n t,
        (Real.log ‖a - y‖ - Real.log ‖reflection n t a - y‖) *
          (rho (reflection n t y) - rho y) ∂lebesgue N := by
  let G : Profile N := fun y =>
    (-Real.log ‖a - y‖) * rho y -
      (-Real.log ‖reflection n t a - y‖) * rho y
  have hG : Integrable G (lebesgue N) :=
    (hrows a).sub (hrows (reflection n t a))
  have hGR : Integrable (fun y => G (reflection n t y)) (lebesgue N) := by
    exact ((reflection_measurePreserving n t).integrable_comp_emb
      (reflection_measurableEmbedding n t) (g := G)).mpr hG
  have hleft (y : Space N) : ‖a - reflection n t y‖ = ‖reflection n t a - y‖ := by
    have h := reflection_sub_norm n t (reflection n t a) y
    rw [reflection_involutive n t a] at h
    exact h
  have hright (y : Space N) :
      ‖reflection n t a - reflection n t y‖ = ‖a - y‖ :=
    reflection_sub_norm n t a y
  have hpoint (y : Space N) : G y + G (reflection n t y) =
      (Real.log ‖a - y‖ - Real.log ‖reflection n t a - y‖) *
        (rho (reflection n t y) - rho y) := by
    dsimp only [G]
    rw [hleft y, hright y]
    ring
  have hpaired : Integrable (fun y =>
      (Real.log ‖a - y‖ - Real.log ‖reflection n t a - y‖) *
        (rho (reflection n t y) - rho y)) (lebesgue N) :=
    (hG.add hGR).congr (Eventually.of_forall hpoint)
  have hwhole : logPotential rho a - logPotential rho (reflection n t a) =
      ∫ y, G y ∂lebesgue N := (integral_sub (hrows a) (hrows (reflection n t a))).symm
  have hsplit := reflected_halfspaceMass (N := N) (g := G) hG hn t
  change (∫ y in side n t, G (reflection n t y) ∂lebesgue N) =
    (∫ y, G y ∂lebesgue N) - (∫ y in side n t, G y ∂lebesgue N) at hsplit
  refine ⟨hpaired, ?_⟩
  calc
    logPotential rho a - logPotential rho (reflection n t a) =
        ∫ y, G y ∂lebesgue N := hwhole
    _ = (∫ y in side n t, G y ∂lebesgue N) +
        (∫ y in side n t, G (reflection n t y) ∂lebesgue N) := by
      linarith only [hsplit]
    _ = ∫ y in side n t, G y + G (reflection n t y) ∂lebesgue N :=
      (integral_add hG.integrableOn hGR.integrableOn).symm
    _ = ∫ y in side n t,
        (Real.log ‖a - y‖ - Real.log ‖reflection n t a - y‖) *
          (rho (reflection n t y) - rho y) ∂lebesgue N :=
      setIntegral_congr_ae (side_measurable n t)
        (Eventually.of_forall fun y _hy => hpoint y)

/-- A positive displaced plane reflects its outward side closer to the
origin. Actual radial order therefore supplies the density factor. -/
theorem CenteredRadial.reflection_density_order {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrad : CenteredRadial rho) (hcont : Continuous rho)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : 0 < t)
    {y : Space N} (hy : y ∈ side n t) : rho y ≤ rho (reflection n t y) := by
  have hgap := CriticalProfile.reflection_norm_sq_gap hn t y
  have hneg : 4 * (⟪n, y⟫_ℝ - t) * (-t) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr hy)) (neg_lt_zero.mpr ht)
  have hsq : ‖reflection n t y‖ ^ 2 < ‖y‖ ^ 2 := by linarith only [hgap, hneg]
  have hnorm : ‖reflection n t y‖ < ‖y‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact CenteredRadial.norm_order_of_continuous hN hrad hcont hnorm.le

/-- The two actual reflection symmetries would give a positive period.
The frozen L1 halfspace-mass limits rule out any nonzero integral. -/
theorem CenteredRadial.not_reflection_ae_pos {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrad : CenteredRadial rho) (hcont : Continuous rho)
    (h1 : Integrable rho (lebesgue N)) (hmass : 0 < ∫ x, rho x ∂lebesgue N)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : 0 < t) :
    ¬ (rho =ᵐ[lebesgue N] rho ∘ reflection n t) := by
  intro hsym
  have horigin : rho =ᵐ[lebesgue N] rho ∘ reflection n 0 :=
    Eventually.of_forall fun x =>
      congrFun (CenteredRadial.origin_reflection_of_continuous hN hrad hcont hn) x
  have href := (reflection_measurePreserving n 0).quasiMeasurePreserving.ae hsym
  have hinv : rho =ᵐ[lebesgue N] rho ∘ (fun x => x + (2 * t) • n) := by
    filter_upwards [horigin, href] with x hx hsx
    change rho x = rho (x + (2 * t) • n)
    change rho (reflection n 0 x) = rho (reflection n t (reflection n 0 x)) at hsx
    rw [ReflectionDirection.reflection_parallel_comp hn 0 t x] at hsx
    simp only [sub_zero] at hsx
    exact hx.trans hsx
  have hv : 0 < ⟪n, (2 * t) • n⟫_ℝ := by
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    exact mul_pos (by norm_num) ht
  have hzero := ReflectionDirection.integral_zero_of_translation_invariance h1 hv hinv
  exact hmass.ne' hzero

/-- Absolute reflection pairing proves the source strict potential law
on every axis, with singleton nullity paid from the original dimension. -/
theorem CenteredRadial.logPotential_axis_strict {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrad : CenteredRadial rho) (hcont : Continuous rho)
    (h1 : Integrable rho (lebesgue N)) (hmass : 0 < ∫ x, rho x ∂lebesgue N)
    (hrows : ∀ x : Space N,
      Integrable (fun y => (-Real.log ‖x - y‖) * rho y) (lebesgue N))
    {e : Space N} (he : ‖e‖ = 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    logPotential rho (b • e) < logPotential rho (a • e) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let t : ℝ := (a + b) / 2
  have ht : 0 < t := by dsimp only [t]; linarith only [ha, hab]
  have hheightA : ⟪e, a • e⟫_ℝ = a := by
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hheightB : ⟪e, b • e⟫_ℝ = b := by
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hB : b • e ∈ side e t := by
    change t < ⟪e, b • e⟫_ℝ
    rw [hheightB]
    dsimp only [t]
    linarith only [hab]
  have hRefA : reflection e t (a • e) = b • e := by
    rw [reflection_apply he, hheightA]
    have hcoefficient : 2 * (a - t) = a - b := by dsimp only [t]; ring
    rw [hcoefficient]
    module
  let P : Profile N := fun y =>
    (Real.log ‖a • e - y‖ - Real.log ‖b • e - y‖) *
      (rho (reflection e t y) - rho y)
  have hpaired : Integrable P (lebesgue N) ∧
      logPotential rho (a • e) - logPotential rho (b • e) =
        ∫ y in side e t, P y ∂lebesgue N := by
    simpa only [hRefA] using logPotential_reflection_pairing he t (a • e) hrows
  have hne : ∀ᵐ y ∂lebesgue N, y ≠ b • e := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (b • e)
  have hkernel (y : Space N) (hy : y ∈ side e t) (hneY : y ≠ b • e) :
      0 < Real.log ‖a • e - y‖ - Real.log ‖b • e - y‖ := by
    have hnorm := same_side_distance_lt_cross he hB hy
    have hcross : ‖b • e - reflection e t y‖ = ‖a • e - y‖ := by
      have h := reflection_sub_norm e t (a • e) y
      rw [hRefA] at h
      exact h
    rw [hcross] at hnorm
    have hpositive : 0 < ‖b • e - y‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hneY.symm)
    exact sub_pos.mpr (Real.log_lt_log hpositive hnorm)
  have horder (y : Space N) (hy : y ∈ side e t) :
      rho y ≤ rho (reflection e t y) :=
    CenteredRadial.reflection_density_order hN hrad hcont he ht hy
  have hPnonnegative : 0 ≤ᵐ[(lebesgue N).restrict (side e t)] P := by
    apply (ae_restrict_iff' (side_measurable e t)).mpr
    filter_upwards [hne] with y hyne hy
    change 0 ≤ (Real.log ‖a • e - y‖ - Real.log ‖b • e - y‖) *
      (rho (reflection e t y) - rho y)
    exact mul_nonneg (hkernel y hy hyne).le (sub_nonneg.mpr (horder y hy))
  have hPpositive : 0 < ∫ y in side e t, P y ∂lebesgue N := by
    have hPzeroOrPositive : 0 ≤ ∫ y in side e t, P y ∂lebesgue N :=
      integral_nonneg_of_ae hPnonnegative
    by_contra hnot
    have hzero : (∫ y in side e t, P y ∂lebesgue N) = 0 :=
      le_antisymm (le_of_not_gt hnot) hPzeroOrPositive
    have hzeroAE : P =ᵐ[(lebesgue N).restrict (side e t)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hPnonnegative hpaired.1.integrableOn).mp hzero
    have hside : ∀ᵐ y ∂lebesgue N, y ∈ side e t → rho y = rho (reflection e t y) := by
      apply (ae_restrict_iff' (side_measurable e t)).mp
      filter_upwards [hzeroAE, ae_restrict_of_ae hne,
        ae_restrict_mem (side_measurable e t)] with y hzy hyne hy
      change (Real.log ‖a • e - y‖ - Real.log ‖b • e - y‖) *
        (rho (reflection e t y) - rho y) = 0 at hzy
      have hsub : rho (reflection e t y) - rho y = 0 :=
        (mul_eq_zero.mp hzy).resolve_left (ne_of_gt (hkernel y hy hyne))
      exact (sub_eq_zero.mp hsub).symm
    have hsideIntegral : (∫ y in side e t, rho y ∂lebesgue N) =
        ∫ y in side e t, rho (reflection e t y) ∂lebesgue N :=
      setIntegral_congr_ae (side_measurable e t) hside
    have hreflected := reflected_halfspaceMass h1 he t
    change (∫ y in side e t, rho (reflection e t y) ∂lebesgue N) =
      (∫ y, rho y ∂lebesgue N) - (∫ y in side e t, rho y ∂lebesgue N) at hreflected
    have hbalance : halfspaceMass rho e t = (∫ y, rho y ∂lebesgue N) / 2 := by
      change (∫ y in side e t, rho y ∂lebesgue N) = _
      linarith only [hsideIntegral, hreflected]
    have hsym : rho =ᵐ[lebesgue N] rho ∘ reflection e t :=
      ae_reflection_of_balanced_oneSidedOrder h1 he t
        (Or.inr (Eventually.of_forall horder)) hbalance
    exact (CenteredRadial.not_reflection_ae_pos hN hrad hcont h1 hmass he ht) hsym
  linarith only [hpaired.2, hPpositive]

/-- The actual source maximizer supplies all rows, mass and continuity.
No conditional strict potential or assumed support is imported. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_potential_axis_strict
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) (hrad : CenteredRadial rho)
    {e : Space N} (he : ‖e‖ = 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    logPotential (logContinuousRepresentative N beta rho) (b • e) <
      logPotential (logContinuousRepresentative N beta rho) (a • e) := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  have hAE : rho =ᵐ[lebesgue N] eta := hmax.logContinuousRepresentative_ae hN hb
  have hmeta : IsGlobalMaximizer N beta eta := hmax.congr_ae hAE
  have hradEta : CenteredRadial eta :=
    CenteredRadial.logContinuousRepresentative hN hb hrad hmax
  have hcont : Continuous eta := hmax.logContinuousRepresentative_continuous hN hb
  have h1 : Integrable eta (lebesgue N) := memLp_one_iff_integrable.mp hmeta.1.memLp_one
  have hmass : 0 < ∫ x, eta x ∂lebesgue N := by rw [hmeta.1.mass]; norm_num
  have hrows : ∀ x : Space N,
      Integrable (fun y => (-Real.log ‖x - y‖) * eta y) (lebesgue N) :=
    (hmeta.1.logPotential_data hN hb hmeta.2.1).2.1
  exact CenteredRadial.logPotential_axis_strict hN hradEta hcont h1 hmass hrows he ha hab

end TfcTf000.CriticalLog
