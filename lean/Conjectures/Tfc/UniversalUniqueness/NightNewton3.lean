import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightNewton1
import Conjectures.Tfc.UniversalUniqueness.NightNewton2
import Conjectures.Tfc.Tf000.BoundaryScalar
import Conjectures.Tfc.Tf004.OriginalRepresentatives

-- TF002 Newton uniqueness, sharing the radial setup with TF006.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInverseEquation

open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadial TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonMonotonicity TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius

def inverseSpeed (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ :=
  -deriv (rayPotential params u theta) (inverseRadius params u theta t)

def inverseMass (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ :=
  (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) * inverseSpeed params u theta t

private theorem interior_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < t ∧ 0 < inverseRadius params u theta t ∧
      (params.p < 2 ∨ inverseRadius params u theta t < w.supportRadius) := by
  by_cases hp2 : params.p < 2
  · have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
    exact ⟨ht0, ground_inverseRadius_pos hu w theta ht0 htA, Or.inl hp2⟩
  · have hpc := le_of_not_gt hp2
    have htc : compactLevel params < t := by simpa only [sourceLevel, if_neg hp2] using ht
    have ht0 := (ground_compact_level_pos hu w hpc theta).trans htc
    exact ⟨ht0, ground_inverseRadius_pos hu w theta ht0 htA,
      Or.inr (ground_inverseRadius_lt_support hu hN ha w hpc theta htc htA)⟩

theorem ground_inverseSpeed_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseSpeed params u theta t :=
  neg_pos.mpr (ground_potential_deriv_neg hu hN ha w theta
    (ground_inverseRadius_pos hu w theta ht htA))

theorem ground_inverseRadius_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseRadius params u theta) (-1 / inverseSpeed params u theta t) t := by
  apply (ground_inverseRadius_hasStrictDerivAt hu hN ha w theta ht htA).hasDerivAt.congr_deriv
  simp only [inverseSpeed, div_neg, neg_div, one_div, neg_neg]

theorem ground_inverseSpeed_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseSpeed params u theta)
      (((params.N : ℝ) - 1) / inverseRadius params u theta t -
        sourceReaction params t / inverseSpeed params u theta t) t := by
  have hi := interior_inputs hu hN ha w theta ht htA
  have hd := ground_hasDerivAt_deriv_reaction hu hN ha w theta hi.2.1 hi.2.2
  have hir := ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA
  have heq : potential params u (inverseRadius params u theta t • theta.1) = t :=
    (ground_inverseRadius_mem_and_right hu w theta hi.1 htA.le).2
  have hn : deriv (rayPotential params u theta) (inverseRadius params u theta t) < 0 :=
    ground_potential_deriv_neg hu hN ha w theta hi.2.1
  apply (hd.neg.comp t hir).congr_deriv
  change -(-((params.N : ℝ) - 1) / inverseRadius params u theta t *
      deriv (rayPotential params u theta) (inverseRadius params u theta t) -
      sourceReaction params (potential params u (inverseRadius params u theta t • theta.1))) *
      (-1 / inverseSpeed params u theta t) = _
  rw [heq]
  simp only [inverseSpeed]
  field_simp [hn.ne, hi.2.1.ne'] <;> ring

theorem ground_inverseRadius_hasDerivAt_deriv {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (deriv (inverseRadius params u theta))
      (((params.N : ℝ) - 1) / inverseRadius params u theta t *
          (deriv (inverseRadius params u theta) t) ^ 2 +
        sourceReaction params t * (deriv (inverseRadius params u theta) t) ^ 3) t := by
  have hi := interior_inputs hu hN ha w theta ht htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta hi.1 htA
  have hg := (hasDerivAt_const t (-1 : ℝ)).div
    (ground_inverseSpeed_hasDerivAt hu hN ha w theta ht htA) hw.ne'
  have hc :
      (0 * inverseSpeed params u theta t - (-1) *
        (((params.N : ℝ) - 1) / inverseRadius params u theta t -
          sourceReaction params t / inverseSpeed params u theta t)) /
          (inverseSpeed params u theta t) ^ 2 =
      ((params.N : ℝ) - 1) / inverseRadius params u theta t *
          (deriv (inverseRadius params u theta) t) ^ 2 +
        sourceReaction params t * (deriv (inverseRadius params u theta) t) ^ 3 := by
    rw [(ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA).deriv]
    field_simp [hw.ne', hi.2.1.ne'] <;> ring
  apply (hg.congr_deriv hc).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hi.1, Iio_mem_nhds htA] with s hs hsA
  exact (ground_inverseRadius_hasDerivAt hu hN ha w theta (mem_Ioi.mp hs) (mem_Iio.mp hsA)).deriv

theorem ground_inverseRadius_ode {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    deriv (deriv (inverseRadius params u theta)) t =
      ((params.N : ℝ) - 1) / inverseRadius params u theta t *
          (deriv (inverseRadius params u theta) t) ^ 2 +
        sourceReaction params t * (deriv (inverseRadius params u theta) t) ^ 3 :=
  (ground_inverseRadius_hasDerivAt_deriv hu hN ha w theta ht htA).deriv

theorem ground_inverseMass_eq_actualMass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    inverseMass params u theta t =
      radialMass params.N (fun s => |w.radial s| ^ params.p) (inverseRadius params u theta t) := by
  have hr := ground_inverseRadius_pos hu w theta ht htA
  change (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) *
    -deriv (fun r : ℝ => potential params u (r • theta.1)) (inverseRadius params u theta t) = _
  rw [solution_potential_deriv hu.isSolution hu.isAdmissible hN ha w theta hr]
  field_simp [(Real.rpow_pos_of_pos hr ((params.N : ℝ) - 1)).ne'] <;> ring

theorem ground_inverseMass_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseMass params u theta t := by
  rw [ground_inverseMass_eq_actualMass hu hN ha w theta ht htA]
  exact ground_radialMass_pos hu hN w (ground_inverseRadius_pos hu w theta ht htA)

theorem ground_inverseMass_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseMass params u theta)
      (-sourceReaction params t / (inverseSpeed params u theta t) ^ 2 *
        inverseMass params u theta t) t := by
  have hi := interior_inputs hu hN ha w theta ht htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta hi.1 htA
  have hr := ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA
  have hp := hr.rpow_const (p := (params.N : ℝ) - 1) (Or.inl hi.2.1.ne')
  apply (hp.mul (ground_inverseSpeed_hasDerivAt hu hN ha w theta ht htA)).congr_deriv
  change ((-1 / inverseSpeed params u theta t) * ((params.N : ℝ) - 1) *
      (inverseRadius params u theta t) ^ (((params.N : ℝ) - 1) - 1)) * inverseSpeed params u theta t +
      (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) *
        (((params.N : ℝ) - 1) / inverseRadius params u theta t -
          sourceReaction params t / inverseSpeed params u theta t) = _
  rw [Real.rpow_sub hi.2.1, Real.rpow_one]
  simp only [inverseMass]
  field_simp [hw.ne', hi.2.1.ne'] <;> ring

theorem ground_inverseMass_log_deriv {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    deriv (inverseMass params u theta) t / inverseMass params u theta t =
      -sourceReaction params t / (inverseSpeed params u theta t) ^ 2 := by
  have hi := interior_inputs hu hN ha w theta ht htA
  have hm := ground_inverseMass_pos hu hN ha w theta hi.1 htA
  rw [(ground_inverseMass_hasDerivAt hu hN ha w theta ht htA).deriv]
  exact mul_div_cancel_right₀ _ hm.ne'

end TfcTf000.NewtonInverseEquation
end

noncomputable section

namespace TfcTf000.NewtonPohozaev

def amplitudePrimitive (p q s : ℝ) : ℝ :=
  (2 - p) / 2 * s ^ 2 + (q - p) / q * s ^ q

def radialJ (N : ℝ) (V w H K : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ N * (w r ^ 2 / 2 + H (V r)) - N * r ^ (N - 1) * w r * K (V r)

def levelY (N : ℝ) (r w H K : ℝ → ℝ) (t : ℝ) : ℝ :=
  r t * w t / 2 + r t * H t / w t - N * K t

theorem amplitudePrimitive_hasDerivAt {p q s : ℝ} (hs : 0 < s) (hq : q ≠ 0) :
    HasDerivAt (amplitudePrimitive p q)
      ((2 - p) * s + (q - p) * s ^ (q - 1)) s := by
  have h := (((hasDerivAt_id s).pow 2).const_mul ((2 - p) / 2)).add
    ((Real.hasDerivAt_rpow_const (x := s) (p := q) (Or.inl hs.ne')).const_mul ((q - p) / q))
  apply h.congr_deriv
  simp only [id_eq, pow_one, mul_one]
  field_simp [hq]
  <;> ring

theorem amplitudePrimitive_zero_of_jump_power {p q L : ℝ}
    (hL : 0 < L) (hq : q ≠ 0) (hqp : q - p ≠ 0)
    (hjump : L ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    amplitudePrimitive p q L = 0 := by
  have hpow : L ^ q = L ^ (2 : ℕ) * L ^ (q - 2) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL]
    congr 1
    norm_num
  rw [amplitudePrimitive, hpow, hjump]
  field_simp [hq, hqp]
  <;> ring

theorem amplitudePrimitive_at_jumpValue {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    amplitudePrimitive p q (BoundaryScalar.jumpValue p q) = 0 := by
  have hq : 0 < q := by linarith
  have hbase : 0 < q * (p - 2) / (2 * (q - p)) := by positivity
  have hL : 0 < BoundaryScalar.jumpValue p q := Real.rpow_pos_of_pos hbase _
  apply amplitudePrimitive_zero_of_jump_power hL hq.ne' (sub_pos.mpr hpq).ne'
  unfold BoundaryScalar.jumpValue
  rw [← Real.rpow_mul hbase.le]
  have hq2 : q - 2 ≠ 0 := by linarith
  rw [one_div_mul_cancel hq2, Real.rpow_one]

theorem primitive_ratio_hasDerivAt {H F : ℝ → ℝ} {t Fp : ℝ}
    (hH : HasDerivAt H (F t) t) (hF : HasDerivAt F Fp t) (hnz : F t ≠ 0) :
    HasDerivAt (fun s => H s / F s) (1 - H t * Fp / (F t) ^ 2) t := by
  apply (hH.div hF hnz).congr_deriv
  field_simp [hnz]
  <;> ring

theorem radialJ_hasDerivAt {N x F Kp : ℝ} {V w H K : ℝ → ℝ}
    (hN : N ≠ 0) (hx : 0 < x)
    (hV : HasDerivAt V (-w x) x)
    (hw : HasDerivAt w (F - (N - 1) * w x / x) x)
    (hH : HasDerivAt H F (V x)) (hK : HasDerivAt K Kp (V x))
    (hHK : H (V x) = F * K (V x)) :
    HasDerivAt (radialJ N V w H K)
      (N * x ^ (N - 1) * (w x) ^ 2 * (Kp - (N - 2) / (2 * N))) x := by
  have hn := Real.hasDerivAt_rpow_const (x := x) (p := N) (Or.inl hx.ne')
  have hn1 := Real.hasDerivAt_rpow_const (x := x) (p := N - 1) (Or.inl hx.ne')
  have h := (hn.mul (((hw.pow 2).div_const 2).add (hH.comp x hV))).sub
    (((hn1.const_mul N).mul hw).mul (hK.comp x hV))
  apply h.congr_deriv
  have hp : x ^ N = x ^ (N - 1) * x := by
    calc
      _ = x ^ ((N - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hp1 : x ^ ((N - 1) - 1) = x ^ (N - 1) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, id_eq]
  norm_num only [Pi.pow_apply, Function.comp_apply]
  rw [hp, hp1, hHK]
  field_simp [hx.ne', hN]
  <;> ring

theorem radialJ_quotient {N x : ℝ} {V w H K : ℝ → ℝ}
    (hx : 0 < x) (hw : w x ≠ 0) :
    radialJ N V w H K x / (x ^ (N - 1) * w x) =
      x * w x / 2 + x * H (V x) / w x - N * K (V x) := by
  have hpow : x ^ N = x ^ (N - 1) * x := by
    calc
      _ = x ^ ((N - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  unfold radialJ
  rw [hpow]
  field_simp [hw, (Real.rpow_pos_of_pos hx (N - 1)).ne']
  <;> ring

theorem levelY_hasDerivAt {N t F Kp : ℝ} {r w H K : ℝ → ℝ}
    (hN : N ≠ 0) (hr : r t ≠ 0) (hw : w t ≠ 0)
    (hdr : HasDerivAt r (-1 / w t) t)
    (hdw : HasDerivAt w ((N - 1) / r t - F / w t) t)
    (hdH : HasDerivAt H F t) (hdK : HasDerivAt K Kp t)
    (hHK : H t = F * K t) :
    HasDerivAt (levelY N r w H K)
      (-N * (Kp - (N - 2) / (2 * N)) + F / (w t) ^ 2 * levelY N r w H K t) t := by
  have h := (((hdr.mul hdw).div_const 2).add ((hdr.mul hdH).div hdw hw)).sub
    (hdK.const_mul N)
  apply h.congr_deriv
  unfold levelY
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  rw [hHK]
  field_simp [hN, hr, hw]
  <;> ring

theorem level_difference_hasDerivAt {Y1 Y2 : ℝ → ℝ} {N Phi F w1 w2 t : ℝ}
    (h1 : HasDerivAt Y1 (-N * Phi + F / w1 ^ 2 * Y1 t) t)
    (h2 : HasDerivAt Y2 (-N * Phi + F / w2 ^ 2 * Y2 t) t) :
    HasDerivAt (fun s => Y1 s - Y2 s)
      (F / w1 ^ 2 * (Y1 t - Y2 t) + F * Y2 t * (1 / w1 ^ 2 - 1 / w2 ^ 2)) t := by
  apply (h1.sub h2).congr_deriv
  ring

theorem compact_boundary_levelY {N beta R : ℝ} {r w H K : ℝ → ℝ}
    (hR : R ≠ 0) (hr : r beta = R) (hw : w beta = (N - 2) * beta / R)
    (hH : H beta = 0) (hK : K beta = 0) :
    levelY N r w H K beta = (N - 2) * beta / 2 := by
  simp only [levelY, hr, hw, hH, hK, mul_zero, zero_div, add_zero, sub_zero]
  field_simp [hR]
  <;> ring

end TfcTf000.NewtonPohozaev
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.NewtonPrimitive

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonPohozaev

def sourceAmplitude (params : Parameters) (t : ℝ) : ℝ :=
  if params.p < 2 then branchInverse params.p params.q 0 t
  else if params.p = 2 then quadraticInverse params.q t
  else branchInverse params.p params.q (jumpValue params.p params.q) t

def sourcePrimitive (params : Parameters) (t : ℝ) : ℝ :=
  amplitudePrimitive params.p params.q (sourceAmplitude params t)

def sourceRatio (params : Parameters) (t : ℝ) : ℝ :=
  sourcePrimitive params t / sourceReaction params t

theorem sourceReaction_eq_amplitude_power (params : Parameters) (t : ℝ) :
    sourceReaction params t = (sourceAmplitude params t) ^ params.p := by
  by_cases hp2 : params.p < 2
  · simp only [sourceReaction, sourceAmplitude, if_pos hp2, branchDensity]
  · by_cases heq : params.p = 2
    · simp [sourceReaction, sourceAmplitude, hp2, heq]
    · simp only [sourceReaction, sourceAmplitude, if_neg hp2, if_neg heq, branchDensity]

theorem sourceAmplitude_branch_properties {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    0 < sourceAmplitude params t ∧
      boundaryNonlinearity params.p params.q (sourceAmplitude params t) = t ∧
      0 < deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t) ∧
      ContDiffAt ℝ ∞ (sourceAmplitude params) t := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
    have hc : ContinuousOn (boundaryNonlinearity params.p params.q) (Ici 0) :=
      (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn
    have hb : boundaryNonlinearity params.p params.q 0 < t := by
      rw [boundary_zero_p_lt_two hp2 hp.q_gt_p]
      simpa only [sourceLevel, if_pos hp2] using ht
    have hs := branchInverse_gt hm hc hp.q_gt_p hb
    have heq : sourceAmplitude params = branchInverse params.p params.q 0 := by
      funext y
      simp only [sourceAmplitude, if_pos hp2]
    simp only [heq]
    exact ⟨hs, (branchInverse_mem_and_right hm hc hp.q_gt_p hb.le).2,
      boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs,
      branchInverse_contDiffAt (show (0 : ℝ) ≤ 0 from le_rfl) hm hc hp.q_gt_p
        (fun s hs' => boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs') hb⟩
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have ht1 : 1 < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_pos hp2] using ht
    have hs : 0 < quadraticInverse params.q t := by
      rw [quadraticInverse, max_eq_left (sub_pos.mpr ht1).le]
      exact Real.rpow_pos_of_pos (sub_pos.mpr ht1) _
    have hright : boundaryNonlinearity params.p params.q (quadraticInverse params.q t) = t := by
      rw [hp2, boundaryNonlinearity, quadraticInverse,
        max_eq_left (sub_pos.mpr ht1).le, sub_self, Real.rpow_zero,
        Real.rpow_inv_rpow (sub_pos.mpr ht1).le (sub_pos.mpr hp.q_gt_two).ne']
      ring
    have heq : sourceAmplitude params = quadraticInverse params.q := by
      funext y
      simp only [sourceAmplitude, if_neg hn, if_pos hp2]
    simp only [heq]
    exact ⟨hs, hright, boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs,
      quadraticInverse_contDiffAt hp.q_gt_two ht1⟩
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hL := TfcTf000.Endpoint.jumpValue_pos hp2 hp.q_gt_p
    have hm := TfcTf000.Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p
    have hc : ContinuousOn (boundaryNonlinearity params.p params.q)
        (Ici (jumpValue params.p params.q)) := by
      intro s hs
      exact (hasDerivAt_boundaryNonlinearity (hL.trans_le hs)).continuousAt.continuousWithinAt
    have hb : boundaryNonlinearity params.p params.q (jumpValue params.p params.q) < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2)] using ht
    have hs := branchInverse_gt hm hc hp.q_gt_p hb
    have heq : sourceAmplitude params = branchInverse params.p params.q (jumpValue params.p params.q) := by
      funext y
      simp only [sourceAmplitude, if_neg hn, if_neg (ne_of_gt hp2)]
    simp only [heq]
    exact ⟨hL.trans hs, (branchInverse_mem_and_right hm hc hp.q_gt_p hb.le).2,
      TfcTf000.Endpoint.boundary_derivative_pos_on_jump_branch hp2 hp.q_gt_p hs.le,
      jump_branch_contDiffAt hp2 hp.q_gt_p hb⟩

theorem sourceAmplitude_continuousOn {params : Parameters} (hp : params.IsAdmissible) :
    ContinuousOn (sourceAmplitude params) (Ici (sourceLevel params)) := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have heq : sourceAmplitude params = branchInverse params.p params.q 0 := by
      funext y; simp only [sourceAmplitude, if_pos hp2]
    rw [heq]
    simpa only [sourceLevel, if_pos hp2, boundary_zero_p_lt_two hp2 hp.q_gt_p] using
      branchInverse_continuousOn (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
        (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn hp.q_gt_p
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have heq : sourceAmplitude params = quadraticInverse params.q := by
      funext y; simp only [sourceAmplitude, if_neg hn, if_pos hp2]
    rw [heq]
    exact (quadraticInverse_continuous hp.q_gt_two).continuousOn
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have heq : sourceAmplitude params = branchInverse params.p params.q (jumpValue params.p params.q) := by
      funext y; simp only [sourceAmplitude, if_neg hn, if_neg (ne_of_gt hp2)]
    rw [heq]
    simpa only [sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2)] using
      jump_branch_continuousOn hp2 hp.q_gt_p

theorem sourceAmplitude_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourceAmplitude params)
      (deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t))⁻¹ t := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hd := (hs.2.2.2.differentiableAt (by simp)).hasDerivAt
  have hf := (hasDerivAt_boundaryNonlinearity (p := params.p) (q := params.q) hs.1).differentiableAt.hasDerivAt
  have hi : HasDerivAt (fun y : ℝ => y)
      (deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t) *
        deriv (sourceAmplitude params) t) t := by
    apply (hf.comp t hd).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact (sourceAmplitude_branch_properties hp (mem_Ioi.mp hy)).2.1.symm
  have hmul := hi.deriv
  simp only [deriv_id''] at hmul
  apply hd.congr_deriv
  rw [← one_div]
  apply (eq_div_iff hs.2.2.1.ne').mpr
  simpa only [mul_comm] using hmul.symm

theorem sourceReaction_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourceReaction params)
      (params.p * (sourceAmplitude params t) ^ (params.p - 1) /
        deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t)) t := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hd := (sourceAmplitude_hasDerivAt hp ht).rpow_const (p := params.p) (Or.inl hs.1.ne')
  have hd' : HasDerivAt (fun y : ℝ => (sourceAmplitude params y) ^ params.p)
      (params.p * (sourceAmplitude params t) ^ (params.p - 1) /
        deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t)) t := by
    apply hd.congr_deriv
    simp only [div_eq_mul_inv]
    ring
  exact hd'.congr_of_eventuallyEq
    (Eventually.of_forall (fun y => sourceReaction_eq_amplitude_power params y))

private theorem amplitudeDerivative_eq_density_mul {p q s : ℝ} (hs : 0 < s) :
    (2 - p) * s + (q - p) * s ^ (q - 1) =
      s ^ p * deriv (boundaryNonlinearity p q) s := by
  have hp : s ^ p * s ^ (1 - p) = s := by
    rw [← Real.rpow_add hs]
    have he : p + (1 - p) = 1 := by ring
    rw [he, Real.rpow_one]
  have hq : s * s ^ (q - 2) = s ^ (q - 1) := by
    calc
      _ = s ^ (1 : ℝ) * s ^ (q - 2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs]; congr 1; ring
  rw [(hasDerivAt_boundaryNonlinearity hs).deriv]
  symm
  calc
    _ = s * (-(p - 2) + (q - p) * s ^ (q - 2)) := by rw [← mul_assoc, hp]
    _ = (2 - p) * s + (q - p) * (s * s ^ (q - 2)) := by ring
    _ = _ := by rw [hq]

theorem sourcePrimitive_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourcePrimitive params) (sourceReaction params t) t := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hq : params.q ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 2) hp.q_gt_two).ne'
  change HasDerivAt ((amplitudePrimitive params.p params.q) ∘ sourceAmplitude params) _ t
  apply ((amplitudePrimitive_hasDerivAt hs.1 hq).comp t
    (sourceAmplitude_hasDerivAt hp ht)).congr_deriv
  rw [amplitudeDerivative_eq_density_mul hs.1, sourceReaction_eq_amplitude_power,
    mul_assoc, mul_inv_cancel₀ hs.2.2.1.ne', mul_one]

theorem sourcePrimitive_at_sourceLevel {params : Parameters} (hp : params.IsAdmissible) :
    sourcePrimitive params (sourceLevel params) = 0 := by
  have hq : params.q ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 2) hp.q_gt_two).ne'
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have hl := branchInverse_left (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
      (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [boundary_zero_p_lt_two hp2 hp.q_gt_p] at hl
    rw [sourcePrimitive, sourceLevel, if_pos hp2, sourceAmplitude, if_pos hp2, hl]
    simp only [amplitudePrimitive, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      Real.zero_rpow hq, mul_zero, add_zero]
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    rw [sourcePrimitive, sourceLevel, if_neg hn, compactLevel, if_pos hp2,
      sourceAmplitude, if_neg hn, if_pos hp2, quadraticInverse_at_one hp.q_gt_two]
    simp only [amplitudePrimitive, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      Real.zero_rpow hq, mul_zero, add_zero]
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    rw [sourcePrimitive, sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2),
      sourceAmplitude, if_neg hn, if_neg (ne_of_gt hp2), (jump_branch_at_boundary hp2 hp.q_gt_p).1]
    exact amplitudePrimitive_at_jumpValue hp2 hp.q_gt_p

theorem sourcePrimitive_continuousOn {params : Parameters} (hp : params.IsAdmissible) :
    ContinuousOn (sourcePrimitive params) (Ici (sourceLevel params)) := by
  have hq : 0 ≤ params.q := le_trans (by norm_num : (0 : ℝ) ≤ 2) hp.q_gt_two.le
  have hc : Continuous (amplitudePrimitive params.p params.q) := by
    change Continuous (fun s : ℝ => (2 - params.p) / 2 * s ^ (2 : ℕ) +
      (params.q - params.p) / params.q * s ^ params.q)
    exact ((continuous_id.pow 2).const_mul ((2 - params.p) / 2)).add
      ((continuous_id.rpow_const (fun _ => Or.inr hq)).const_mul ((params.q - params.p) / params.q))
  change ContinuousOn ((amplitudePrimitive params.p params.q) ∘ sourceAmplitude params) _
  exact hc.comp_continuousOn (sourceAmplitude_continuousOn hp)

theorem sourceReaction_continuousOn {params : Parameters} (hp : params.IsAdmissible) :
    ContinuousOn (sourceReaction params) (Ici (sourceLevel params)) := by
  have heq : sourceReaction params = (fun y : ℝ => (sourceAmplitude params y) ^ params.p) := by
    funext y
    exact sourceReaction_eq_amplitude_power params y
  rw [heq]
  exact (sourceAmplitude_continuousOn hp).rpow_const (fun _ _ => Or.inr hp.p_pos.le)

theorem sourcePrimitive_eq_integral {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params ≤ t) :
    sourcePrimitive params t = ∫ y in sourceLevel params..t, sourceReaction params y := by
  have hsub : Icc (sourceLevel params) t ⊆ Ici (sourceLevel params) :=
    fun _ hx => mem_Ici.mpr hx.1
  have hi : IntervalIntegrable (sourceReaction params) volume (sourceLevel params) t :=
    ((sourceReaction_continuousOn hp).mono hsub).intervalIntegrable_of_Icc ht
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((sourcePrimitive_continuousOn hp).mono hsub)
    (fun y hy => sourcePrimitive_hasDerivAt hp hy.1) hi
  rw [sourcePrimitive_at_sourceLevel hp, sub_zero] at h
  exact h.symm

theorem sourcePrimitive_pos {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) : 0 < sourcePrimitive params t := by
  have hm : StrictMonoOn (sourcePrimitive params) (Ici (sourceLevel params)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (sourcePrimitive_continuousOn hp)
    intro y hy
    have hy' : sourceLevel params < y := by simpa only [interior_Ici, mem_Ioi] using hy
    rw [(sourcePrimitive_hasDerivAt hp hy').deriv]
    exact sourceReaction_pos hp hy'
  have h := hm (mem_Ici.mpr (le_refl (sourceLevel params))) (mem_Ici.mpr ht.le) ht
  simpa only [sourcePrimitive_at_sourceLevel hp] using h

theorem sourceRatio_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourceRatio params)
      (1 - sourcePrimitive params t * deriv (sourceReaction params) t /
        (sourceReaction params t) ^ 2) t := by
  exact primitive_ratio_hasDerivAt (sourcePrimitive_hasDerivAt hp ht)
    ((sourceReaction_contDiffAt hp ht).differentiableAt (by simp)).hasDerivAt
    (sourceReaction_pos hp ht).ne'

theorem sourceRatio_at_sourceLevel {params : Parameters} (hp : params.IsAdmissible) :
    sourceRatio params (sourceLevel params) = 0 := by
  simp only [sourceRatio, sourcePrimitive_at_sourceLevel hp, zero_div]

end TfcTf000.NewtonPrimitive
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInverseEndpoint

open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonCompact
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEquation

def inverseState (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ × ℝ :=
  (inverseRadius params u theta t, deriv (inverseRadius params u theta) t)

def inverseField (params : Parameters) (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2, ((params.N : ℝ) - 1) / y.1 * y.2 ^ 2 + sourceReaction params t * y.2 ^ 3)

theorem ground_inverseSpeed_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    ContinuousAt (inverseSpeed params u theta) t := by
  have hr := ground_inverseRadius_pos hu w theta ht htA
  have hc : ContinuousAt (deriv (rayPotential params u theta))
      (inverseRadius params u theta t) :=
    solution_potential_deriv_continuousAt hu.isSolution hu.isAdmissible hN ha w theta hr
  have hir := (ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA).continuousAt
  change ContinuousAt (fun s => -deriv (rayPotential params u theta)
    (inverseRadius params u theta s)) t
  exact (hc.comp hir).neg

theorem ground_inverseRadius_deriv_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    ContinuousAt (deriv (inverseRadius params u theta)) t := by
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht htA
  have hc : ContinuousAt (fun s : ℝ => -1 / inverseSpeed params u theta s) t :=
    continuousAt_const.div (ground_inverseSpeed_continuousAt hu hN ha w theta ht htA) hw.ne'
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds htA] with s hs hsA
  exact (ground_inverseRadius_hasDerivAt hu hN ha w theta hs hsA).deriv

theorem ground_inverseState_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    ContinuousAt (inverseState params u theta) t := by
  exact (ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA).continuousAt.prodMk
    (ground_inverseRadius_deriv_continuousAt hu hN ha w theta ht htA)

theorem ground_inverseRadius_hasDerivWithinAt_deriv_boundary
    {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    HasDerivWithinAt (deriv (inverseRadius params u theta))
      (((params.N : ℝ) - 1) / inverseRadius params u theta (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 2 +
        sourceReaction params (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 3)
      (Ici (compactLevel params)) (compactLevel params) := by
  have hsl : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have hb0 := ground_compact_level_pos hu w hp2 theta
  have hbA := ground_compact_center_gt_level hu hN ha w hp2 theta
  have hr0 := ground_inverseRadius_pos hu w theta hb0 hbA
  have hr : Tendsto (inverseRadius params u theta) (𝓝[>] compactLevel params)
      (𝓝 (inverseRadius params u theta (compactLevel params))) :=
    (ground_inverseRadius_hasDerivAt hu hN ha w theta hb0 hbA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hz : Tendsto (deriv (inverseRadius params u theta)) (𝓝[>] compactLevel params)
      (𝓝 (deriv (inverseRadius params u theta) (compactLevel params))) :=
    (ground_inverseRadius_deriv_continuousAt hu hN ha w theta hb0 hbA).tendsto.mono_left
      nhdsWithin_le_nhds
  have hfc : ContinuousWithinAt (sourceReaction params) (Ici (compactLevel params))
      (compactLevel params) := by
    rw [← hsl]
    exact sourceReaction_continuousOn hu.isAdmissible _ (mem_Ici.mpr le_rfl)
  have hf : Tendsto (sourceReaction params) (𝓝[>] compactLevel params)
      (𝓝 (sourceReaction params (compactLevel params))) :=
    hfc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hG : Tendsto (fun s : ℝ => ((params.N : ℝ) - 1) / inverseRadius params u theta s *
        (deriv (inverseRadius params u theta) s) ^ 2 +
      sourceReaction params s * (deriv (inverseRadius params u theta) s) ^ 3)
      (𝓝[>] compactLevel params)
      (𝓝 (((params.N : ℝ) - 1) / inverseRadius params u theta (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 2 +
        sourceReaction params (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 3)) :=
    ((tendsto_const_nhds.div hr hr0.ne').mul (hz.pow 2)).add (hf.mul (hz.pow 3))
  have hlim : Tendsto (deriv (deriv (inverseRadius params u theta)))
      (𝓝[>] compactLevel params)
      (𝓝 (((params.N : ℝ) - 1) / inverseRadius params u theta (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 2 +
        sourceReaction params (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 3)) := by
    apply hG.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hbA).filter_mono nhdsWithin_le_nhds] with s hs hsA
    have hs' : sourceLevel params < s := by simpa only [hsl] using (mem_Ioi.mp hs)
    exact (ground_inverseRadius_ode hu hN ha w theta hs' hsA).symm
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (s := Ioo (compactLevel params) (potential params u 0)) _
    (ground_inverseRadius_deriv_continuousAt hu hN ha w theta hb0 hbA).continuousWithinAt _ hlim
  · intro s hs
    have hs' : sourceLevel params < s := by simpa only [hsl] using hs.1
    exact (ground_inverseRadius_hasDerivAt_deriv hu hN ha w theta hs' hs.2).differentiableAt.differentiableWithinAt
  · exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds hbA))

theorem ground_inverseState_hasDerivWithinAt
    {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {t : ℝ} (ht : compactLevel params ≤ t)
    (htA : t < potential params u 0) :
    HasDerivWithinAt (inverseState params u theta)
      (inverseField params t (inverseState params u theta t)) (Ici t) t := by
  have ht0 := (ground_compact_level_pos hu w hp2 theta).trans_le ht
  have hr := (ground_inverseRadius_hasDerivAt hu hN ha w theta ht0 htA).differentiableAt.hasDerivAt
  by_cases hbt : t = compactLevel params
  · subst t
    exact hr.hasDerivWithinAt.prodMk
      (ground_inverseRadius_hasDerivWithinAt_deriv_boundary hu hN ha w hp2 theta)
  · have hs : sourceLevel params < t := by
      simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
      exact lt_of_le_of_ne ht (Ne.symm hbt)
    exact (hr.prodMk (ground_inverseRadius_hasDerivAt_deriv hu hN ha w theta hs htA)).hasDerivWithinAt

theorem ground_inverseState_continuousOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {b : ℝ} (hb : b < potential params u 0) :
    ContinuousOn (inverseState params u theta) (Icc (compactLevel params) b) := by
  intro t ht
  exact (ground_inverseState_continuousAt hu hN ha w theta
    ((ground_compact_level_pos hu w hp2 theta).trans_le ht.1) (ht.2.trans_lt hb)).continuousWithinAt

theorem ground_inverseState_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    inverseState params u theta (compactLevel params) =
      (w.supportRadius, -w.supportRadius / (((params.N : ℝ) - 2) * compactLevel params)) := by
  have hb := ground_compact_boundary hu w hp2 theta
  have hb0 := ground_compact_level_pos hu w hp2 theta
  have hbA := ground_compact_center_gt_level hu hN ha w hp2 theta
  have hd := (ground_inverseRadius_hasStrictDerivAt hu hN ha w theta hb0 hbA).hasDerivAt.deriv
  rw [ground_inverseRadius_compact_boundary hu hN ha w hp2 theta] at hd
  change deriv (inverseRadius params u theta) (compactLevel params) =
    (deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius)⁻¹ at hd
  rw [ground_compact_boundary_flux hu hN ha w hp2 theta] at hd
  apply Prod.ext
  · exact ground_inverseRadius_compact_boundary hu hN ha w hp2 theta
  · change deriv (inverseRadius params u theta) (compactLevel params) = _
    rw [hd]
    have hm : 0 < (params.N : ℝ) - 2 := by
      have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
      exact sub_pos.mpr hNr
    field_simp [hb.1.ne', hb0.ne', hm.ne'] <;> ring

end TfcTf000.NewtonInverseEndpoint
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace TfcTf000.NewtonCompactIVP

open TfcTf000.NewtonRepresentation TfcTf000.NewtonMonotonicity TfcTf000.NewtonCompact
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint

private def coefficientField (params : Parameters) (y : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (y.2.2, ((params.N : ℝ) - 1) / y.2.1 * y.2.2 ^ 2 + y.1 * y.2.2 ^ 3)

private theorem coefficientField_contDiffAt (params : Parameters)
    {y : ℝ × (ℝ × ℝ)} (hy : y.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (coefficientField params) y := by
  have hr : ContDiffAt ℝ 1 (fun x : ℝ × (ℝ × ℝ) => x.2.1) y := contDiffAt_snd.fst
  have hz : ContDiffAt ℝ 1 (fun x : ℝ × (ℝ × ℝ) => x.2.2) y := contDiffAt_snd.snd
  have hc : ContDiffAt ℝ 1 (fun x : ℝ × (ℝ × ℝ) => x.1) y := contDiffAt_fst
  have hn : ContDiffAt ℝ 1 (fun _ : ℝ × (ℝ × ℝ) => (params.N : ℝ) - 1) y :=
    contDiffAt_const
  exact hz.prodMk (((hn.div hr hy).mul (hz.pow 2)).add (hc.mul (hz.pow 3)))

theorem inverseField_lipschitzOnWith_on_box (params : Parameters)
    {eps U C : ℝ} (heps : 0 < eps) :
    ∃ K : ℝ≥0, ∀ t : ℝ, ‖sourceReaction params t‖ ≤ C →
      LipschitzOnWith K (inverseField params t)
        (Icc eps U ×ˢ Icc (-C) C) := by
  let box : Set (ℝ × (ℝ × ℝ)) := Icc (-C) C ×ˢ (Icc eps U ×ˢ Icc (-C) C)
  have hd : ContDiffOn ℝ 1 (coefficientField params) box := by
    intro y hy
    exact (coefficientField_contDiffAt params (heps.trans_le hy.2.1.1).ne').contDiffWithinAt
  have hc : Convex ℝ box := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hk : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨K, hK⟩ := hd.exists_lipschitzOnWith (by simp) hc hk
  refine ⟨K, ?_⟩
  intro t ht
  have ht' : sourceReaction params t ∈ Icc (-C) C := by
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using ht)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : (sourceReaction params t, x) ∈ box := ⟨ht', hx⟩
  have hy' : (sourceReaction params t, y) ∈ box := ⟨ht', hy⟩
  have hd : dist (sourceReaction params t, x) (sourceReaction params t, y) = dist x y := by
    change max (dist (sourceReaction params t) (sourceReaction params t)) (dist x y) = dist x y
    rw [dist_self, max_eq_right dist_nonneg]
  have h := hK.dist_le_mul _ hx' _ hy'
  rw [hd] at h
  simpa only [coefficientField, inverseField] using h

private theorem ground_inverseState_mem_box {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {b eps U C : ℝ} (hb : b < potential params u 0)
    (heps : eps ≤ inverseRadius params u theta b) (hU : w.supportRadius ≤ U)
    (hC : ∀ t ∈ Icc (compactLevel params) b, ‖inverseState params u theta t‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc (compactLevel params) b) :
    inverseState params u theta t ∈ Icc eps U ×ˢ Icc (-C) C := by
  have hb0 := (ground_compact_level_pos hu w hp2 theta).trans_le (ht.1.trans ht.2)
  have ht0 := (ground_compact_level_pos hu w hp2 theta).trans_le ht.1
  have hlo := (ground_inverseRadius_strictAntiOn hu hN ha w theta).antitoneOn
    (show t ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ht0, (ht.2.trans_lt hb).le⟩)
    (show b ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨hb0, hb.le⟩) ht.2
  have hhi := (ground_inverseRadius_strictAntiOn hu hN ha w theta).antitoneOn
    (show compactLevel params ∈ Ioc (0 : ℝ) (potential params u 0) from
      ⟨ground_compact_level_pos hu w hp2 theta,
        (ground_compact_center_gt_level hu hN ha w hp2 theta).le⟩)
    (show t ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ht0, (ht.2.trans_lt hb).le⟩) ht.1
  rw [ground_inverseRadius_compact_boundary hu hN ha w hp2 theta] at hhi
  have hz : ‖(inverseState params u theta t).2‖ ≤ C :=
    (norm_snd_le (inverseState params u theta t)).trans (hC t ht)
  exact ⟨⟨heps.trans hlo, hhi.trans hU⟩,
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hz)⟩

private theorem ground_inverseState_eqOn_Icc {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) {b : ℝ}
    (hb0 : compactLevel params ≤ b) (hb1 : b < potential params u1 0)
    (hb2 : b < potential params u2 0) :
    EqOn (inverseState params u1 theta1) (inverseState params u2 theta2)
      (Icc (compactLevel params) b) := by
  have hc1 := ground_inverseState_continuousOn hu1 hN ha w1 hp2 theta1 hb1
  have hc2 := ground_inverseState_continuousOn hu2 hN ha w2 hp2 theta2 hb2
  have hsl : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have hF : ContinuousOn (sourceReaction params) (Icc (compactLevel params) b) :=
    (sourceReaction_continuousOn hu1.isAdmissible).mono
      (fun _ ht => mem_Ici.mpr (by simpa only [hsl] using ht.1))
  obtain ⟨CF, hCF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  let C : ℝ := max (max CF C1) (max C2 1)
  have hFbound : ∀ t ∈ Icc (compactLevel params) b, ‖sourceReaction params t‖ ≤ C :=
    fun t ht => (hCF t ht).trans ((le_max_left CF C1).trans (le_max_left _ _))
  have h1bound : ∀ t ∈ Icc (compactLevel params) b, ‖inverseState params u1 theta1 t‖ ≤ C :=
    fun t ht => (hC1 t ht).trans ((le_max_right CF C1).trans (le_max_left _ _))
  have h2bound : ∀ t ∈ Icc (compactLevel params) b, ‖inverseState params u2 theta2 t‖ ≤ C :=
    fun t ht => (hC2 t ht).trans ((le_max_left C2 1).trans (le_max_right _ _))
  let eps : ℝ := min (inverseRadius params u1 theta1 b) (inverseRadius params u2 theta2 b)
  have ht0 := (ground_compact_level_pos hu1 w1 hp2 theta1).trans_le hb0
  have heps : 0 < eps := lt_min
    (ground_inverseRadius_pos hu1 w1 theta1 ht0 hb1)
    (ground_inverseRadius_pos hu2 w2 theta2 ht0 hb2)
  let U : ℝ := max w1.supportRadius w2.supportRadius
  obtain ⟨K, hK⟩ := inverseField_lipschitzOnWith_on_box params (U := U) (C := C) heps
  have hstate1 : ∀ t ∈ Icc (compactLevel params) b,
      inverseState params u1 theta1 t ∈ Icc eps U ×ˢ Icc (-C) C := fun t ht =>
    ground_inverseState_mem_box hu1 hN ha w1 hp2 theta1 hb1 (min_le_left _ _)
      (le_max_left _ _) h1bound ht
  have hstate2 : ∀ t ∈ Icc (compactLevel params) b,
      inverseState params u2 theta2 t ∈ Icc eps U ×ˢ Icc (-C) C := fun t ht =>
    ground_inverseState_mem_box hu2 hN ha w2 hp2 theta2 hb2 (min_le_right _ _)
      (le_max_right _ _) h2bound ht
  have hinit : inverseState params u1 theta1 (compactLevel params) =
      inverseState params u2 theta2 (compactLevel params) := by
    rw [ground_inverseState_compact_boundary hu1 hN ha w1 hp2 theta1,
      ground_inverseState_compact_boundary hu2 hN ha w2 hp2 theta2, hR]
  exact ODE_solution_unique_of_mem_Icc_right
    (s := fun _ => Icc eps U ×ˢ Icc (-C) C)
    (fun t ht => hK t (hFbound t ⟨ht.1, ht.2.le⟩)) hc1
    (fun t ht => ground_inverseState_hasDerivWithinAt hu1 hN ha w1 hp2 theta1 ht.1
      (ht.2.trans hb1)) (fun t ht => hstate1 t ⟨ht.1, ht.2.le⟩) hc2
    (fun t ht => ground_inverseState_hasDerivWithinAt hu2 hN ha w2 hp2 theta2 ht.1
      (ht.2.trans hb2)) (fun t ht => hstate2 t ⟨ht.1, ht.2.le⟩) hinit

theorem ground_inverseState_eqOn_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) :
    EqOn (inverseState params u1 theta1) (inverseState params u2 theta2)
      (Ico (compactLevel params) (min (potential params u1 0) (potential params u2 0))) := by
  intro t ht
  exact ground_inverseState_eqOn_Icc hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR ht.1
    (lt_of_lt_of_le ht.2 (min_le_left _ _)) (lt_of_lt_of_le ht.2 (min_le_right _ _))
    ⟨ht.1, le_rfl⟩

private theorem ground_center_not_lt_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius)
    (hA : potential params u1 0 < potential params u2 0) : False := by
  have heq := ground_inverseState_eqOn_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2
    theta1 theta2 hR
  have hbeta := ground_compact_center_gt_level hu1 hN ha w1 hp2 theta1
  have ht0 := (ground_compact_level_pos hu1 w1 hp2 theta1).trans hbeta
  have hsame : inverseRadius params u1 theta1 =ᶠ[𝓝[<] potential params u1 0]
      inverseRadius params u2 theta2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hbeta).filter_mono nhdsWithin_le_nhds] with t ht hbt
    apply congrArg Prod.fst (heq (x := t) _)
    exact ⟨hbt.le, by simpa only [min_eq_left hA.le] using mem_Iio.mp ht⟩
  have hz : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0) (𝓝 0) :=
    (ground_inverseRadius_tendsto_center hu1 hN ha w1 theta1).congr' hsame
  have hv : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (inverseRadius params u2 theta2 (potential params u1 0))) :=
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 hA).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzero := tendsto_nhds_unique hv hz
  exact (ground_inverseRadius_pos hu2 w2 theta2 ht0 hA).ne' hzero

theorem ground_center_eq_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) : potential params u1 0 = potential params u2 0 := by
  exact le_antisymm
    (le_of_not_gt (fun h => ground_center_not_lt_of_supportRadius_eq hu2 hu1 hN ha w2 w1
      hp2 theta2 theta1 hR.symm h))
    (le_of_not_gt (fun h => ground_center_not_lt_of_supportRadius_eq hu1 hu2 hN ha w1 w2
      hp2 theta1 theta2 hR h))

theorem ground_rayPotential_eq_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) {r : ℝ} (hr : 0 ≤ r) :
    rayPotential params u1 theta1 r = rayPotential params u2 theta2 r := by
  have hA := ground_center_eq_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR
  rcases eq_or_lt_of_le hr with hr0 | hr0
  · simp only [← hr0, rayPotential, zero_smul, hA]
  · by_cases hrR : r < w1.supportRadius
    · let t := rayPotential params u1 theta1 r
      have htb : compactLevel params < t :=
        ground_compact_potential_gt_level hu1 hN ha w1 hp2 theta1 hr0 hrR
      have htA : t < potential params u1 0 := ground_potential_center_gt hu1 hN ha w1 theta1 hr0
      have ht0 := (ground_compact_level_pos hu1 w1 hp2 theta1).trans htb
      have htA2 : t < potential params u2 0 := by simpa only [hA] using htA
      have heq := congrArg Prod.fst
        (ground_inverseState_eqOn_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR
          (x := t) ⟨htb.le, by simpa only [hA, min_self] using htA⟩)
      change inverseRadius params u1 theta1 t = inverseRadius params u2 theta2 t at heq
      have hl : inverseRadius params u1 theta1 t = r :=
        ground_inverseRadius_left hu1 hN ha w1 theta1 hr
      have hr2 : inverseRadius params u2 theta2 t = r := heq.symm.trans hl
      have hv := (ground_inverseRadius_mem_and_right hu2 w2 theta2 ht0 htA2.le).2
      rw [hr2] at hv
      exact hv.symm
    · have hRr : w1.supportRadius ≤ r := le_of_not_gt hrR
      have hRr2 : w2.supportRadius ≤ r := by simpa only [hR] using hRr
      change potential params u1 (r • theta1.1) = potential params u2 (r • theta2.1)
      rw [ground_compact_exterior hu1 hN ha w1 hp2 theta1 hRr,
        ground_compact_exterior hu2 hN ha w2 hp2 theta2 hRr2, hR]

end TfcTf000.NewtonCompactIVP
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInteriorIVP

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompact TfcTf000.NewtonReaction
open TfcTf000.NewtonPrimitive TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonInverseEndpoint TfcTf000.NewtonCompactIVP

private theorem ground_sourceLevel_nonneg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) : 0 ≤ sourceLevel params := by
  by_cases hp2 : params.p < 2
  · simp only [sourceLevel, if_pos hp2, le_refl]
  · simpa only [sourceLevel, if_neg hp2] using
      (ground_compact_level_pos hu w (le_of_not_gt hp2) theta).le

theorem ground_inverseState_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseState params u theta)
      (inverseField params t (inverseState params u theta t)) t := by
  have ht0 := (ground_sourceLevel_nonneg hu w theta).trans_lt ht
  have hr := (ground_inverseRadius_hasDerivAt hu hN ha w theta ht0 htA).differentiableAt.hasDerivAt
  exact hr.prodMk (ground_inverseRadius_hasDerivAt_deriv hu hN ha w theta ht htA)

private theorem ground_inverseState_mem_interior_box {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {a b eps U C : ℝ} (ha0 : 0 < a) (hb : b < potential params u 0)
    (heps : eps ≤ inverseRadius params u theta b)
    (hU : inverseRadius params u theta a ≤ U)
    (hC : ∀ t ∈ Icc a b, ‖inverseState params u theta t‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc a b) :
    inverseState params u theta t ∈ Icc eps U ×ˢ Icc (-C) C := by
  have ht0 := ha0.trans_le ht.1
  have haA := (ht.1.trans ht.2).trans_lt hb
  have hb0 := ha0.trans_le (ht.1.trans ht.2)
  have hlo := (ground_inverseRadius_strictAntiOn hu hN ha w theta).antitoneOn
    (show t ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ht0, (ht.2.trans_lt hb).le⟩)
    (show b ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨hb0, hb.le⟩) ht.2
  have hhi := (ground_inverseRadius_strictAntiOn hu hN ha w theta).antitoneOn
    (show a ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ha0, haA.le⟩)
    (show t ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ht0, (ht.2.trans_lt hb).le⟩) ht.1
  have hz : ‖(inverseState params u theta t).2‖ ≤ C :=
    (norm_snd_le (inverseState params u theta t)).trans (hC t ht)
  exact ⟨⟨heps.trans hlo, hhi.trans hU⟩,
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hz)⟩

private theorem ground_inverseState_eqOn_Icc_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {a b c : ℝ}
    (ha1 : sourceLevel params < a) (hb1 : b < potential params u1 0)
    (hb2 : b < potential params u2 0) (hc : c ∈ Ioo a b)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    EqOn (inverseState params u1 theta1) (inverseState params u2 theta2) (Icc a b) := by
  have ha0 := (ground_sourceLevel_nonneg hu1 w1 theta1).trans_lt ha1
  have hc1 : ContinuousOn (inverseState params u1 theta1) (Icc a b) := by
    intro t ht
    exact (ground_inverseState_continuousAt hu1 hN ha w1 theta1 (ha0.trans_le ht.1)
      (ht.2.trans_lt hb1)).continuousWithinAt
  have hc2 : ContinuousOn (inverseState params u2 theta2) (Icc a b) := by
    intro t ht
    exact (ground_inverseState_continuousAt hu2 hN ha w2 theta2 (ha0.trans_le ht.1)
      (ht.2.trans_lt hb2)).continuousWithinAt
  have hF : ContinuousOn (sourceReaction params) (Icc a b) :=
    (sourceReaction_continuousOn hu1.isAdmissible).mono
      (fun _ ht => mem_Ici.mpr (ha1.le.trans ht.1))
  obtain ⟨CF, hCF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  let C : ℝ := max (max CF C1) (max C2 1)
  have hFbound : ∀ t ∈ Icc a b, ‖sourceReaction params t‖ ≤ C :=
    fun t ht => (hCF t ht).trans ((le_max_left CF C1).trans (le_max_left _ _))
  have h1bound : ∀ t ∈ Icc a b, ‖inverseState params u1 theta1 t‖ ≤ C :=
    fun t ht => (hC1 t ht).trans ((le_max_right CF C1).trans (le_max_left _ _))
  have h2bound : ∀ t ∈ Icc a b, ‖inverseState params u2 theta2 t‖ ≤ C :=
    fun t ht => (hC2 t ht).trans ((le_max_left C2 1).trans (le_max_right _ _))
  let eps : ℝ := min (inverseRadius params u1 theta1 b) (inverseRadius params u2 theta2 b)
  have hb0 := ha0.trans (hc.1.trans hc.2)
  have heps : 0 < eps := lt_min
    (ground_inverseRadius_pos hu1 w1 theta1 hb0 hb1)
    (ground_inverseRadius_pos hu2 w2 theta2 hb0 hb2)
  let U : ℝ := max (inverseRadius params u1 theta1 a) (inverseRadius params u2 theta2 a)
  obtain ⟨K, hK⟩ := inverseField_lipschitzOnWith_on_box params (U := U) (C := C) heps
  have hstate1 : ∀ t ∈ Icc a b,
      inverseState params u1 theta1 t ∈ Icc eps U ×ˢ Icc (-C) C := fun t ht =>
    ground_inverseState_mem_interior_box hu1 hN ha w1 theta1 ha0 hb1 (min_le_left _ _)
      (le_max_left _ _) h1bound ht
  have hstate2 : ∀ t ∈ Icc a b,
      inverseState params u2 theta2 t ∈ Icc eps U ×ˢ Icc (-C) C := fun t ht =>
    ground_inverseState_mem_interior_box hu2 hN ha w2 theta2 ha0 hb2 (min_le_right _ _)
      (le_max_right _ _) h2bound ht
  exact ODE_solution_unique_of_mem_Icc
    (s := fun _ => Icc eps U ×ˢ Icc (-C) C)
    (fun t ht => hK t (hFbound t ⟨ht.1.le, ht.2.le⟩)) hc hc1
    (fun t ht => ground_inverseState_hasDerivAt hu1 hN ha w1 theta1 (ha1.trans ht.1)
      (ht.2.trans hb1)) (fun t ht => hstate1 t ⟨ht.1.le, ht.2.le⟩) hc2
    (fun t ht => ground_inverseState_hasDerivAt hu2 hN ha w2 theta2 (ha1.trans ht.1)
      (ht.2.trans hb2)) (fun t ht => hstate2 t ⟨ht.1.le, ht.2.le⟩) heq

theorem ground_inverseState_eqOn_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    EqOn (inverseState params u1 theta1) (inverseState params u2 theta2)
      (Ioo (sourceLevel params) (min (potential params u1 0) (potential params u2 0))) := by
  intro t ht
  let a : ℝ := (sourceLevel params + min c t) / 2
  let b : ℝ := (max c t + min (potential params u1 0) (potential params u2 0)) / 2
  have hmin : sourceLevel params < min c t := lt_min hc0 ht.1
  have hmax : max c t < min (potential params u1 0) (potential params u2 0) :=
    max_lt (lt_min hc1 hc2) ht.2
  have ha' : sourceLevel params < a := by dsimp only [a]; linarith
  have hac : a < c := by dsimp only [a]; linarith [min_le_left c t]
  have hat : a < t := by dsimp only [a]; linarith [min_le_right c t]
  have hbc : c < b := by dsimp only [b]; linarith [le_max_left c t]
  have hbt : t < b := by dsimp only [b]; linarith [le_max_right c t]
  have hb' : b < min (potential params u1 0) (potential params u2 0) := by
    dsimp only [b]; linarith
  exact ground_inverseState_eqOn_Icc_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2
    ha' (hb'.trans_le (min_le_left _ _)) (hb'.trans_le (min_le_right _ _))
    ⟨hac, hbc⟩ heq ⟨hat.le, hbt.le⟩

private theorem ground_center_not_lt_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c)
    (hA : potential params u1 0 < potential params u2 0) : False := by
  have hstate := ground_inverseState_eqOn_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2
    hc0 hc1 hc2 heq
  have hbeta := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have ht0 := hu1.isSolution.potential_pos hu1.isAdmissible (0 : Space params.N)
  have hsame : inverseRadius params u1 theta1 =ᶠ[𝓝[<] potential params u1 0]
      inverseRadius params u2 theta2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hbeta).filter_mono nhdsWithin_le_nhds] with t ht hbt
    apply congrArg Prod.fst (hstate (x := t) _)
    exact ⟨hbt, by simpa only [min_eq_left hA.le] using mem_Iio.mp ht⟩
  have hz : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0) (𝓝 0) :=
    (ground_inverseRadius_tendsto_center hu1 hN ha w1 theta1).congr' hsame
  have hv : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (inverseRadius params u2 theta2 (potential params u1 0))) :=
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 hA).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (ground_inverseRadius_pos hu2 w2 theta2 ht0 hA).ne' (tendsto_nhds_unique hv hz)

theorem ground_center_eq_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    potential params u1 0 = potential params u2 0 := by
  exact le_antisymm
    (le_of_not_gt (fun h => ground_center_not_lt_of_interior_data hu2 hu1 hN ha w2 w1
      theta2 theta1 hc0 hc2 hc1 heq.symm h))
    (le_of_not_gt (fun h => ground_center_not_lt_of_interior_data hu1 hu2 hN ha w1 w2
      theta1 theta2 hc0 hc1 hc2 heq h))

end TfcTf000.NewtonInteriorIVP
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCompactIdentity

open TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonCompactIVP TfcTf000.OriginalPositiveInverse

private theorem solution_potential_eq_ray {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    (x : Space params.N) :
    potential params u x = rayPotential params u theta ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, norm_zero, rayPotential, zero_smul]
  · have hn := norm_pos_iff.mpr hx
    have hline : ‖x‖ • theta.1 ≠ 0 := norm_pos_iff.mp (by
      rw [norm_positive_smul_sphere theta hn]
      exact hn)
    rw [solution_potential_eq_newton hu hp hN ha w hx, rayPotential,
      solution_potential_eq_newton hu hp hN ha w hline,
      norm_positive_smul_sphere theta hn]

theorem ground_potential_eq_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) :
    potential params u1 = potential params u2 := by
  funext x
  calc
    potential params u1 x = rayPotential params u1 theta1 ‖x‖ :=
      solution_potential_eq_ray hu1.isSolution hu1.isAdmissible hN ha w1 theta1 x
    _ = rayPotential params u2 theta2 ‖x‖ :=
      ground_rayPotential_eq_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR
        (norm_nonneg x)
    _ = potential params u2 x :=
      (solution_potential_eq_ray hu2.isSolution hu2.isAdmissible hN ha w2 theta2 x).symm

theorem ground_eq_ae_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) : u1 =ᵐ[lebesgue params.N] u2 := by
  have hV := ground_potential_eq_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR
  rcases eq_or_lt_of_le hp2 with hp | hp
  · have h1 := (ground_canonical_p_eq_two w1 hu1 hp.symm).1
    have h2 := (ground_canonical_p_eq_two w2 hu2 hp.symm).1
    have hrep : quadraticGroundRepresentative (params := params) w1 =
        quadraticGroundRepresentative (params := params) w2 := by
      simp only [quadraticGroundRepresentative, hR, hV]
    rw [hrep] at h1
    exact h1.trans h2.symm
  · have h1 := (ground_canonical_p_gt_two w1 hu1 hp).1
    have h2 := (ground_canonical_p_gt_two w2 hu2 hp).1
    have hrep : jumpGroundRepresentative (params := params) w1 =
        jumpGroundRepresentative (params := params) w2 := by
      simp only [jumpGroundRepresentative, hR, hV]
    rw [hrep] at h1
    exact h1.trans h2.symm

theorem ground_supportRadius_ne_of_distinct {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) : w1.supportRadius ≠ w2.supportRadius := by
  intro hR
  exact hne (ground_eq_ae_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR)

end TfcTf000.NewtonCompactIdentity
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInteriorIdentity

open TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal TfcTf000.NewtonMonotonicity
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEndpoint TfcTf000.NewtonInteriorIVP TfcTf000.NewtonCompactIdentity
open TfcTf000.OriginalPositiveInverse

private theorem potential_at_norm_ray {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    (x : Space params.N) : potential params u x = rayPotential params u theta ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, norm_zero, rayPotential, zero_smul]
  · have hn := norm_pos_iff.mpr hx
    have hline : ‖x‖ • theta.1 ≠ 0 := norm_pos_iff.mp (by
      rw [norm_positive_smul_sphere theta hn]
      exact hn)
    rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
      rayPotential, solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hline,
      norm_positive_smul_sphere theta hn]

theorem ground_supportRadius_eq_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N) {c : ℝ}
    (hc0 : sourceLevel params < c) (hc1 : c < potential params u1 0)
    (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    w1.supportRadius = w2.supportRadius := by
  have hstate := ground_inverseState_eqOn_of_interior_data hu1 hu2 hN ha w1 w2
    theta1 theta2 hc0 hc1 hc2 heq
  have hbeta : compactLevel params < min (potential params u1 0) (potential params u2 0) :=
    lt_min (ground_compact_center_gt_level hu1 hN ha w1 hp2 theta1)
      (ground_compact_center_gt_level hu2 hN ha w2 hp2 theta2)
  have hsame : inverseRadius params u1 theta1 =ᶠ[𝓝[>] compactLevel params]
      inverseRadius params u2 theta2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hbeta).filter_mono nhdsWithin_le_nhds] with t ht htA
    apply congrArg Prod.fst (hstate (x := t) _)
    exact ⟨by simpa only [sourceLevel, if_neg (not_lt_of_ge hp2)] using mem_Ioi.mp ht, htA⟩
  exact tendsto_nhds_unique
    ((ground_inverseRadius_tendsto_compact_boundary hu1 hN ha w1 hp2 theta1).congr' hsame)
    (ground_inverseRadius_tendsto_compact_boundary hu2 hN ha w2 hp2 theta2)

private theorem ground_potential_eq_subcritical_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) {c : ℝ}
    (hc0 : sourceLevel params < c) (hc1 : c < potential params u1 0)
    (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    potential params u1 = potential params u2 := by
  have hstate := ground_inverseState_eqOn_of_interior_data hu1 hu2 hN ha w1 w2
    theta1 theta2 hc0 hc1 hc2 heq
  have hA := ground_center_eq_of_interior_data hu1 hu2 hN ha w1 w2
    theta1 theta2 hc0 hc1 hc2 heq
  funext x
  by_cases hx : x = 0
  · simpa only [hx] using hA
  · let t := potential params u1 x
    have hn := norm_pos_iff.mpr hx
    have hfull1 := potential_at_norm_ray hu1 hN ha w1 theta1 x
    have hfull2 := potential_at_norm_ray hu2 hN ha w2 theta2 x
    have ht0 : 0 < t := hu1.isSolution.potential_pos hu1.isAdmissible x
    have ht : sourceLevel params < t := by
      simpa only [sourceLevel, if_pos hp2] using ht0
    have htA : t < potential params u1 0 := by
      change potential params u1 x < _
      rw [hfull1]
      exact ground_potential_center_gt hu1 hN ha w1 theta1 hn
    have htA2 : t < potential params u2 0 := by simpa only [hA] using htA
    have hi := congrArg Prod.fst (hstate (x := t) ⟨ht, by simpa only [hA, min_self] using htA⟩)
    change inverseRadius params u1 theta1 t = inverseRadius params u2 theta2 t at hi
    have hl : inverseRadius params u1 theta1 t = ‖x‖ := by
      change inverseRadius params u1 theta1 (potential params u1 x) = _
      rw [hfull1]
      exact ground_inverseRadius_left hu1 hN ha w1 theta1 hn.le
    have hr2 : inverseRadius params u2 theta2 t = ‖x‖ := hi.symm.trans hl
    have hv := (ground_inverseRadius_mem_and_right hu2 w2 theta2 ht0 htA2.le).2
    rw [hr2] at hv
    exact hv.symm.trans hfull2.symm

theorem ground_eq_ae_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  rcases lt_or_ge params.p 2 with hp2 | hp2
  · have hV := ground_potential_eq_subcritical_of_interior_data hu1 hu2 hN ha w1 w2 hp2
      theta1 theta2 hc0 hc1 hc2 heq
    have h1 := (ground_canonical_p_lt_two w1 hu1 hp2).1
    have h2 := (ground_canonical_p_lt_two w2 hu2 hp2).1
    have hrep : positiveGroundRepresentative params u1 = positiveGroundRepresentative params u2 := by
      funext x
      change branchInverse params.p params.q 0 (potential params u1 x) =
        branchInverse params.p params.q 0 (potential params u2 x)
      rw [hV]
    rw [hrep] at h1
    exact h1.trans h2.symm
  · exact ground_eq_ae_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
      (ground_supportRadius_eq_of_interior_data hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
        hc0 hc1 hc2 heq)

theorem ground_eq_ae_of_critical_inverseRadius_zero {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (hr : inverseRadius params u1 theta1 c = inverseRadius params u2 theta2 c)
    (hd : deriv (fun t : ℝ => inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t) c = 0) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  have hD1 : HasDerivAt (inverseRadius params u1 theta1)
      (deriv (inverseRadius params u1 theta1) c) c :=
    (ground_inverseState_hasDerivAt hu1 hN ha w1 theta1 hc0 hc1).differentiableAt.fst.hasDerivAt
  have hD2 : HasDerivAt (inverseRadius params u2 theta2)
      (deriv (inverseRadius params u2 theta2) c) c :=
    (ground_inverseState_hasDerivAt hu2 hN ha w2 theta2 hc0 hc2).differentiableAt.fst.hasDerivAt
  have hdz : deriv (inverseRadius params u1 theta1) c - deriv (inverseRadius params u2 theta2) c = 0 := by
    rw [← (hD1.sub hD2).deriv]
    exact hd
  exact ground_eq_ae_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2 hc0 hc1 hc2
    (Prod.ext hr (sub_eq_zero.mp hdz))

theorem ground_inverseRadius_zero_transverse {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2)
    (hr : inverseRadius params u1 theta1 c = inverseRadius params u2 theta2 c) :
    deriv (fun t : ℝ => inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t) c ≠ 0 := by
  intro hd
  exact hne (ground_eq_ae_of_critical_inverseRadius_zero hu1 hu2 hN ha w1 w2 theta1 theta2
    hc0 hc1 hc2 hr hd)

end TfcTf000.NewtonInteriorIdentity
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace TfcTf000.NewtonCenterUniqueness

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonMonotonicity TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint TfcTf000.NewtonInteriorIdentity

private theorem radial_integral_contraction {N : ℕ} (hN : 1 ≤ N)
    {F V1 V2 D1 D2 : ℝ → ℝ} {S : Set ℝ} {K : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (hF : LipschitzOnWith K F S)
    (hc1 : ContinuousOn V1 (Icc 0 R)) (hc2 : ContinuousOn V2 (Icc 0 R))
    (hD1 : ContinuousOn D1 (Icc 0 R)) (hD2 : ContinuousOn D2 (Icc 0 R))
    (hm1 : MapsTo V1 (Icc 0 R) S) (hm2 : MapsTo V2 (Icc 0 R) S)
    (hd1 : ∀ r ∈ Ioo 0 R, HasDerivAt V1 (D1 r) r)
    (hd2 : ∀ r ∈ Ioo 0 R, HasDerivAt V2 (D2 r) r)
    (hi1 : ∀ r ∈ Ioc 0 R,
      D1 r = -(∫ s in (0 : ℝ)..r, s ^ (N - 1) * F (V1 s)) / r ^ (N - 1))
    (hi2 : ∀ r ∈ Ioc 0 R,
      D2 r = -(∫ s in (0 : ℝ)..r, s ^ (N - 1) * F (V2 s)) / r ^ (N - 1))
    (hcenter : V1 0 = V2 0) (hcon : (K : ℝ) * R ^ 2 / (2 * (N : ℝ)) < 1) :
    EqOn V1 V2 (Icc 0 R) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hden : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsucc
  have hpow (r : ℝ) : (∫ s in (0 : ℝ)..r, s ^ (N - 1)) = r ^ N / (N : ℝ) := by
    simpa only [hsucc, hden, zero_pow (by omega : N ≠ 0), sub_zero] using
      (integral_pow (a := (0 : ℝ)) (b := r) (N - 1))
  obtain ⟨rMax, hrMax, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hR.le) (hc1.sub hc2).norm
  let M : ℝ := ‖V1 rMax - V2 rMax‖
  have hM : 0 ≤ M := norm_nonneg _
  have hbound : ∀ r ∈ Icc 0 R, ‖V1 r - V2 r‖ ≤ M := fun _ hr => hMax hr
  have hFc1 : ContinuousOn (fun r => F (V1 r)) (Icc 0 R) := hF.continuousOn.comp hc1 hm1
  have hFc2 : ContinuousOn (fun r => F (V2 r)) (Icc 0 R) := hF.continuousOn.comp hc2 hm2
  have hweight : Continuous (fun s : ℝ => s ^ (N - 1)) := by fun_prop
  have hdbound : ∀ r ∈ Ioc 0 R, ‖D1 r - D2 r‖ ≤ (K : ℝ) * M * r / (N : ℝ) := by
    intro r hr
    have hw := pow_pos hr.1 (N - 1)
    have hiF1 : IntervalIntegrable (fun s : ℝ => s ^ (N - 1) * F (V1 s)) volume 0 r :=
      ((hweight.continuousOn.mul hFc1).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1.le
    have hiF2 : IntervalIntegrable (fun s : ℝ => s ^ (N - 1) * F (V2 s)) volume 0 r :=
      ((hweight.continuousOn.mul hFc2).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1.le
    have hsubtract : (∫ s in (0 : ℝ)..r, s ^ (N - 1) * (F (V1 s) - F (V2 s))) =
        (∫ s in (0 : ℝ)..r, s ^ (N - 1) * F (V1 s)) -
        (∫ s in (0 : ℝ)..r, s ^ (N - 1) * F (V2 s)) := by
      simp only [mul_sub]
      exact intervalIntegral.integral_sub hiF1 hiF2
    have heq : D1 r - D2 r =
        -(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (F (V1 s) - F (V2 s))) / r ^ (N - 1) := by
      rw [hi1 r hr, hi2 r hr, hsubtract]
      ring
    have hJ : ‖(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (F (V1 s) - F (V2 s)))‖ ≤
        (K : ℝ) * M * (r ^ N / (N : ℝ)) := by
      have hb : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc 0 r →
          ‖s ^ (N - 1) * (F (V1 s) - F (V2 s))‖ ≤ (K : ℝ) * M * s ^ (N - 1) := by
        apply Eventually.of_forall
        intro s hs
        have hsR : s ∈ Icc 0 R := ⟨hs.1.le, hs.2.trans hr.2⟩
        have hLip : ‖F (V1 s) - F (V2 s)‖ ≤ (K : ℝ) * ‖V1 s - V2 s‖ := by
          simpa only [dist_eq_norm] using hF.dist_le_mul _ (hm1 hsR) _ (hm2 hsR)
        have hLs := hLip.trans (mul_le_mul_of_nonneg_left (hbound s hsR) K.coe_nonneg)
        calc
          _ = s ^ (N - 1) * ‖F (V1 s) - F (V2 s)‖ := by
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le _)]
          _ ≤ s ^ (N - 1) * ((K : ℝ) * M) := mul_le_mul_of_nonneg_left hLs (pow_nonneg hs.1.le _)
          _ = _ := by ring
      have hib : IntervalIntegrable (fun s : ℝ => (K : ℝ) * M * s ^ (N - 1)) volume 0 r :=
        (continuous_const.mul hweight).intervalIntegrable 0 r
      have h := intervalIntegral.norm_integral_le_of_norm_le hr.1.le hb hib
      rwa [intervalIntegral.integral_const_mul, hpow r] at h
    have hp : r ^ N = r ^ (N - 1) * r :=
      (congrArg (fun n : ℕ => r ^ n) hsucc).symm.trans (pow_succ r (N - 1))
    calc
      _ = ‖(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (F (V1 s) - F (V2 s)))‖ / r ^ (N - 1) := by
        simp only [heq, norm_div, norm_neg, Real.norm_eq_abs, abs_of_pos hw]
      _ ≤ ((K : ℝ) * M * (r ^ N / (N : ℝ))) / r ^ (N - 1) :=
        div_le_div_of_nonneg_right hJ hw.le
      _ = _ := by rw [hp]; field_simp [hw.ne', hn.ne'] <;> ring
  have hVbound : ∀ r ∈ Icc 0 R, ‖V1 r - V2 r‖ ≤ (K : ℝ) * M * r ^ 2 / (2 * (N : ℝ)) := by
    intro r hr
    by_cases hz : r = 0
    · subst r
      simp only [hcenter, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div, le_refl]
    · have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
      have hiD : IntervalIntegrable (fun s => D1 s - D2 s) volume 0 r :=
        ((hD1.sub hD2).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
      have hFTC : (∫ s in (0 : ℝ)..r, D1 s - D2 s) = V1 r - V2 r := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
          ((hc1.sub hc2).mono (Icc_subset_Icc le_rfl hr.2))
          (fun s hs => (hd1 s ⟨hs.1, hs.2.trans_le hr.2⟩).sub (hd2 s ⟨hs.1, hs.2.trans_le hr.2⟩)) hiD
        dsimp only [Pi.sub_apply] at h
        rw [hcenter, sub_self, sub_zero] at h
        exact h
      have hb : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc 0 r →
          ‖D1 s - D2 s‖ ≤ ((K : ℝ) * M / (N : ℝ)) * s :=
        Eventually.of_forall (fun s hs => by
          have h := hdbound s ⟨hs.1, hs.2.trans hr.2⟩
          convert h using 1 <;> ring)
      have hib : IntervalIntegrable (fun s : ℝ => ((K : ℝ) * M / (N : ℝ)) * s) volume 0 r :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 r
      calc
        _ = ‖(∫ s in (0 : ℝ)..r, D1 s - D2 s)‖ := congrArg norm hFTC.symm
        _ ≤ ∫ s in (0 : ℝ)..r, ((K : ℝ) * M / (N : ℝ)) * s :=
          intervalIntegral.norm_integral_le_of_norm_le hr.1 hb hib
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
          field_simp [hn.ne'] <;> ring
  have hsquare : rMax ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hrMax.1 hR.le).mpr hrMax.2
  have hmcon : M ≤ ((K : ℝ) * R ^ 2 / (2 * (N : ℝ))) * M := by
    calc
      _ ≤ (K : ℝ) * M * rMax ^ 2 / (2 * (N : ℝ)) := hVbound rMax hrMax
      _ ≤ (K : ℝ) * M * R ^ 2 / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare (mul_nonneg K.coe_nonneg hM))
          (mul_nonneg (by norm_num) hn.le)
      _ = _ := by ring
  have hMzero : M = 0 := by
    by_contra hz
    have hp : 0 < M := lt_of_le_of_ne hM (Ne.symm hz)
    have hlt := mul_lt_mul_of_pos_right hcon hp
    rw [one_mul] at hlt
    exact (hmcon.trans_lt hlt).false
  intro r hr
  have hnorm : ‖V1 r - V2 r‖ = 0 := le_antisymm
    (by simpa only [hMzero] using hbound r hr) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private theorem ground_ray_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (theta : UnitSphere params.N) :
    Continuous (rayPotential params u theta) := by
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  change Continuous (fun r : ℝ => potential params u (r • theta.1))
  exact (hu.isSolution.potential_continuous hu.isAdmissible).comp hray

private theorem ground_ray_deriv_continuousOn_nonneg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    ContinuousOn (deriv (rayPotential params u theta)) (Ici (0 : ℝ)) := by
  intro r hr
  change ContinuousWithinAt (deriv (fun s : ℝ => potential params u (s • theta.1))) (Ici (0 : ℝ)) r
  by_cases hz : r = 0
  · subst r
    exact (ground_hasDerivAt_deriv_center_reaction hu hN ha w theta).continuousAt.continuousWithinAt
  · exact (solution_potential_deriv_continuousAt hu.isSolution hu.isAdmissible hN ha w theta
      (lt_of_le_of_ne (mem_Ici.mp hr) (Ne.symm hz))).continuousWithinAt

private theorem ground_ray_deriv_eq_source_mass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hi : ∀ s ∈ Ioc 0 r, params.p < 2 ∨ s < w.supportRadius) :
    deriv (rayPotential params u theta) r =
      -(∫ s in (0 : ℝ)..r, s ^ (params.N - 1) * sourceReaction params (rayPotential params u theta s)) /
        r ^ (params.N - 1) := by
  have hcast : ((params.N - 1 : ℕ) : ℝ) = (params.N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ params.N), Nat.cast_one]
  change deriv (fun s : ℝ => potential params u (s • theta.1)) r = _
  rw [solution_potential_deriv hu.isSolution hu.isAdmissible hN ha w theta hr, radialMass]
  simp only [← hcast, Real.rpow_natCast]
  have heq : (∫ s in (0 : ℝ)..r, s ^ (params.N - 1) * (|w.radial s| ^ params.p)) =
      (∫ s in (0 : ℝ)..r, s ^ (params.N - 1) * sourceReaction params (rayPotential params u theta s)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro s hs
    change s ^ (params.N - 1) * (|w.radial s| ^ params.p) =
      s ^ (params.N - 1) * sourceReaction params (potential params u (s • theta.1))
    rw [ground_density_eq_reaction hu w theta hs.1 (hi s ⟨hs.1, hs.2.le⟩)]
  rw [heq]

theorem ground_ray_eqOn_near_center_of_center_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (heq : potential params u1 0 = potential params u2 0) :
    ∃ R : ℝ, 0 < R ∧ EqOn (rayPotential params u1 theta1) (rayPotential params u2 theta2) (Icc 0 R) := by
  have hA := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have hF : ContDiffAt ℝ 1 (sourceReaction params) (potential params u1 0) :=
    (sourceReaction_contDiffAt hu1.isAdmissible hA).of_le (by simp)
  obtain ⟨K, S, hS, hLip⟩ := hF.exists_lipschitzOnWith
  have hc1 := ground_ray_continuous hu1 theta1
  have hc2 := ground_ray_continuous hu2 theta2
  have ht1 : Tendsto (rayPotential params u1 theta1) (𝓝 (0 : ℝ)) (𝓝 (potential params u1 0)) := by
    simpa only [rayPotential, zero_smul] using hc1.tendsto 0
  have ht2 : Tendsto (rayPotential params u2 theta2) (𝓝 (0 : ℝ)) (𝓝 (potential params u1 0)) := by
    simpa only [rayPotential, zero_smul, ← heq] using hc2.tendsto 0
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), rayPotential params u1 theta1 r ∈ S := ht1.eventually hS
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), rayPotential params u2 theta2 r ∈ S := ht2.eventually hS
  have hc : Continuous (fun r : ℝ => (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ))) := by fun_prop
  have htC : Tendsto (fun r : ℝ => (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ)))
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div] using hc.tendsto 0
  have hcon : ∀ᶠ r in 𝓝 (0 : ℝ), (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ)) < 1 :=
    htC.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hs1 : ∀ᶠ r in 𝓝 (0 : ℝ), params.p < 2 ∨ r < w1.supportRadius := by
    by_cases hp2 : params.p < 2
    · exact Eventually.of_forall (fun _ => Or.inl hp2)
    · exact (eventually_lt_nhds (ground_compact_boundary hu1 w1 (le_of_not_gt hp2) theta1).1).mono
        (fun _ hr => Or.inr hr)
  have hs2 : ∀ᶠ r in 𝓝 (0 : ℝ), params.p < 2 ∨ r < w2.supportRadius := by
    by_cases hp2 : params.p < 2
    · exact Eventually.of_forall (fun _ => Or.inl hp2)
    · exact (eventually_lt_nhds (ground_compact_boundary hu2 w2 (le_of_not_gt hp2) theta2).1).mono
        (fun _ hr => Or.inr hr)
  have hpack : ∀ᶠ r in 𝓝 (0 : ℝ), rayPotential params u1 theta1 r ∈ S ∧
      rayPotential params u2 theta2 r ∈ S ∧ (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ)) < 1 ∧
      (params.p < 2 ∨ r < w1.supportRadius) ∧ (params.p < 2 ∨ r < w2.supportRadius) := by
    filter_upwards [h1, h2, hcon, hs1, hs2] with r hr1 hr2 hc hr3 hr4
    exact ⟨hr1, hr2, hc, hr3, hr4⟩
  obtain ⟨eps, heps, hball⟩ := Metric.eventually_nhds_iff.mp hpack
  let R : ℝ := eps / 2
  have hR : 0 < R := half_pos heps
  have hhalf : R < eps := half_lt_self heps
  have hgood : ∀ r ∈ Icc 0 R, rayPotential params u1 theta1 r ∈ S ∧
      rayPotential params u2 theta2 r ∈ S ∧ (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ)) < 1 ∧
      (params.p < 2 ∨ r < w1.supportRadius) ∧ (params.p < 2 ∨ r < w2.supportRadius) := by
    intro r hr
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact hr.2.trans_lt hhalf
  refine ⟨R, hR, radial_integral_contraction (by omega : 1 ≤ params.N) hR hLip
    hc1.continuousOn hc2.continuousOn
    ((ground_ray_deriv_continuousOn_nonneg hu1 hN ha w1 theta1).mono (fun _ ht => ht.1))
    ((ground_ray_deriv_continuousOn_nonneg hu2 hN ha w2 theta2).mono (fun _ ht => ht.1))
    (fun _ ht => (hgood _ ht).1) (fun _ ht => (hgood _ ht).2.1) ?_ ?_ ?_ ?_ ?_
    (hgood R ⟨hR.le, le_rfl⟩).2.2.1⟩
  · intro r hr
    change HasDerivAt (fun s : ℝ => potential params u1 (s • theta1.1))
      (deriv (fun s : ℝ => potential params u1 (s • theta1.1)) r) r
    exact (solution_potential_hasDerivAt hu1.isSolution hu1.isAdmissible hN ha w1 theta1 hr.1).differentiableAt.hasDerivAt
  · intro r hr
    change HasDerivAt (fun s : ℝ => potential params u2 (s • theta2.1))
      (deriv (fun s : ℝ => potential params u2 (s • theta2.1)) r) r
    exact (solution_potential_hasDerivAt hu2.isSolution hu2.isAdmissible hN ha w2 theta2 hr.1).differentiableAt.hasDerivAt
  · intro r hr
    exact ground_ray_deriv_eq_source_mass hu1 hN ha w1 theta1 hr.1
      (fun s hs => (hgood s ⟨hs.1.le, hs.2.trans hr.2⟩).2.2.2.1)
  · intro r hr
    exact ground_ray_deriv_eq_source_mass hu2 hN ha w2 theta2 hr.1
      (fun s hs => (hgood s ⟨hs.1.le, hs.2.trans hr.2⟩).2.2.2.2)
  · simpa only [rayPotential, zero_smul] using heq

theorem ground_eq_ae_of_center_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (heq : potential params u1 0 = potential params u2 0) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  obtain ⟨R, hR, hlocal⟩ := ground_ray_eqOn_near_center_of_center_eq hu1 hu2 hN ha w1 w2 theta1 theta2 heq
  have hA := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have ht : Tendsto (rayPotential params u1 theta1) (𝓝[>] (0 : ℝ)) (𝓝 (potential params u1 0)) := by
    simpa only [rayPotential, zero_smul] using
      ((ground_ray_continuous hu1 theta1).tendsto 0).mono_left nhdsWithin_le_nhds
  have hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < R ∧ sourceLevel params < rayPotential params u1 theta1 r := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds,
      ht.eventually (eventually_gt_nhds hA)] with r hr0 hrR hrV
    exact ⟨mem_Ioi.mp hr0, hrR, hrV⟩
  obtain ⟨r, hr0, hrR, hrV⟩ := hg.exists
  have hval : rayPotential params u1 theta1 r = rayPotential params u2 theta2 r := hlocal ⟨hr0.le, hrR.le⟩
  have hevent : rayPotential params u1 theta1 =ᶠ[𝓝 r] rayPotential params u2 theta2 := by
    filter_upwards [Icc_mem_nhds hr0 hrR] with s hs
    exact hlocal hs
  have hd : deriv (rayPotential params u1 theta1) r = deriv (rayPotential params u2 theta2) r := hevent.deriv_eq
  have ht0 : 0 < rayPotential params u1 theta1 r := hu1.isSolution.potential_pos hu1.isAdmissible _
  have ht1 : rayPotential params u1 theta1 r < potential params u1 0 := ground_potential_center_gt hu1 hN ha w1 theta1 hr0
  have ht2 : rayPotential params u1 theta1 r < potential params u2 0 := by
    rw [hval]
    exact ground_potential_center_gt hu2 hN ha w2 theta2 hr0
  have hleft1 := ground_inverseRadius_left hu1 hN ha w1 theta1 hr0.le
  have hleft2 : inverseRadius params u2 theta2 (rayPotential params u1 theta1 r) = r := by
    rw [hval]
    exact ground_inverseRadius_left hu2 hN ha w2 theta2 hr0.le
  have hspeed : inverseSpeed params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseSpeed params u2 theta2 (rayPotential params u1 theta1 r) := by
    change -deriv (rayPotential params u1 theta1) (inverseRadius params u1 theta1 (rayPotential params u1 theta1 r)) =
      -deriv (rayPotential params u2 theta2) (inverseRadius params u2 theta2 (rayPotential params u1 theta1 r))
    rw [hleft1, hleft2, hd]
  have hstate : inverseState params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseState params u2 theta2 (rayPotential params u1 theta1 r) := by
    apply Prod.ext
    · change inverseRadius params u1 theta1 (rayPotential params u1 theta1 r) =
        inverseRadius params u2 theta2 (rayPotential params u1 theta1 r)
      rw [hleft1, hleft2]
    · change deriv (inverseRadius params u1 theta1) (rayPotential params u1 theta1 r) =
        deriv (inverseRadius params u2 theta2) (rayPotential params u1 theta1 r)
      rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv,
        (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2).deriv, hspeed]
  exact ground_eq_ae_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2 hrV ht1 ht2 hstate

theorem ground_center_ne_of_not_ae {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    potential params u1 0 ≠ potential params u2 0 :=
  fun heq => hne (ground_eq_ae_of_center_eq hu1 hu2 hN ha w1 w2 theta1 theta2 heq)

end TfcTf000.NewtonCenterUniqueness
end

noncomputable section

namespace TfcTf000.NewtonScalarSigns

def kPrime (p q x : ℝ) : ℝ :=
  ((2 - p) ^ 2 / 2 + (q - p) ^ 2 / q * x) / ((2 - p) + (q - p) * x)

def crossingThreshold (N p q : ℝ) : ℝ :=
  q * (2 - p) * (N * p - N - 2) / ((q - p) * ((N + 2) * q - 2 * N * p))

theorem primitive_factor_positive {p q : ℝ} (hp : 0 < p) (hq : 2 < q) :
    0 < (q - p) / q - (2 - p) / 2 := by
  have hq0 : 0 < q := by linarith
  have hid : (q - p) / q - (2 - p) / 2 = p * (q - 2) / (2 * q) := by
    field_simp [hq0.ne']
    <;> ring
  rw [hid]
  positivity

theorem kPrime_hasDerivAt {p q x : ℝ} (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * x ≠ 0) :
    HasDerivAt (kPrime p q)
      ((2 - p) * (q - p) * ((q - p) / q - (2 - p) / 2) /
        ((2 - p) + (q - p) * x) ^ 2) x := by
  have hn := (hasDerivAt_const x ((2 - p) ^ 2 / 2)).add
    ((hasDerivAt_id x).const_mul ((q - p) ^ 2 / q))
  have hd := (hasDerivAt_const x (2 - p)).add ((hasDerivAt_id x).const_mul (q - p))
  apply (hn.div hd hden).congr_deriv
  dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
  field_simp [hq, hden]
  <;> ring

theorem kPrime_sub_tail {p q x : ℝ} (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * x ≠ 0) :
    kPrime p q x - (q - p) / q =
      (p - 2) * ((q - p) / q - (2 - p) / 2) / ((2 - p) + (q - p) * x) := by
  unfold kPrime
  field_simp [hq, hden]
  <;> ring

theorem kPrime_ge_tail_of_compact {p q x : ℝ} (hp : 2 ≤ p) (hpq : p < q)
    (hden : 0 < (2 - p) + (q - p) * x) :
    (q - p) / q ≤ kPrime p q x := by
  have hq : 2 < q := lt_of_le_of_lt hp hpq
  have hpos := primitive_factor_positive (by linarith : 0 < p) hq
  have hid := kPrime_sub_tail (by linarith : q ≠ 0) hden.ne'
  have hnon : 0 ≤ (p - 2) * ((q - p) / q - (2 - p) / 2) /
      ((2 - p) + (q - p) * x) := div_nonneg (mul_nonneg (by linarith) hpos.le) hden.le
  linarith

theorem tail_above_dimension_threshold {N p q : ℝ} (hN : 0 < N) (hq : 0 < q)
    (hadm : 2 * N * p < (N + 2) * q) :
    (N - 2) / (2 * N) < (q - p) / q := by
  apply (div_lt_div_iff₀ (by positivity : 0 < 2 * N) hq).2
  nlinarith

theorem kPrime_compact_strict_sign {N p q x : ℝ} (hN : 0 < N)
    (hp : 2 ≤ p) (hpq : p < q) (hadm : 2 * N * p < (N + 2) * q)
    (hden : 0 < (2 - p) + (q - p) * x) :
    (N - 2) / (2 * N) < kPrime p q x := by
  exact lt_of_lt_of_le (tail_above_dimension_threshold hN (by linarith) hadm)
    (kPrime_ge_tail_of_compact hp hpq hden)

theorem kPrime_at_jump {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    kPrime p q (q * (p - 2) / (2 * (q - p))) = 1 := by
  have hq : q ≠ 0 := by linarith
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have hden : (2 - p) + (q - p) * (q * (p - 2) / (2 * (q - p))) =
      (p - 2) * (q - 2) / 2 := by
    field_simp [hqp]
    <;> ring
  have hdenpos : 0 < (p - 2) * (q - 2) / 2 := by
    apply div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  unfold kPrime
  rw [hden]
  apply (div_eq_iff hdenpos.ne').2
  field_simp [hq, hqp]
  <;> ring

theorem crossingThreshold_pos {N p q : ℝ} (hN : 0 < N) (hp : p < 2)
    (hq : 0 < q) (hpq : p < q) (hlower : N + 2 < N * p)
    (hupper : 2 * N * p < (N + 2) * q) :
    0 < crossingThreshold N p q := by
  unfold crossingThreshold
  exact div_pos (mul_pos (mul_pos hq (sub_pos.mpr hp)) (by linarith))
    (mul_pos (sub_pos.mpr hpq) (by linarith))

theorem kPrime_sub_threshold {N p q x : ℝ} (hN : N ≠ 0) (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * x ≠ 0) :
    kPrime p q x - (N - 2) / (2 * N) =
      ((q - p) * ((N + 2) * q - 2 * N * p) * x - q * (2 - p) * (N * p - N - 2)) /
        (2 * N * q * ((2 - p) + (q - p) * x)) := by
  unfold kPrime
  field_simp [hN, hq, hden]
  <;> ring

theorem kPrime_subcritical_sign_iff {N p q x : ℝ} (hN : 0 < N)
    (hp : p < 2) (hq : 0 < q) (hpq : p < q)
    (hupper : 2 * N * p < (N + 2) * q) (hx : 0 ≤ x) :
    (N - 2) / (2 * N) < kPrime p q x ↔ crossingThreshold N p q < x := by
  have hden : 0 < (2 - p) + (q - p) * x := by
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hp) (mul_nonneg (sub_pos.mpr hpq).le hx)
  have hA : 0 < (q - p) * ((N + 2) * q - 2 * N * p) :=
    mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hupper)
  rw [← sub_pos, kPrime_sub_threshold hN.ne' hq.ne' hden.ne',
    div_pos_iff_of_pos_right (by positivity : 0 < 2 * N * q * ((2 - p) + (q - p) * x)),
    sub_pos]
  unfold crossingThreshold
  rw [div_lt_iff₀ hA]
  ring_nf

end TfcTf000.NewtonScalarSigns
end
