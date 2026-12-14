import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ArchLattice

open NumberField Filter Topology
open scoped ContDiff Classical

noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

/-- The squared Euclidean length, used to cut off the origin smoothly. -/
def shapeEnergy (x : Arch K) : ℝ := ∑ v, ‖x v‖ ^ 2

theorem shapeEnergy_zero (K : Type) [Field K] [NumberField K] :
    shapeEnergy (0 : Arch K) = 0 := by simp [shapeEnergy]

theorem shapeEnergy_smul (r : ℝ) (x : Arch K) :
    shapeEnergy (r • x) = r ^ 2 * shapeEnergy x := by
  simp only [shapeEnergy, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]

theorem contDiff_shapeEnergy (K : Type) [Field K] [NumberField K] :
    ContDiff ℝ ∞ (shapeEnergy (K := K)) := by
  unfold shapeEnergy
  exact ContDiff.sum fun v _ => (contDiff_apply ℝ (fun _ : InfinitePlace K => ℂ) v).norm_sq ℝ

theorem norm_sq_le_shapeEnergy (x : Arch K) (v : InfinitePlace K) :
    ‖x v‖ ^ 2 ≤ shapeEnergy x :=
  Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ v)

theorem pi_norm_sq_le_shapeEnergy (x : Arch K) : ‖x‖ ^ 2 ≤ shapeEnergy x := by
  have hE : 0 ≤ shapeEnergy x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖x‖ ≤ Real.sqrt (shapeEnergy x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun v => ?_
    exact (Real.le_sqrt (norm_nonneg _) hE).mpr (norm_sq_le_shapeEnergy x v)
  exact (Real.le_sqrt (norm_nonneg _) hE).mp h

theorem shapeEnergy_pos {x : Arch K} (hx : x ≠ 0) : 0 < shapeEnergy x :=
  (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (pi_norm_sq_le_shapeEnergy x)

/-- A smooth angular cutoff on a cone with all coordinates comparable. -/
def shapeBump (B : ℝ) (x : Arch K) : ℝ :=
  ∏ v, Real.smoothTransition (B * ‖x v‖ ^ 2 / shapeEnergy x - 1)

theorem shapeBump_nonneg (B : ℝ) (x : Arch K) : 0 ≤ shapeBump B x :=
  Finset.prod_nonneg (fun _ _ => Real.smoothTransition.nonneg _)

theorem shapeBump_of_zero (B : ℝ) {x : Arch K} {v : InfinitePlace K} (hv : x v = 0) :
    shapeBump B x = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ v) (Real.smoothTransition.zero_of_nonpos ?_)
  simp [hv]

theorem shapeBump_zero (B : ℝ) : shapeBump B (0 : Arch K) = 0 :=
  shapeBump_of_zero B (v := Classical.arbitrary (InfinitePlace K)) rfl

theorem shapeBump_smul (B : ℝ) {r : ℝ} (hr : 0 < r) (x : Arch K) :
    shapeBump B (r • x) = shapeBump B x := by
  unfold shapeBump
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [shapeEnergy_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← mul_assoc, mul_comm B (r ^ 2), mul_assoc, mul_div_mul_left _ _ (pow_pos hr 2).ne']

theorem contDiffAt_shapeBump (B : ℝ) {x : Arch K} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (shapeBump B) x := by
  unfold shapeBump
  refine contDiffAt_prod fun v _ => ?_
  have h : ContDiffAt ℝ ∞ (fun y : Arch K => B * ‖y v‖ ^ 2 / shapeEnergy y - 1) x :=
    ((contDiffAt_const.mul
      ((contDiff_apply ℝ (fun _ : InfinitePlace K => ℂ) v).norm_sq ℝ).contDiffAt).div
        (contDiff_shapeEnergy K).contDiffAt (shapeEnergy_pos hx).ne').sub contDiffAt_const
  exact Real.smoothTransition.contDiffAt.comp x h

/-- The cutoff vanishes on a neighborhood of every nonzero vector with
a zero coordinate. No reciprocal is taken near these boundary points. -/
theorem shapeBump_eventually_zero (B : ℝ) {x : Arch K} (hx : x ≠ 0)
    {v : InfinitePlace K} (hv : x v = 0) :
    shapeBump B =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : ContinuousAt (fun y : Arch K => B * ‖y v‖ ^ 2 / shapeEnergy y) x :=
    (continuousAt_const.mul ((continuous_apply _).continuousAt.norm.pow 2)).div
      (contDiff_shapeEnergy K).continuous.continuousAt (shapeEnergy_pos hx).ne'
  have hlt : B * ‖x v‖ ^ 2 / shapeEnergy x < 1 := by simp [hv]
  filter_upwards [hc.eventually (gt_mem_nhds hlt)] with y hy
  exact Finset.prod_eq_zero (Finset.mem_univ v)
    (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le))

theorem shapeBump_support {B : ℝ} (hB : 1 ≤ B) {x : Arch K} (hx : shapeBump B x ≠ 0)
    (v : InfinitePlace K) : ‖x‖ ≤ B * ‖x v‖ := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ shapeBump_zero B)
  have h : 1 ≤ B * ‖x v‖ ^ 2 / shapeEnergy x := by
    by_contra! h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ v)
      (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)))
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hB2 : B ≤ B ^ 2 := by nlinarith only [hB]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).mp
  rw [mul_pow]
  have hE := (le_div_iff₀ (shapeEnergy_pos hx0)).mp h
  rw [one_mul] at hE
  exact (pi_norm_sq_le_shapeEnergy x).trans
    (hE.trans (mul_le_mul_of_nonneg_right hB2 (sq_nonneg _)))

/-- Balanced points belong to the plateau of a sufficiently wide cutoff. -/
theorem shapeBump_eq_one {C : ℝ} {x : Arch K} (hx : x ≠ 0)
    (hbal : ∀ i j, ‖x i‖ ≤ C * ‖x j‖) :
    shapeBump (2 * (Fintype.card (InfinitePlace K) : ℝ) * C ^ 2) x = 1 := by
  refine Finset.prod_eq_one fun v _ => Real.smoothTransition.one_of_one_le ?_
  have hE : shapeEnergy x ≤ (Fintype.card (InfinitePlace K) : ℝ) * (C * ‖x v‖) ^ 2 := by
    have h := Finset.sum_le_card_nsmul Finset.univ (fun i => ‖x i‖ ^ 2) ((C * ‖x v‖) ^ 2)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hbal i v) 2)
    simpa only [Finset.card_univ, nsmul_eq_mul, shapeEnergy] using h
  rw [le_sub_iff_add_le, le_div_iff₀ (shapeEnergy_pos hx)]
  linarith only [hE]

end CMGoldNine
end
