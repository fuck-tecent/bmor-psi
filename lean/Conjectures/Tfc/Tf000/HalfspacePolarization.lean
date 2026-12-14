import Conjectures.Tfc.Tf000.FixedCostInteraction
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Actual Euclidean reflection and original-domain halfspace polarization

Claim TfcTf000-F029. Burchard's 2009 rearrangement notes, Theorem 2.10 proof
pp. 19--20, and Burchard--Hajaiej, Lemma 6.3, specialize to two equal
functions. This file constructs the actual Euclidean reflection and the
max/min polarization, and proves exact original-domain cost preservation.
No rearrangement, equality classification, or ground-state radiality is
assumed. Root owns promotion and the actual guarded formal check.
-/

noncomputable section


open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical

namespace TfcTf000.HalfspacePolarization

def linearReflection {N : ℕ} (n : Space N) : Space N ≃ₗᵢ[ℝ] Space N :=
  (ℝ ∙ n)ᗮ.reflection

def reflection {N : ℕ} (n : Space N) (t : ℝ) (x : Space N) : Space N :=
  linearReflection n (x - t • n) + t • n

def side {N : ℕ} (n : Space N) (t : ℝ) : Set (Space N) :=
  {x | t < ⟪n, x⟫_ℝ}

def polarize {N : ℕ} (n : Space N) (t : ℝ) (u : Profile N) : Profile N :=
  fun x => if x ∈ side n t then max (u x) (u (reflection n t x))
    else min (u x) (u (reflection n t x))

theorem reflection_involutive {N : ℕ} (n : Space N) (t : ℝ) :
    Function.Involutive (reflection n t) := by
  intro x
  simp [reflection, linearReflection]

theorem reflection_continuous {N : ℕ} (n : Space N) (t : ℝ) :
    Continuous (reflection n t) :=
  ((linearReflection n).continuous.comp (continuous_id.sub continuous_const)).add
    continuous_const

theorem reflection_measurableEmbedding {N : ℕ} (n : Space N) (t : ℝ) :
    MeasurableEmbedding (reflection n t) := by
  change MeasurableEmbedding (fun x : Space N => linearReflection n (x - t • n) + t • n)
  simpa only [reflection, Function.comp_def, sub_eq_add_neg,
    MeasurableEquiv.coe_addRight, LinearIsometryEquiv.coe_toMeasurableEquiv] using
    (MeasurableEquiv.addRight (t • n)).measurableEmbedding.comp
      ((linearReflection n).toMeasurableEquiv.measurableEmbedding.comp
        (MeasurableEquiv.addRight (-(t • n))).measurableEmbedding)

theorem reflection_measurePreserving {N : ℕ} (n : Space N) (t : ℝ) :
    MeasurePreserving (reflection n t) (lebesgue N) (lebesgue N) := by
  have hlin : MeasurePreserving (linearReflection n) (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact (linearReflection n).measurePreserving
  have hminus : MeasurePreserving (fun x : Space N => x - t • n)
      (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact measurePreserving_sub_right volume (t • n)
  have hplus : MeasurePreserving (fun x : Space N => x + t • n)
      (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact measurePreserving_add_right volume (t • n)
  exact hplus.comp (hlin.comp hminus)

theorem linearReflection_apply {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (x : Space N) : linearReflection n x = x - (2 * ⟪n, x⟫_ℝ) • n := by
  rw [linearReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, hn]
  simp only [RCLike.ofReal_one, one_pow, div_one, neg_sub]
  rw [two_smul ℕ, ← add_smul, ← two_mul]

theorem reflection_apply {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x : Space N) :
    reflection n t x = x - (2 * (⟪n, x⟫_ℝ - t)) • n := by
  rw [reflection, linearReflection_apply hn]
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one]
  abel

theorem reflection_height {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x : Space N) : ⟪n, reflection n t x⟫_ℝ = 2 * t - ⟪n, x⟫_ℝ := by
  rw [reflection_apply hn]
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one]
  ring

theorem reflection_eq_self_of_height {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x : Space N} (hx : ⟪n, x⟫_ℝ = t) : reflection n t x = x := by
  simp [reflection_apply hn, hx]

theorem side_measurable {N : ℕ} (n : Space N) (t : ℝ) : MeasurableSet (side n t) :=
  measurableSet_lt measurable_const
    ((continuous_const.inner continuous_id).measurable)

theorem reflection_sub_norm {N : ℕ} (n : Space N) (t : ℝ) (x y : Space N) :
    ‖reflection n t x - reflection n t y‖ = ‖x - y‖ := by
  have h : reflection n t x - reflection n t y = linearReflection n (x - y) := by
    simp only [reflection, map_sub]
    abel
  rw [h, (linearReflection n).norm_map]

theorem cross_distance_sq_gap {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x y : Space N) :
    ‖x - reflection n t y‖ ^ 2 - ‖x - y‖ ^ 2 =
      4 * (⟪n, x⟫_ℝ - t) * (⟪n, y⟫_ℝ - t) := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    reflection_apply hn]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, hn, mul_one, sq_abs, one_pow]
  rw [real_inner_comm x n, real_inner_comm y n]
  ring

theorem same_side_distance_lt_cross {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x y : Space N} (hx : x ∈ side n t) (hy : y ∈ side n t) :
    ‖x - y‖ < ‖x - reflection n t y‖ := by
  have hpos : 0 < 4 * (⟪n, x⟫_ℝ - t) * (⟪n, y⟫_ℝ - t) := by
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx)) (sub_pos.mpr hy)
  have hgap := cross_distance_sq_gap hn t x y
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  linarith

theorem polarize_eq_one_of_pair {N : ℕ} (n : Space N) (t : ℝ)
    (u : Profile N) (x : Space N) :
    polarize n t u x = u x ∨ polarize n t u x = u (reflection n t x) := by
  unfold polarize
  split_ifs
  · rcases le_total (u x) (u (reflection n t x)) with h | h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_left h)
  · rcases le_total (u x) (u (reflection n t x)) with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)

theorem polarize_norm_le_pair {N : ℕ} (n : Space N) (t : ℝ)
    (u : Profile N) (x : Space N) :
    ‖polarize n t u x‖ ≤ ‖u x‖ + ‖u (reflection n t x)‖ := by
  rcases polarize_eq_one_of_pair n t u x with h | h
  · rw [h]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [h]
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- Pair sums hold for arbitrary scalar transforms, including their zero
values. This proves cost preservation without an infinite-space zero-atom
equimeasurability-to-IdentDistrib assumption. -/
theorem polarize_pair_sum {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (u : Profile N) (F : ℝ → ℝ) (x : Space N) :
    F (polarize n t u x) + F (polarize n t u (reflection n t x)) =
      F (u x) + F (u (reflection n t x)) := by
  by_cases hheight : ⟪n, x⟫_ℝ = t
  · have hfix := reflection_eq_self_of_height hn hheight
    simp [polarize, hfix]
  · have hflip : reflection n t x ∈ side n t ↔ x ∉ side n t := by
      change t < ⟪n, reflection n t x⟫_ℝ ↔ ¬ t < ⟪n, x⟫_ℝ
      rw [reflection_height hn, not_lt]
      constructor
      · intro h
        linarith
      · intro h
        have hlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne h hheight
        linarith
    have hinvol := reflection_involutive n t x
    by_cases hside : x ∈ side n t
    · have hother : reflection n t x ∉ side n t := by
        intro hother
        exact hflip.mp hother hside
      simp only [polarize, hside, hother, if_true, if_false, hinvol]
      rcases le_total (u x) (u (reflection n t x)) with h | h
      · rw [max_eq_right h, min_eq_right h]
        exact add_comm _ _
      · rw [max_eq_left h, min_eq_left h]
    · have hother : reflection n t x ∈ side n t := hflip.mpr hside
      simp only [polarize, hside, hother, if_true, if_false, hinvol]
      rcases le_total (u x) (u (reflection n t x)) with h | h
      · rw [min_eq_left h, max_eq_left h]
      · rw [min_eq_right h, max_eq_right h]
        exact add_comm _ _

theorem polarize_aestronglyMeasurable {N : ℕ} (n : Space N) (t : ℝ)
    {u : Profile N} (hu : AEStronglyMeasurable u (lebesgue N)) :
    AEStronglyMeasurable (polarize n t u) (lebesgue N) := by
  have hcomp : AEStronglyMeasurable (u ∘ reflection n t) (lebesgue N) :=
    hu.comp_quasiMeasurePreserving (reflection_measurePreserving n t).quasiMeasurePreserving
  have hmax := hu.sup hcomp
  have hmin := hu.inf hcomp
  exact AEStronglyMeasurable.piecewise (side_measurable n t).nullMeasurableSet
    hmax.restrict hmin.restrict

theorem polarize_memLp {N : ℕ} (n : Space N) (t : ℝ) {u : Profile N}
    {p : ℝ≥0∞} (hu : MemLp u p (lebesgue N)) :
    MemLp (polarize n t u) p (lebesgue N) := by
  have href := hu.comp_measurePreserving (reflection_measurePreserving n t)
  have hbound : MemLp (fun x : Space N => ‖u x‖ + ‖u (reflection n t x)‖) p (lebesgue N) :=
    hu.norm.add href.norm
  exact hbound.mono' (polarize_aestronglyMeasurable n t hu.aestronglyMeasurable)
    (Filter.Eventually.of_forall (polarize_norm_le_pair n t u))

theorem polarize_admissible {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (n : Space params.N) (t : ℝ) :
    AdmissibleFunction params (polarize n t u) :=
  ⟨polarize_memLp n t hu.1, polarize_memLp n t hu.2⟩

theorem polarize_nonnegative {N : ℕ} {u : Profile N} (hu : NonnegativeAE u)
    (n : Space N) (t : ℝ) : NonnegativeAE (polarize n t u) := by
  have hcomp := (reflection_measurePreserving n t).quasiMeasurePreserving.ae hu
  filter_upwards [hu, hcomp] with x hx hsx
  rcases polarize_eq_one_of_pair n t u x with h | h
  · rwa [h]
  · rwa [h]

theorem integral_polarize_eq {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (u : Profile N) (F : ℝ → ℝ)
    (hu : Integrable (fun x => F (u x)) (lebesgue N))
    (hv : Integrable (fun x => F (polarize n t u x)) (lebesgue N)) :
    (∫ x, F (polarize n t u x) ∂lebesgue N) =
      ∫ x, F (u x) ∂lebesgue N := by
  have hmp := reflection_measurePreserving n t
  have hme := reflection_measurableEmbedding n t
  have hue : Integrable (fun x => F (u (reflection n t x))) (lebesgue N) :=
    hmp.integrable_comp_of_integrable (g := fun x : Space N => F (u x)) hu
  have hve : Integrable (fun x => F (polarize n t u (reflection n t x))) (lebesgue N) :=
    hmp.integrable_comp_of_integrable (g := fun x : Space N => F (polarize n t u x)) hv
  have heq : (∫ x, F (polarize n t u x) +
      F (polarize n t u (reflection n t x)) ∂lebesgue N) =
      ∫ x, F (u x) + F (u (reflection n t x)) ∂lebesgue N :=
    integral_congr_ae (Filter.Eventually.of_forall (polarize_pair_sum hn t u F))
  rw [integral_add hv hve, integral_add hu hue,
    hmp.integral_comp hme (fun x => F (polarize n t u x)),
    hmp.integral_comp hme (fun x => F (u x))] at heq
  linarith

theorem massL2_polarize {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    massL2 (polarize n t u) = massL2 u :=
  integral_polarize_eq hn t u (fun s => |s| ^ 2) hu.massL2_integrable
    (polarize_admissible hu n t).massL2_integrable

theorem localLq_polarize {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hq : 0 < params.q)
    {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    localLq params.q (polarize n t u) = localLq params.q u :=
  integral_polarize_eq hn t u (fun s => |s| ^ params.q) (hu.localLq_integrable hq)
    ((polarize_admissible hu n t).localLq_integrable hq)

theorem localEnergy_polarize {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hq : 0 < params.q)
    {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    localEnergy params (polarize n t u) = localEnergy params u := by
  unfold localEnergy
  rw [massL2_polarize hu hn t, localLq_polarize hu hq hn t]

theorem polarize_nonzero {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hne : NonzeroAE u)
    {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) : NonzeroAE (polarize n t u) := by
  intro hz
  have hm := (polarize_admissible hu n t).massL2_eq_zero_iff.mpr hz
  rw [massL2_polarize hu hn t] at hm
  exact hne (hu.massL2_eq_zero_iff.mp hm)

/-- This is an actual original-ground consumer. The opposite interaction
inequality and its strict equality cases remain to be proved in the next
file; neither is supplied as an extra hypothesis here. -/
theorem original_ground_interaction_le {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    interaction params (polarize n t u) ≤ interaction params u :=
  hu.interaction_le_of_localEnergy_eq (polarize_admissible hu.isSolution.1 n t)
    (polarize_nonzero hu.isSolution.1 hu.isSolution.2.2.1 hn t)
    (localEnergy_polarize hu.isSolution.1 hu.isAdmissible.q_pos hn t)

end TfcTf000.HalfspacePolarization
