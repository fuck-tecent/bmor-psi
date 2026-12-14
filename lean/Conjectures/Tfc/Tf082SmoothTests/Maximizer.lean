import Conjectures.Tfc.Tf082SmoothTests.Compactness

-- Geometry and scalar sorting reused from public Goldbach c16c29f,
-- lean/Conjectures/Tfc/Tf000/{HalfspacePolarization, PolarizationAlgebra, PolarizationOrbit}.lean.
-- The original modules adapt the TFC 4.32.1 reference source published by Goldbach Proofs.
-- See the Goldbach repository license and commit attribution.
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
namespace TF082.Polar
abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev Profile (N : ℕ) := Space N → ℝ
abbrev lebesgue (N : ℕ) : Measure (Space N) := volume
def NonnegativeAE {N : ℕ} (u : Profile N) := ∀ᵐ x ∂lebesgue N, 0 ≤ u x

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
    Real.norm_eq_abs, hn, mul_one, sq_abs]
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
      simp only [polarize, hside, hother, ite_true, ite_false, hinvol]
      rcases le_total (u x) (u (reflection n t x)) with h | h
      · rw [max_eq_right h, min_eq_right h]
        exact add_comm _ _
      · rw [max_eq_left h, min_eq_left h]
    · have hother : reflection n t x ∈ side n t := hflip.mpr hside
      simp only [polarize, hside, hother, ite_true, ite_false, hinvol]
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

def quartet (kSame kCross a b c d : ℝ) : ℝ :=
  kSame * (a * c + b * d) + kCross * (a * d + b * c)

def sortedQuartet (kSame kCross a b c d : ℝ) : ℝ :=
  quartet kSame kCross (max a b) (min a b) (max c d) (min c d)

theorem sortedQuartet_gain (kSame kCross a b c d : ℝ) :
    sortedQuartet kSame kCross a b c d - quartet kSame kCross a b c d =
      ((kSame - kCross) / 2) *
        (|a - b| * |c - d| - (a - b) * (c - d)) := by
  unfold sortedQuartet quartet
  rcases le_total a b with hab | hba
  · rcases le_total c d with hcd | hdc
    · rw [max_eq_right hab, min_eq_left hab, max_eq_right hcd, min_eq_left hcd,
        abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hcd)]
      ring
    · rw [max_eq_right hab, min_eq_left hab, max_eq_left hdc, min_eq_right hdc,
        abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hdc)]
      ring
  · rcases le_total c d with hcd | hdc
    · rw [max_eq_left hba, min_eq_right hba, max_eq_right hcd, min_eq_left hcd,
        abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonpos (sub_nonpos.mpr hcd)]
      ring
    · rw [max_eq_left hba, min_eq_right hba, max_eq_left hdc, min_eq_right hdc,
        abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hdc)]
      ring

theorem sortedQuartet_ge {kSame kCross a b c d : ℝ} (hk : kCross ≤ kSame) :
    quartet kSame kCross a b c d ≤ sortedQuartet kSame kCross a b c d := by
  apply sub_nonneg.mp
  rw [sortedQuartet_gain]
  have hab : (a - b) * (c - d) ≤ |a - b| * |c - d| := by
    rw [← abs_mul]
    exact le_abs_self _
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hk) (by norm_num))
    (sub_nonneg.mpr hab)

theorem polarize_of_height_ge {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) (rho : Profile N) :
    polarize n t rho x = max (rho x) (rho (reflection n t x)) := by
  by_cases heq : ⟪n, x⟫_ℝ = t
  · have hfix := reflection_eq_self_of_height hn heq
    simp [polarize, hfix]
  · have hside : x ∈ side n t := lt_of_le_of_ne hx (fun h => heq h.symm)
    simp [polarize, hside]

theorem polarize_reflection_of_height_ge {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) (rho : Profile N) :
    polarize n t rho (reflection n t x) = min (rho x) (rho (reflection n t x)) := by
  have hnot : reflection n t x ∉ side n t := by
    change ¬ t < ⟪n, reflection n t x⟫_ℝ
    rw [reflection_height hn]
    linarith
  simp [polarize, hnot, reflection_involutive n t x, min_comm]

theorem sortedQuartet_same_pair (kSame kCross a b : ℝ) :
    sortedQuartet kSame kCross a b a b = quartet kSame kCross a b a b := by
  unfold sortedQuartet quartet
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    ring
  · rw [max_eq_left h, min_eq_right h]

theorem closed_same_side_distance_le {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x y : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) (hy : t ≤ ⟪n, y⟫_ℝ) :
    ‖x - y‖ ≤ ‖x - reflection n t y‖ := by
  have hprod : 0 ≤ 4 * (⟪n, x⟫_ℝ - t) * (⟪n, y⟫_ℝ - t) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hy)
  have hgap := cross_distance_sq_gap hn t x y
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  linarith

end TF082.Polar
end


open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
noncomputable section
namespace TF082.Polar
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)

def orbit (n : X) (t : ℝ) (Q : X × X → ℝ) (z : X × X) : ℝ :=
  Q z + Q (reflection n t z.1,z.2) + Q (z.1,reflection n t z.2)
    + Q (reflection n t z.1,reflection n t z.2)

theorem orbit_left (n : X) (t : ℝ) (Q : X × X → ℝ) (x y : X) :
    orbit n t Q (reflection n t x,y) = orbit n t Q (x,y) := by
  simp only [orbit,reflection_involutive n t x]
  ring

theorem orbit_right (n : X) (t : ℝ) (Q : X × X → ℝ) (x y : X) :
    orbit n t Q (x,reflection n t y) = orbit n t Q (x,y) := by
  simp only [orbit,reflection_involutive n t y]
  ring

/-- Adapted from Goldbach c16c29f Tf000/PolarizationOrbit.lean:
    the integral identity is valid for any integrable pair score. -/
theorem orbit_int (n : X) (t : ℝ) {Q : X × X → ℝ} (hQ : Integrable Q μ) :
    Integrable (orbit n t Q) μ ∧ (∫ z, orbit n t Q z ∂μ) = 4 * ∫ z, Q z ∂μ := by
  have hmp := reflection_measurePreserving n t
  have hme := reflection_measurableEmbedding n t
  have hmpl := hmp.prod (MeasurePreserving.id (lebesgue 3))
  have hmpr := (MeasurePreserving.id (lebesgue 3)).prod hmp
  have hmpb := hmp.prod hmp
  have hl := hmpl.integrable_comp_of_integrable hQ
  have hr := hmpr.integrable_comp_of_integrable hQ
  have hb := hmpb.integrable_comp_of_integrable hQ
  refine ⟨((hQ.add hl).add hr).add hb,?_⟩
  change (∫ z, (((Q + Q ∘ Prod.map (reflection n t) id) +
      Q ∘ Prod.map id (reflection n t)) + Q ∘ Prod.map (reflection n t) (reflection n t)) z
      ∂((lebesgue 3).prod (lebesgue 3))) = _
  rw [integral_add' ((hQ.add hl).add hr) hb, integral_add' (hQ.add hl) hr, integral_add' hQ hl]
  simp only [Function.comp_def]
  rw [hmpl.integral_comp (hme.prodMap MeasurableEmbedding.id),
    hmpr.integral_comp (MeasurableEmbedding.id.prodMap hme),
    hmpb.integral_comp (hme.prodMap hme)]
  change ((∫ z, Q z ∂μ) + (∫ z, Q z ∂μ) + (∫ z, Q z ∂μ) + (∫ z, Q z ∂μ)) = _
  ring

def score (k w : ℝ → ℝ) (f : X → ℝ) (z : X × X) : ℝ :=
  k ‖z.1-z.2‖ * (f z.1 * f z.2) - w ‖z.1-z.2‖ * ((f z.1)^2 + (f z.2)^2)

theorem orbit_score (n : X) (t : ℝ) (k w : ℝ → ℝ) (f : X → ℝ) (x y : X) :
    orbit n t (score k w f) (x,y) =
      quartet (k ‖x-y‖) (k ‖x-reflection n t y‖)
        (f x) (f (reflection n t x)) (f y) (f (reflection n t y)) -
      (w ‖x-y‖ + w ‖x-reflection n t y‖) *
        ((f x^2 + f (reflection n t x)^2) + (f y^2 + f (reflection n t y)^2)) := by
  have h := reflection_sub_norm n t x (reflection n t y)
  rw [reflection_involutive n t y] at h
  simp only [orbit,score,reflection_sub_norm,h,quartet]
  ring

theorem orbit_score_closed {n : X} (hn : ‖n‖ = 1) {t : ℝ} {k : ℝ → ℝ}
    (hk : AntitoneOn k (Ioi 0)) (w : ℝ → ℝ) (f : X → ℝ) {x y : X}
    (hx : t ≤ ⟪n,x⟫_ℝ) (hy : t ≤ ⟪n,y⟫_ℝ) :
    orbit n t (score k w f) (x,y) ≤ orbit n t (score k w (polarize n t f)) (x,y) := by
  rw [orbit_score,orbit_score,polarize_pair_sum hn t f (fun a => a^2) x,
    polarize_pair_sum hn t f (fun a => a^2) y]
  apply sub_le_sub _ le_rfl
  rw [polarize_of_height_ge hn hx,polarize_of_height_ge hn hy,
    polarize_reflection_of_height_ge hn hx,polarize_reflection_of_height_ge hn hy]
  by_cases he : x = y
  · subst y
    exact (sortedQuartet_same_pair _ _ _ _).ge
  have hdist := closed_same_side_distance_le hn hx hy
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  exact sortedQuartet_ge (hk hpos (hpos.trans_le hdist) hdist)

/-- Common reflection comparison. The k term is monotone off the diagonal.
    No monotonicity or integrability is required of w separately. -/
theorem orbit_score_mono {n : X} (hn : ‖n‖ = 1) (t : ℝ) {k : ℝ → ℝ}
    (hk : AntitoneOn k (Ioi 0)) (w : ℝ → ℝ) (f : X → ℝ) (z : X × X) :
    orbit n t (score k w f) z ≤ orbit n t (score k w (polarize n t f)) z := by
  obtain ⟨x,y⟩ := z
  by_cases hx : t ≤ ⟪n,x⟫_ℝ
  · by_cases hy : t ≤ ⟪n,y⟫_ℝ
    · exact orbit_score_closed hn hk w f hx hy
    · have hyr : t ≤ ⟪n,reflection n t y⟫_ℝ := by rw [reflection_height hn]; linarith
      simpa only [orbit_right] using orbit_score_closed hn hk w f hx hyr
  · have hxr : t ≤ ⟪n,reflection n t x⟫_ℝ := by rw [reflection_height hn]; linarith
    by_cases hy : t ≤ ⟪n,y⟫_ℝ
    · simpa only [orbit_left] using orbit_score_closed hn hk w f hxr hy
    · have hyr : t ≤ ⟪n,reflection n t y⟫_ℝ := by rw [reflection_height hn]; linarith
      simpa only [orbit_left,orbit_right] using orbit_score_closed hn hk w f hxr hyr

end TF082.Polar
end


open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
noncomputable section
namespace TF082.Polar
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)


def kAll (r : ℝ) := (r^3)⁻¹
def kSmall (r : ℝ) := if r < 1 then kAll r else 0
def wSmall (r : ℝ) := kSmall r / 2

theorem kAll_mono : AntitoneOn kAll (Ioi 0) := by
  intro r hr s hs h
  exact inv_anti₀ (pow_pos hr 3) (pow_le_pow_left₀ (le_of_lt hr) h _)

theorem kSmall_mono : AntitoneOn kSmall (Ioi 0) := by
  intro r hr s hs h
  by_cases he : s < 1
  · rw [kSmall,kSmall,ite_eq_left he,ite_eq_left (h.trans_lt he)]
    exact kAll_mono hr hs h
  · rw [kSmall,kSmall,ite_eq_right he]
    have h' : 0 < r := hr
    unfold kAll
    split <;> positivity

theorem score_near (f : X → ℝ) (z : X × X) :
    score kSmall wSmall f z = -(near f f z)/2 := by
  by_cases h : ‖z.1-z.2‖ < 1 <;> simp only [score,kSmall,kAll,wSmall,near,h,ite_true,ite_false] <;> ring

theorem score_full (f : X → ℝ) (z : X × X) :
    score kAll wSmall f z = far f f z - near f f z / 2 := by
  by_cases h : ‖z.1-z.2‖ < 1
  · simp only [score,kSmall,kAll,wSmall,near,far,h,h.not_ge,ite_true,ite_false]; ring
  · simp only [score,kSmall,kAll,wSmall,near,far,h,not_lt.mp h,ite_true,ite_false]; ring

theorem orbit_near {n : X} (hn : ‖n‖ = 1) (t : ℝ) (f : X → ℝ) (z : X × X) :
    orbit n t (near (polarize n t f) (polarize n t f)) z ≤ orbit n t (near f f) z := by
  have h := orbit_score_mono hn t kSmall_mono wSmall f z
  simp only [orbit,score_near] at h
  unfold orbit
  linarith only [h]

theorem near_polar_int {n : X} (hn : ‖n‖ = 1) (t : ℝ) {f : X → ℝ} (hf : Espace f) :
    Integrable (near (polarize n t f) (polarize n t f)) μ := by
  let g := polarize n t f
  have hm : AEStronglyMeasurable g volume :=
    polarize_aestronglyMeasurable n t hf.1.aestronglyMeasurable
  apply (orbit_int n t hf.2.1).1.mono' (near_meas hm hm)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (near_nn g z)]
  apply le_trans _ (orbit_near hn t f z)
  unfold orbit
  exact le_trans (le_trans (le_add_of_nonneg_right (near_nn g _))
    (le_add_of_nonneg_right (near_nn g _))) (le_add_of_nonneg_right (near_nn g _))

theorem W_reflect (n : X) (t : ℝ) (x : X) :
    W x ≤ W (reflection n t x) + Real.log (2 + ‖reflection n t 0‖) := by
  have h := norm_sub_le (reflection n t x) (reflection n t 0)
  rw [reflection_sub_norm,sub_zero] at h
  have he : 2 + ‖x‖ ≤ (2 + ‖reflection n t x‖)*(2 + ‖reflection n t 0‖) := by
    nlinarith [norm_nonneg (reflection n t x),norm_nonneg (reflection n t 0)]
  have hd := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity)] at hd
  unfold W
  linarith only [hd]

theorem weighted_polar (n : X) (t : ℝ) {f : X → ℝ} (hf : valid f) :
    Integrable (fun x => W x * polarize n t f x ^ 2) volume := by
  have he := reflection_measurePreserving n t
  let c := Real.log (2 + ‖reflection n t 0‖)
  have hc : 0 ≤ c := Real.log_nonneg (by linarith [norm_nonneg (reflection n t 0)])
  have hi := he.integrable_comp_of_integrable (hf.2.2.2.1.add (hf.mem.integrable_sq.const_mul c))
  have hm := polarize_aestronglyMeasurable n t hf.mem.aestronglyMeasurable
  have hw : Measurable W := by unfold W; fun_prop
  apply (hf.2.2.2.1.add hi).mono' (hw.aestronglyMeasurable.mul (hm.pow 2))
  filter_upwards with x
  change ‖W x * polarize n t f x ^ 2‖ ≤ W x * f x ^ 2 +
    (W (reflection n t x) * f (reflection n t x)^2 + c * f (reflection n t x)^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (W_nonneg x) (sq_nonneg _)),← add_mul]
  rcases polarize_eq_one_of_pair n t f x with h|h
  · rw [h]
    exact le_add_of_nonneg_right (mul_nonneg (add_nonneg (W_nonneg _) hc) (sq_nonneg _))
  · rw [h]
    exact le_add_of_nonneg_of_le (mul_nonneg (W_nonneg _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (W_reflect n t x) (sq_nonneg _))

theorem integrable_polar (n : X) (t : ℝ) {f : X → ℝ} (hf : MemLp f 2 volume)
    {Q : ℝ → ℝ} (hc : Continuous Q) (hi : Integrable (fun x => Q (f x)) volume) :
    Integrable (fun x => Q (polarize n t f x)) volume := by
  have hm := polarize_aestronglyMeasurable n t hf.aestronglyMeasurable
  have hr := (reflection_measurePreserving n t).integrable_comp_of_integrable hi
  apply (hi.norm.add hr.norm).mono' (hc.measurable.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
  filter_upwards with x
  change ‖Q (polarize n t f x)‖ ≤ ‖Q (f x)‖ + ‖Q (f (reflection n t x))‖
  rcases polarize_eq_one_of_pair n t f x with h|h
  · rw [h]; exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [h]; exact le_add_of_nonneg_left (norm_nonneg _)

theorem polar_valid {n : X} (hn : ‖n‖ = 1) (t : ℝ) {f : X → ℝ} (hf : valid f) :
    valid (polarize n t f) ∧ M (polarize n t f) = M f := by
  have hp := polarize_memLp n t hf.mem
  have hi := integrable_polar n t hf.mem ent_cont (ent_int hf)
  have hM := integrable_polar n t hf.mem (Q := mom)
    (Real.continuous_mul_log.pow 2) hf.2.2.2.2.2.2
  refine ⟨⟨hp.aemeasurable,polarize_nonnegative hf.2.1 n t,
    (H_iff hp).mp (near_polar_int hn t ((adm_iff _).mpr hf).1),
    weighted_polar n t hf,?_,?_,hM⟩,?_⟩
  · exact (integral_polarize_eq hn t f (fun a => a^2) hf.mem.integrable_sq
      hp.integrable_sq).trans hf.2.2.2.2.1
  · exact (integral_polarize_eq hn t f ent (ent_int hf) hi).trans hf.2.2.2.2.2.1
  · exact integral_polarize_eq hn t f mom hf.2.2.2.2.2.2 hM

end TF082.Polar
end

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
noncomputable section
namespace TF082.Polar
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)

theorem full_eq {f : X → ℝ} (hf : Espace f) :
    Integrable (score kAll wSmall f) μ ∧
    (∫ z, score kAll wSmall f z ∂μ) = (∫ z, fr 1 f z) - (H f).toReal / 2 := by
  have hi := far_int hf hf
  have hj := hf.2.1.div_const (2:ℝ)
  have he : score kAll wSmall f = fun z => far f f z - near f f z / 2 :=
    funext (score_full f)
  rw [he]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,integral_div,far_eq hf,TF086transfer.H_eq hf]

theorem polar_H {n : X} (hn : ‖n‖ = 1) (t : ℝ) {f : X → ℝ} (hf : valid f) :
    (H (polarize n t f)).toReal ≤ (H f).toReal := by
  have he := ((adm_iff _).mpr hf).1
  have hg := ((adm_iff _).mpr (polar_valid hn t hf).1).1
  obtain ⟨hi,heq⟩ := orbit_int n t he.2.1
  obtain ⟨hj,heq'⟩ := orbit_int n t hg.2.1
  have h := integral_mono hj hi (orbit_near hn t f)
  rw [heq,heq',TF086transfer.H_eq he,TF086transfer.H_eq hg] at h
  linarith only [h]

theorem polar_J {n : X} (hn : ‖n‖ = 1) (t : ℝ) {f : X → ℝ} (hf : valid f) (κ : ℝ) :
    J κ f ≤ J κ (polarize n t f) := by
  have hp := (polar_valid hn t hf).1
  obtain ⟨hi,he⟩ := full_eq ((adm_iff _).mpr hf).1
  obtain ⟨hj,hg⟩ := full_eq ((adm_iff _).mpr hp).1
  obtain ⟨hi',he'⟩ := orbit_int n t hi
  obtain ⟨hj',hg'⟩ := orbit_int n t hj
  have hd := integral_mono hi' hj' (orbit_score_mono hn t kAll_mono wSmall f)
  rw [he',hg',he,hg] at hd
  have hs : 0 < σ := by unfold σ; positivity
  have diff := div_le_div_of_nonneg_right hd hs.le
  rw [J,J,hf.2.2.2.2.1,hp.2.2.2.2.1]
  ring_nf at diff ⊢
  linarith only [diff]

theorem polar_improves {n : X} (hn : ‖n‖ = 1) (t : ℝ) {f : X → ℝ} (hf : valid f)
    (κ s : ℝ) :
    valid (polarize n t f) ∧ M (polarize n t f) = M f ∧
    (H (polarize n t f)).toReal ≤ (H f).toReal ∧
    J κ f - s*M f/2 ≤ J κ (polarize n t f) - s*M (polarize n t f)/2 := by
  obtain ⟨hp,he⟩ := polar_valid hn t hf
  refine ⟨hp,he,polar_H hn t hf,?_⟩
  rw [he]
  exact sub_le_sub (polar_J hn t hf κ) le_rfl

end TF082.Polar
end

-- Geometry reused from public Goldbach db827fb355bf5bb409329e87e8088d090fa1e87c,
-- lean/Conjectures/Tfc/Tf000/{ReflectionCenter,BallRadial}.lean.
-- The original modules adapt the TFC 4.32.1 reference source published by Goldbach Proofs.
-- See the Goldbach repository license and commit attribution.
noncomputable section
open scoped InnerProductSpace
namespace TF082.Polar
namespace ReflectionCenter
def axis {N : ℕ} (i : Fin N) : Space N := PiLp.single 2 i 1

theorem axis_norm {N : ℕ} (i : Fin N) : ‖axis i‖ = 1 := by
  simp [axis]

end ReflectionCenter

namespace BallRadial
theorem exists_reflection_of_same_center_norm {N : ℕ} {a x y : Space N}
    (hxy : x ≠ y) (hr : ‖x - a‖ = ‖y - a‖) :
    ∃ n : Space N, ‖n‖ = 1 ∧ reflection n ⟪n, a⟫_ℝ x = y := by
  let d : Space N := x - y
  let c : ℝ := ‖d‖
  have hc : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let n : Space N := c⁻¹ • d
  have hn : ‖n‖ = 1 := by
    simp only [n, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc.ne'
  have hinner : 2 * ⟪d, x - a⟫_ℝ = c ^ 2 := by
    have heq : ‖x - a‖ ^ 2 = ‖y - a‖ ^ 2 := congrArg (fun r : ℝ => r ^ 2) hr
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at heq
    change 2 * ⟪x - y, x - a⟫_ℝ = ‖x - y‖ ^ 2
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right] at heq ⊢
    simp only [real_inner_comm y x, real_inner_comm a x, real_inner_comm a y] at heq ⊢
    linarith
  have hcoeff : 2 * (⟪n, x⟫_ℝ - ⟪n, a⟫_ℝ) = c := by
    have hinner' : 2 * (⟪d, x⟫_ℝ - ⟪d, a⟫_ℝ) = c ^ 2 := by
      simpa only [inner_sub_right] using hinner
    simp only [n, real_inner_smul_left]
    field_simp [hc.ne']
    nlinarith [hinner']
  refine ⟨n, hn, ?_⟩
  rw [reflection_apply hn, hcoeff]
  change x - c • (c⁻¹ • d) = y
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  dsimp [d]
  abel

end BallRadial
end TF082.Polar
end

-- Reuse of Goldbach Tf039 CriticalProfilePolarizationScore + CriticalProfilePolarizationRadial, renamed namespace and current lemma names.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual compactness of the finite inward-polarization test orbit

F042 / TF029's classical non-strict rearrangement dependency. Burchard's
bound source Lemma 2.5 and Proposition 2.13 first use continuous compact
test functions. Here their dense Lipschitz subclass has the SAME constant,
finite support ball and value bound after EVERY finite inward polarization.
Actual Arzela-Ascoli on the genuine closed ball gives a uniform subsequence
on the WHOLE original Euclidean space. No assumed orbit compactness,
rearrangement convergence, original ground or optimizer is a premise.
The general finite-power approximation and Riesz comparison remain separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TF082.Polar


/-- The frozen actual affine reflection is a Euclidean isometry. -/
theorem reflection_isometry {N : ℕ} (n : Space N) (t : ℝ) :
    Isometry (reflection n t) :=
  Isometry.of_dist_eq fun x y => by
    simp only [dist_eq_norm, reflection_sub_norm]

/-- The same actual reflection gives the origin-side norm comparison. -/
theorem inward_reflection_norm_le {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} (ht : t ≤ 0) {x : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) :
    ‖x‖ ≤ ‖reflection n t x‖ := by
  have hg := cross_distance_sq_gap hn t x (0 : Space N)
  have heq : ‖x - reflection n t (0 : Space N)‖ = ‖reflection n t x‖ := by
    have h := reflection_sub_norm n t x (reflection n t (0 : Space N))
    simpa only [reflection_involutive n t (0 : Space N), sub_zero] using h.symm
  simp only [sub_zero, inner_zero_right] at hg
  rw [heq] at hg
  have hprod : 0 ≤ 4 * (⟪n, x⟫_ℝ - t) * (0 - t) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (sub_nonneg.mpr ht)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith

/-- Cross-plane reflected distances are no larger than the original
distance. This pays the mixed-side part of the continuity-modulus proof. -/
theorem cross_plane_reflection_dist_le {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x y : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) (hy : ⟪n, y⟫_ℝ ≤ t) :
    dist x (reflection n t y) ≤ dist x y := by
  have hyr : t ≤ ⟪n, reflection n t y⟫_ℝ := by
    rw [reflection_height hn]
    linarith
  have h := closed_same_side_distance_le hn hx hyr
  simpa only [reflection_involutive n t y, dist_eq_norm] using h

/-- Actual polarization preserves the SAME Lipschitz constant, with
mixed-side points paid by the genuine Euclidean reflected distances. -/
theorem polarize_lipschitz {N : ℕ} {K : NNReal} {f : Profile N}
    (hf : LipschitzWith K f) {n : Space N} (hn : ‖n‖ = 1) (t : ℝ) :
    LipschitzWith K (polarize n t f) := by
  have hreflection := reflection_isometry n t
  have hfr : LipschitzWith K (fun x => f (reflection n t x)) := by
    simpa only [Function.comp_def, mul_one] using hf.comp hreflection.lipschitzWith
  have hmax : LipschitzWith K (fun x => max (f x) (f (reflection n t x))) := by
    simpa only [max_self] using hf.max hfr
  have hmin : LipschitzWith K (fun x => min (f x) (f (reflection n t x))) := by
    simpa only [max_self] using hf.min hfr
  have hcross (x y : Space N) (hx : t ≤ ⟪n, x⟫_ℝ) (hy : ⟪n, y⟫_ℝ ≤ t) :
      dist (polarize n t f x) (polarize n t f y) ≤ (K : ℝ) * dist x y := by
    have hxy := cross_plane_reflection_dist_le hn hx hy
    have hxy' : dist (reflection n t x) y ≤ dist x y := by
      have heq := hreflection.dist_eq x (reflection n t y)
      rw [reflection_involutive n t y] at heq
      rw [heq]
      exact hxy
    rcases polarize_eq_one_of_pair n t f x with hpx | hpx <;>
      rcases polarize_eq_one_of_pair n t f y with hpy | hpy
    · rw [hpx, hpy]
      exact hf.dist_le_mul x y
    · rw [hpx, hpy]
      exact (hf.dist_le_mul x (reflection n t y)).trans
        (mul_le_mul_of_nonneg_left hxy K.coe_nonneg)
    · rw [hpx, hpy]
      exact (hf.dist_le_mul (reflection n t x) y).trans
        (mul_le_mul_of_nonneg_left hxy' K.coe_nonneg)
    · rw [hpx, hpy]
      simpa only [hreflection.dist_eq] using hf.dist_le_mul (reflection n t x) (reflection n t y)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x ∈ side n t
  · by_cases hy : y ∈ side n t
    · simpa only [polarize, ite_eq_left hx, ite_eq_left hy] using hmax.dist_le_mul x y
    · have hxt : t ≤ ⟪n, x⟫_ℝ := le_of_lt hx
      have hyt : ⟪n, y⟫_ℝ ≤ t := le_of_not_gt hy
      exact hcross x y hxt hyt
  · by_cases hy : y ∈ side n t
    · have hyt : t ≤ ⟪n, y⟫_ℝ := le_of_lt hy
      have hxt : ⟪n, x⟫_ℝ ≤ t := le_of_not_gt hx
      simpa only [dist_comm] using hcross y x hyt hxt
    · simpa only [polarize, ite_eq_right hx, ite_eq_right hy] using hmin.dist_le_mul x y

/-- The source's origin-preferred polarization preserves the SAME actual
support ball; no larger support bound is silently substituted. -/
theorem polarize_zero_exterior {N : ℕ} {f : Profile N} {R : ℝ}
    (hnn : ∀ x, 0 ≤ f x) (hsupport : ∀ x, R < ‖x‖ → f x = 0)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ≤ 0) :
    ∀ x, R < ‖x‖ → polarize n t f x = 0 := by
  intro x hx
  have hfx := hsupport x hx
  by_cases hside : x ∈ side n t
  · have hnorm := inward_reflection_norm_le hn ht (le_of_lt hside)
    have hfr := hsupport (reflection n t x) (hx.trans_le hnorm)
    simp only [polarize, ite_eq_left hside, hfx, hfr, max_self]
  · simp only [polarize, ite_eq_right hside, hfx, min_eq_left (hnn (reflection n t x))]

/-- Both pointwise nonnegative value bounds are ACTUALLY preserved. -/
theorem polarize_value_bounds {N : ℕ} {f : Profile N} {B : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) (n : Space N) (t : ℝ) :
    ∀ x, 0 ≤ polarize n t f x ∧ polarize n t f x ≤ B := by
  intro x
  rcases polarize_eq_one_of_pair n t f x with h | h
  · rw [h]
    exact hf x
  · rw [h]
    exact hf (reflection n t x)

/-- Literal finite inward iterates of the frozen max/min operator. The
empty word is included and each step pays its actual unit normal. -/
inductive FiniteInwardPolarization {N : ℕ} (f : Profile N) : Profile N → Prop
  | refl : FiniteInwardPolarization f f
  | step {g : Profile N} (hg : FiniteInwardPolarization f g)
      (n : Space N) (t : ℝ) (hn : ‖n‖ = 1) (ht : t ≤ 0) :
      FiniteInwardPolarization f (polarize n t g)

/-- Every finite word preserves the same source test-class constants. -/
theorem FiniteInwardPolarization.test_class {N : ℕ} {f g : Profile N}
    (h : FiniteInwardPolarization f g) {K : NNReal} {B R : ℝ}
    (hf : LipschitzWith K f) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hR : ∀ x, R < ‖x‖ → f x = 0) :
    LipschitzWith K g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ B) ∧
      (∀ x, R < ‖x‖ → g x = 0) := by
  induction h with
  | refl => exact ⟨hf, hB, hR⟩
  | @step g hg n t hn ht ih =>
    exact ⟨polarize_lipschitz ih.1 hn t, polarize_value_bounds ih.2.1 n t,
      polarize_zero_exterior (fun x => (ih.2.1 x).1) ih.2.2 hn ht⟩

/-- Actual Arzela-Ascoli, on the literal compact closed support ball,
produces a whole-space uniform subsequence for ANY finite inward orbit
sequence. Continuity, nonnegative bounds and the zero exterior of the
limit are derived. No rearrangement or Riesz-limit oracle is supplied. -/
theorem finite_inward_orbit_uniform_subsequence {N : ℕ} {f : Profile N}
    {K : NNReal} {B R : ℝ} (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hR : ∀ x, R < ‖x‖ → f x = 0)
    {g : ℕ → Profile N} (hg : ∀ n, FiniteInwardPolarization f (g n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      LipschitzWith K v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧
      (∀ x, R < ‖x‖ → v x = 0) ∧
      TendstoUniformly (fun n => g (sigma n)) v atTop := by
  classical
  let S : Set (Space N) := Metric.closedBall (0 : Space N) R
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Space N) R)
  have hdata (n : ℕ) := (hg n).test_class hf hB hR
  let u : ℕ → BoundedContinuousFunction S ℝ := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨fun x => g n x, (hdata n).1.continuous.comp continuous_subtype_val⟩
  let A : Set (BoundedContinuousFunction S ℝ) := {w | LipschitzWith K (w : S → ℝ) ∧ ∀ x, w x ∈ Icc (0 : ℝ) B}
  have hmod : Tendsto (fun r : ℝ => (K : ℝ) * r) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using ((tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).const_mul (K : ℝ))
  have hequi : Equicontinuous ((↑) : A → S → ℝ) :=
    Metric.equicontinuous_of_continuity_modulus (fun r => (K : ℝ) * r) hmod
      ((↑) : A → S → ℝ) (fun x y w => w.2.1.dist_le_mul x y)
  have hcompact : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli
    (Icc (0 : ℝ) B) isCompact_Icc A (fun w x hw => hw.2 x) hequi
  have hu (n : ℕ) : u n ∈ closure A := by
    apply subset_closure
    constructor
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      exact (hdata n).1.dist_le_mul x y
    · intro x
      exact (hdata n).2.1 x
  obtain ⟨w, hw, sigma, hsigma, hlim⟩ := hcompact.tendsto_subseq hu
  have hballUniform : TendstoUniformly (fun n => u (sigma n)) w atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  let v : Profile N := fun x => if hx : x ∈ S then w ⟨x, hx⟩ else 0
  have hwhole : TendstoUniformly (fun n => g (sigma n)) v atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro epsilon hepsilon
    filter_upwards [Metric.tendstoUniformly_iff.mp hballUniform epsilon hepsilon] with n hn
    intro x
    by_cases hx : x ∈ S
    · simpa only [v, dite_eq_left hx, u, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using hn ⟨x, hx⟩
    · have hxnorm : R < ‖x‖ := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [v, dite_eq_right hx, (hdata (sigma n)).2.2 x hxnorm, dist_self]
      exact hepsilon
  have hvLip : LipschitzWith K v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((hwhole.tendsto_at x).dist (hwhole.tendsto_at y))
      (Eventually.of_forall fun n => (hdata (sigma n)).1.dist_le_mul x y)
  have hvB (x : Space N) : 0 ≤ v x ∧ v x ≤ B := by
    constructor
    · exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hwhole.tendsto_at x)
        (fun n => ((hdata (sigma n)).2.1 x).1)
    · exact le_of_tendsto (hwhole.tendsto_at x)
        (Eventually.of_forall fun n => ((hdata (sigma n)).2.1 x).2)
  have hvR (x : Space N) (hx : R < ‖x‖) : v x = 0 := by
    have hnot : x ∉ S := by
      simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
    simp only [v, dite_eq_right hnot]
  exact ⟨sigma, hsigma, v, hvLip, hvB, hvR, hwhole⟩

end TF082.Polar
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual weighted score for the classical inward-polarization construction

TF029 Section 1's classical rearrangement dependency, Burchard Proposition
2.13. On the SAME compact support ball, -norm(x)^2 is a genuine strictly
radially decreasing weight. Its actual integrability, quadratic orbit gain,
strict equality consumer and uniform-limit continuity are proved. This is
the temporary continuous compact test stage, not an extra hypothesis on the
original finite-power density class. No maximizing or rearrangement oracle.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TF082.Polar

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsOpenPosMeasure := by
  unfold lebesgue
  infer_instance

def radialScoreIntegrand {N : ℕ} (f : Profile N) (x : Space N) : ℝ :=
  -(‖x‖ ^ 2) * f x

def radialScore {N : ℕ} (f : Profile N) : ℝ :=
  ∫ x, radialScoreIntegrand f x ∂lebesgue N

def radialScoreOrbit {N : ℕ} (f : Profile N) (n : Space N) (t : ℝ)
    (x : Space N) : ℝ :=
  radialScoreIntegrand f x + radialScoreIntegrand f (reflection n t x)

def radialScoreGain {N : ℕ} (f : Profile N) (n : Space N) (t : ℝ)
    (x : Space N) : ℝ :=
  radialScoreOrbit (polarize n t f) n t x - radialScoreOrbit f n t x

theorem continuous_radialScoreIntegrand {N : ℕ} {f : Profile N} (hf : Continuous f) :
    Continuous (radialScoreIntegrand f) :=
  ((continuous_norm.pow 2).neg).mul hf

/-- The actual common support ball pays score integrability. -/
theorem radialScoreIntegrand_integrable {N : ℕ} {f : Profile N} {R : ℝ}
    (hf : Continuous f) (hR : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable (radialScoreIntegrand f) (lebesgue N) := by
  apply (continuous_radialScoreIntegrand hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space N) R)
  intro x hx
  have hxr : R < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  simp only [radialScoreIntegrand, hR x hxr, mul_zero]

theorem radialScore_nonpos {N : ℕ} {f : Profile N} (hf : ∀ x, 0 ≤ f x) :
    radialScore f ≤ 0 :=
  integral_nonpos fun x =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x‖)) (hf x)

theorem reflection_norm_sq_gap {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x : Space N) :
    ‖reflection n t x‖ ^ 2 - ‖x‖ ^ 2 = 4 * (⟪n, x⟫_ℝ - t) * (-t) := by
  have hg := cross_distance_sq_gap hn t x (0 : Space N)
  have heq : ‖x - reflection n t (0 : Space N)‖ = ‖reflection n t x‖ := by
    have h := reflection_sub_norm n t x (reflection n t (0 : Space N))
    simpa only [reflection_involutive n t (0 : Space N), sub_zero] using h.symm
  simpa only [sub_zero, inner_zero_right, zero_sub, heq] using hg

theorem radialScoreGain_reflection {N : ℕ} (f : Profile N) (n : Space N)
    (t : ℝ) (x : Space N) :
    radialScoreGain f n t (reflection n t x) = radialScoreGain f n t x := by
  simp only [radialScoreGain, radialScoreOrbit, reflection_involutive n t x]
  ring

/-- This is the genuine weighted pair gain, not an auxiliary expression
silently substituted for the actual integral. -/
theorem radialScoreGain_of_height_ge {N : ℕ} (f : Profile N)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} {x : Space N}
    (hx : t ≤ ⟪n, x⟫_ℝ) :
    radialScoreGain f n t x =
      (‖reflection n t x‖ ^ 2 - ‖x‖ ^ 2) *
        (max (f x) (f (reflection n t x)) - f x) := by
  have hmin : min (f x) (f (reflection n t x)) =
      f x + f (reflection n t x) - max (f x) (f (reflection n t x)) := by
    linarith [min_add_max (f x) (f (reflection n t x))]
  unfold radialScoreGain radialScoreOrbit radialScoreIntegrand
  rw [polarize_of_height_ge hn hx, polarize_reflection_of_height_ge hn hx, hmin]
  ring

theorem radialScoreGain_nonnegative {N : ℕ} (f : Profile N)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ≤ 0) :
    ∀ x, 0 ≤ radialScoreGain f n t x := by
  have hp (x : Space N) (hx : t ≤ ⟪n, x⟫_ℝ) :
      0 ≤ radialScoreGain f n t x := by
    rw [radialScoreGain_of_height_ge f hn hx, reflection_norm_sq_gap hn]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (neg_nonneg.mpr ht))
      (sub_nonneg.mpr (le_max_left _ _))
  intro x
  by_cases hx : t ≤ ⟪n, x⟫_ℝ
  · exact hp x hx
  · have hrx : t ≤ ⟪n, reflection n t x⟫_ℝ := by
      rw [reflection_height hn]
      linarith
    simpa only [radialScoreGain_reflection] using hp (reflection n t x) hrx

private theorem integrable_orbit_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (r : X → X) (hr : MeasurePreserving r μ μ) (k : X → ℝ) (hk : Integrable k μ) :
    Integrable (fun x => k x + k (r x)) μ :=
  hk.add (hr.integrable_comp_of_integrable hk)

theorem radialScoreOrbit_integrable {N : ℕ} {f : Profile N}
    (hf : Integrable (radialScoreIntegrand f) (lebesgue N))
    (n : Space N) (t : ℝ) :
    Integrable (radialScoreOrbit f n t) (lebesgue N) :=
  integrable_orbit_sum (reflection n t) (reflection_measurePreserving n t) (radialScoreIntegrand f) hf

theorem radialScoreOrbit_integral {N : ℕ} {f : Profile N}
    (hf : Integrable (radialScoreIntegrand f) (lebesgue N))
    (n : Space N) (t : ℝ) :
    (∫ x, radialScoreOrbit f n t x ∂lebesgue N) = 2 * radialScore f := by
  have hfr : Integrable (fun x => radialScoreIntegrand f (reflection n t x)) (lebesgue N) := by
    simpa only [Function.comp_def] using
      (reflection_measurePreserving n t).integrable_comp_of_integrable hf
  change (∫ x, radialScoreIntegrand f x + radialScoreIntegrand f (reflection n t x)
    ∂lebesgue N) = _
  rw [integral_add hf hfr,
    (reflection_measurePreserving n t).integral_comp
      (reflection_measurableEmbedding n t) (radialScoreIntegrand f)]
  unfold radialScore
  ring

theorem radialScoreGain_integral {N : ℕ} {f : Profile N}
    (n : Space N) (t : ℝ)
    (hf : Integrable (radialScoreIntegrand f) (lebesgue N))
    (hp : Integrable (radialScoreIntegrand (polarize n t f)) (lebesgue N)) :
    (∫ x, radialScoreGain f n t x ∂lebesgue N) =
      2 * (radialScore (polarize n t f) - radialScore f) := by
  change (∫ x, radialScoreOrbit (polarize n t f) n t x - radialScoreOrbit f n t x
    ∂lebesgue N) = _
  rw [integral_sub (radialScoreOrbit_integrable hp n t)
    (radialScoreOrbit_integrable hf n t), radialScoreOrbit_integral hp,
    radialScoreOrbit_integral hf]
  ring

theorem radialScore_polarize_ge {N : ℕ} {f : Profile N} {K : NNReal} {R : ℝ}
    (hf : LipschitzWith K f) (hnn : ∀ x, 0 ≤ f x)
    (hR : ∀ x, R < ‖x‖ → f x = 0)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ≤ 0) :
    radialScore f ≤ radialScore (polarize n t f) := by
  have hI := radialScoreIntegrand_integrable hf.continuous hR
  have hP := radialScoreIntegrand_integrable (polarize_lipschitz hf hn t).continuous
    (polarize_zero_exterior hnn hR hn ht)
  have hpos : 0 ≤ ∫ x, radialScoreGain f n t x ∂lebesgue N :=
    MeasureTheory.integral_nonneg (radialScoreGain_nonnegative f hn ht)
  rw [radialScoreGain_integral n t hI hP] at hpos
  linarith

/-- Strict inward offset makes actual weighted equality force pointwise
fixedness. No false strictness on a plane through the origin is used. -/
theorem polarize_eq_of_radialScore_eq {N : ℕ} {f : Profile N} {K : NNReal} {R : ℝ}
    (hf : LipschitzWith K f) (hnn : ∀ x, 0 ≤ f x)
    (hR : ∀ x, R < ‖x‖ → f x = 0)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t < 0)
    (heq : radialScore (polarize n t f) = radialScore f) :
    polarize n t f = f := by
  have hI := radialScoreIntegrand_integrable hf.continuous hR
  have hP := radialScoreIntegrand_integrable (polarize_lipschitz hf hn t).continuous
    (polarize_zero_exterior hnn hR hn ht.le)
  have hG : Integrable (radialScoreGain f n t) (lebesgue N) :=
    (radialScoreOrbit_integrable hP n t).sub (radialScoreOrbit_integrable hI n t)
  have hGcont : Continuous (radialScoreGain f n t) :=
    ((continuous_radialScoreIntegrand (polarize_lipschitz hf hn t).continuous).add
      ((continuous_radialScoreIntegrand (polarize_lipschitz hf hn t).continuous).comp
        (reflection_continuous n t))).sub
      ((continuous_radialScoreIntegrand hf.continuous).add
        ((continuous_radialScoreIntegrand hf.continuous).comp (reflection_continuous n t)))
  have hGI : (∫ x, radialScoreGain f n t x ∂lebesgue N) = 0 := by
    rw [radialScoreGain_integral n t hI hP, heq, sub_self, mul_zero]
  have hGae : radialScoreGain f n t =ᵐ[lebesgue N] 0 :=
    (integral_eq_zero_iff_of_nonneg (radialScoreGain_nonnegative f hn ht.le) hG).mp hGI
  have hGzero : radialScoreGain f n t = 0 :=
    MeasureTheory.Measure.eq_of_ae_eq hGae hGcont continuous_const
  have horder (x : Space N) (hx : t < ⟪n, x⟫_ℝ) : f (reflection n t x) ≤ f x := by
    have hgap : 0 < ‖reflection n t x‖ ^ 2 - ‖x‖ ^ 2 := by
      rw [reflection_norm_sq_gap hn]
      exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx)) (neg_pos.mpr ht)
    have hz : radialScoreGain f n t x = 0 := congrFun hGzero x
    rw [radialScoreGain_of_height_ge f hn hx.le] at hz
    have hmax : max (f x) (f (reflection n t x)) = f x :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hgap.ne')
    rw [← hmax]
    exact le_max_right _ _
  funext x
  by_cases hx : x ∈ side n t
  · simp only [polarize, ite_eq_left hx, max_eq_left (horder x hx)]
  · by_cases hxe : ⟪n, x⟫_ℝ = t
    · simp only [polarize, ite_eq_right hx, reflection_eq_self_of_height hn hxe, min_self]
    · have hrx : t < ⟪n, reflection n t x⟫_ℝ := by
        rw [reflection_height hn]
        have hxlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne (le_of_not_gt hx) hxe
        linarith
      have hle := horder (reflection n t x) hrx
      rw [reflection_involutive n t x] at hle
      simp only [polarize, ite_eq_right hx, min_eq_left hle]

/-- Max/min pair estimates pay actual uniform nonexpansion of the
polarization operator. No spatial regularity of the varying sequence is
assumed in this statement. -/
theorem polarize_tendstoUniformly {N : ℕ} {f : ℕ → Profile N} {v : Profile N}
    (h : TendstoUniformly f v atTop) (n : Space N) (t : ℝ) :
    TendstoUniformly (fun j => polarize n t (f j)) (polarize n t v) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro epsilon hepsilon
  filter_upwards [Metric.tendstoUniformly_iff.mp h epsilon hepsilon] with j hj
  intro x
  have hx : |v x - f j x| < epsilon := by simpa only [Real.dist_eq] using hj x
  have hr : |v (reflection n t x) - f j (reflection n t x)| < epsilon := by
    simpa only [Real.dist_eq] using hj (reflection n t x)
  by_cases hs : x ∈ side n t
  · simp only [polarize, ite_eq_left hs, Real.dist_eq]
    exact (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt hx hr)
  · simp only [polarize, ite_eq_right hs, Real.dist_eq]
    exact (abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt hx hr)

/-- The actual score is continuous along the genuine uniformly converging
test sequence by dominated convergence on its SAME finite ball. -/
theorem radialScore_tendsto_of_uniform {N : ℕ} {f : ℕ → Profile N} {v : Profile N}
    {B R : ℝ} (hR : 0 ≤ R) (hc : ∀ j, Continuous (f j))
    (hB : ∀ j x, 0 ≤ f j x ∧ f j x ≤ B)
    (hsupport : ∀ j x, R < ‖x‖ → f j x = 0)
    (h : TendstoUniformly f v atTop) :
    Tendsto (fun j => radialScore (f j)) atTop (𝓝 (radialScore v)) := by
  classical
  let S : Set (Space N) := Metric.closedBall 0 R
  let bound : Profile N := S.indicator (fun _ => R ^ 2 * B)
  have hbI : Integrable bound (lebesgue N) :=
    (integrableOn_const (isCompact_closedBall (0 : Space N) R).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hbound (j : ℕ) : ∀ᵐ x ∂lebesgue N, ‖radialScoreIntegrand (f j) x‖ ≤ bound x := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ S
    · have hnorm : ‖x‖ ≤ R := by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx
      have hsq := (sq_le_sq₀ (norm_nonneg x) hR).mpr hnorm
      change ‖radialScoreIntegrand (f j) x‖ ≤ S.indicator (fun _ => R ^ 2 * B) x
      rw [indicator_of_mem hx]
      simp only [radialScoreIntegrand, norm_mul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (sq_nonneg ‖x‖), abs_of_nonneg (hB j x).1]
      exact mul_le_mul hsq (hB j x).2 (hB j x).1 (sq_nonneg R)
    · have hxnorm : R < ‖x‖ := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [radialScoreIntegrand, hsupport j x hxnorm, mul_zero, norm_zero,
        bound, indicator_of_notMem hx, le_refl]
  exact tendsto_integral_of_dominated_convergence bound
    (fun j => (continuous_radialScoreIntegrand (hc j)).aestronglyMeasurable)
    hbI hbound (Eventually.of_forall fun x => (h.tendsto_at x).const_mul (-(‖x‖ ^ 2)))

end TF082.Polar
end
end

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# A genuine weighted-maximizing finite-polarization sequence

The classical supporting consumer in TF029 Section 1, from Burchard
Proposition 2.13. A scalar supremum of ACTUAL finite inward words produces
an ACTUAL maximizing sequence. The proved orbit compactness and score
continuity give a uniform limit at that supremum. Appending every strict
inward polarization to the words gives the same upper bound, so actual
equality forces that limit fixed pointwise. No orbit-closure maximizer,
compactness, fixedness or rearrangement convergence is a premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TF082.Polar

/-- Actual finite words yield a uniform limit fixed by EVERY strict
origin-containing polarization. This does not yet assert equimeasurability
or Riesz comparison; those need their actual remaining consumers. -/
theorem exists_fixed_finite_inward_uniform_limit {N : ℕ} {f : Profile N}
    {K : NNReal} {B R : ℝ} (hR : 0 ≤ R) (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ v : Profile N, LipschitzWith K v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧
      (∀ x, R < ‖x‖ → v x = 0) ∧
      (∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ, t < 0 → polarize n t v = v) ∧
      ∃ g : ℕ → Profile N, (∀ j, FiniteInwardPolarization f (g j)) ∧
        TendstoUniformly g v atTop := by
  classical
  let S : Set ℝ := {a | ∃ g : Profile N, FiniteInwardPolarization f g ∧ radialScore g = a}
  have hne : S.Nonempty := ⟨radialScore f, f, FiniteInwardPolarization.refl, rfl⟩
  have hbd : BddAbove S := by
    refine ⟨0, ?_⟩
    rintro a ⟨g, hg, rfl⟩
    exact radialScore_nonpos (fun x => ((hg.test_class hf hB hsupport).2.1 x).1)
  obtain ⟨a, haMono, haLimit, haMem⟩ := exists_seq_tendsto_sSup hne hbd
  have hex (j : ℕ) : ∃ g : Profile N, FiniteInwardPolarization f g ∧ radialScore g = a j :=
    haMem j
  choose g hg hscore using hex
  obtain ⟨sigma, hsigma, v, hvLip, hvB, hvSupport, hUniform⟩ :=
    finite_inward_orbit_uniform_subsequence hf hB hsupport hg
  have hdata (j : ℕ) := (hg (sigma j)).test_class hf hB hsupport
  have hScoreV : Tendsto (fun j => radialScore (g (sigma j))) atTop (𝓝 (radialScore v)) :=
    radialScore_tendsto_of_uniform hR (fun j => (hdata j).1.continuous)
      (fun j => (hdata j).2.1) (fun j => (hdata j).2.2) hUniform
  have hScoreSup : Tendsto (fun j => radialScore (g (sigma j))) atTop (𝓝 (sSup S)) := by
    simpa only [Function.comp_def, hscore] using haLimit.comp hsigma.tendsto_atTop
  have hVSup : radialScore v = sSup S := tendsto_nhds_unique hScoreV hScoreSup
  have hfixed (n : Space N) (hn : ‖n‖ = 1) (t : ℝ) (ht : t < 0) :
      polarize n t v = v := by
    have hPolUniform : TendstoUniformly (fun j => polarize n t (g (sigma j)))
        (polarize n t v) atTop := polarize_tendstoUniformly hUniform n t
    have hPolData (j : ℕ) :=
      (FiniteInwardPolarization.step (hg (sigma j)) n t hn ht.le).test_class hf hB hsupport
    have hPolScore : Tendsto (fun j => radialScore (polarize n t (g (sigma j)))) atTop
        (𝓝 (radialScore (polarize n t v))) :=
      radialScore_tendsto_of_uniform hR (fun j => (hPolData j).1.continuous)
        (fun j => (hPolData j).2.1) (fun j => (hPolData j).2.2) hPolUniform
    have hUpper : radialScore (polarize n t v) ≤ sSup S := by
      apply le_of_tendsto hPolScore
      apply Eventually.of_forall
      intro j
      exact le_csSup hbd ⟨polarize n t (g (sigma j)),
        FiniteInwardPolarization.step (hg (sigma j)) n t hn ht.le, rfl⟩
    have hLower : radialScore v ≤ radialScore (polarize n t v) :=
      radialScore_polarize_ge hvLip (fun x => (hvB x).1) hvSupport hn ht.le
    have hEqual : radialScore (polarize n t v) = radialScore v :=
      le_antisymm (hUpper.trans_eq hVSup.symm) hLower
    exact polarize_eq_of_radialScore_eq hvLip (fun x => (hvB x).1) hvSupport hn ht hEqual
  exact ⟨v, hvLip, hvB, hvSupport, hfixed, (fun j => g (sigma j)),
    (fun j => hg (sigma j)), hUniform⟩

end TF082.Polar
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual radial geometry of the fixed inward-polarization limit

Burchard Lemma 2.11 / Proposition 2.13, the classical supporting dependency
of original TF029 Section 1. Reuse the proved actual midpoint-reflection
geometry from BallRadial. Strict unequal radii give a genuine inward plane;
continuous outward perturbations pay equal radii. No radiality, prescribed
rearrangement or origin bound is an input to the final finite-orbit consumer.
The full finite-power approximation and Riesz comparison remain separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TF082.Polar

theorem reflection_neg_normal {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x : Space N) : reflection (-n) (-t) x = reflection n t x := by
  have hn' : ‖-n‖ = 1 := by simpa only [norm_neg] using hn
  rw [reflection_apply hn', reflection_apply hn]
  have hc : 2 * (⟪-n, x⟫_ℝ - (-t)) = -(2 * (⟪n, x⟫_ℝ - t)) := by
    simp only [inner_neg_left]
    ring
  rw [hc, neg_smul, smul_neg, neg_neg]

/-- Reuse the actual midpoint reflection, then choose its orientation
from the genuine strict norm gap. The plane strictly contains the origin
on the preferred side, and really sends the nearer point to the farther. -/
theorem exists_strict_inward_reflection_of_norm_lt {N : ℕ} {x y : Space N}
    (hxy : ‖x‖ < ‖y‖) :
    ∃ n : Space N, ‖n‖ = 1 ∧ ∃ t : ℝ, t < 0 ∧
      t < ⟪n, x⟫_ℝ ∧ reflection n t x = y := by
  let a : Space N := (1 / 2 : ℝ) • (x + y)
  have hne : x ≠ y := by intro he; simp only [he, lt_self_iff_false] at hxy
  have hr : ‖x - a‖ = ‖y - a‖ := by
    have hv : y - a = -(x - a) := by dsimp [a]; module
    rw [hv, norm_neg]
  obtain ⟨n, hn, hswap⟩ := BallRadial.exists_reflection_of_same_center_norm hne hr
  let t : ℝ := ⟪n, a⟫_ℝ
  have hswap' : reflection n t x = y := hswap
  have hgap : 0 < ‖y‖ ^ 2 - ‖x‖ ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg x) (norm_nonneg y)).mpr hxy)
  have hprod : 0 < 4 * (⟪n, x⟫_ℝ - t) * (-t) := by
    rw [← reflection_norm_sq_gap hn t x, hswap']
    exact hgap
  have htne : t ≠ 0 := by
    intro he
    simp only [he, neg_zero, mul_zero, lt_self_iff_false] at hprod
  have hpreferred (n' : Space N) (hn' : ‖n'‖ = 1) (t' : ℝ)
      (ht' : t' < 0) (hswap'' : reflection n' t' x = y) : t' < ⟪n', x⟫_ℝ := by
    have hp : 0 < 4 * (⟪n', x⟫_ℝ - t') * (-t') := by
      rw [← reflection_norm_sq_gap hn' t' x, hswap'']
      exact hgap
    by_contra! hle
    have hnp : 4 * (⟪n', x⟫_ℝ - t') * (-t') ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hle))
        (neg_nonneg.mpr ht'.le)
    exact (not_lt_of_ge hnp) hp
  by_cases ht : t < 0
  · exact ⟨n, hn, t, ht, hpreferred n hn t ht hswap', hswap'⟩
  · have htpos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht) htne.symm
    have hn' : ‖-n‖ = 1 := by simpa only [norm_neg] using hn
    have hswap'' : reflection (-n) (-t) x = y :=
      (reflection_neg_normal hn t x).trans hswap'
    have ht' : -t < 0 := by linarith
    exact ⟨-n, hn', -t, ht', hpreferred (-n) hn' (-t) ht' hswap'', hswap''⟩

theorem norm_strict_order_of_fixed_inward {N : ℕ} {v : Profile N}
    (hfixed : ∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ, t < 0 → polarize n t v = v)
    {x y : Space N} (hxy : ‖x‖ < ‖y‖) : v y ≤ v x := by
  obtain ⟨n, hn, t, ht, hx, hswap⟩ := exists_strict_inward_reflection_of_norm_lt hxy
  have hp := congrFun (hfixed n hn t ht) x
  rw [polarize_of_height_ge hn hx.le, hswap] at hp
  exact (le_max_right _ _).trans_eq hp

/-- Equal radii are paid by actual outward perturbations and continuity,
not by incorrectly asserting a strict zero-offset score gain. -/
theorem norm_order_of_fixed_inward {N : ℕ} {v : Profile N} (hv : Continuous v)
    (hfixed : ∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ, t < 0 → polarize n t v = v)
    {x y : Space N} (hxy : ‖x‖ ≤ ‖y‖) : v y ≤ v x := by
  by_cases hy : y = 0
  · have hx : x = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [hy, norm_zero] using hxy)
      (norm_nonneg x))
    simp only [hx, hy, le_refl]
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let c : ℕ → ℝ := fun j => 1 + 1 / ((j : ℝ) + 1)
    let z : ℕ → Space N := fun j => c j • y
    have hc : Tendsto c atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hz : Tendsto z atTop (𝓝 y) := by
      simpa only [one_smul] using hc.smul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y))
    apply le_of_tendsto (hv.tendsto y |>.comp hz)
    apply Eventually.of_forall
    intro j
    have hcpos : 0 < c j := by dsimp [c]; positivity
    have hcgt : 1 < c j := by
      dsimp [c]
      have he : 0 < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    have hynorm : ‖y‖ < ‖z j‖ := by
      change ‖y‖ < ‖c j • y‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
      nlinarith
    exact norm_strict_order_of_fixed_inward hfixed (hxy.trans_lt hynorm)

/-- Actual pointwise radial decreasing content of the continuous fixed
profile, on every positive radius and at every nonzero spatial point. -/
theorem radial_content_of_fixed_inward {N : ℕ} (hN : 1 ≤ N) {v : Profile N}
    (hv : Continuous v) (hnn : ∀ x, 0 ≤ v x)
    (hfixed : ∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ, t < 0 → polarize n t v = v) :
    ∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ U r) ∧
      (∀ x : Space N, x ≠ 0 → v x = U ‖x‖) := by
  let i : Fin N := ⟨0, by omega⟩
  let e : Space N := ReflectionCenter.axis i
  have he : ‖e‖ = 1 := ReflectionCenter.axis_norm i
  let U : ℝ → ℝ := fun r => v (r • e)
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he, mul_one]
  refine ⟨U, ?_, fun r _ => hnn (r • e), ?_⟩
  · intro r hr s hs hrs
    exact norm_order_of_fixed_inward hv hfixed
      (by simpa only [hnorm r hr.le, hnorm s hs.le] using hrs)
  · intro x hx
    have heq : ‖x‖ = ‖‖x‖ • e‖ := (hnorm ‖x‖ (norm_nonneg x)).symm
    exact le_antisymm (norm_order_of_fixed_inward hv hfixed heq.symm.le)
      (norm_order_of_fixed_inward hv hfixed heq.le)

/-- The actual finite inward-polarization construction now supplies the
radial content as a conclusion. Positive-superlevel distributions and the
Riesz integral comparison are still separately required. -/
theorem exists_radial_finite_inward_uniform_limit {N : ℕ} (hN : 1 ≤ N)
    {f : Profile N} {K : NNReal} {B R : ℝ} (hR : 0 ≤ R) (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ v : Profile N, LipschitzWith K v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧
      (∀ x, R < ‖x‖ → v x = 0) ∧
      (∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ U r) ∧
        ∀ x : Space N, x ≠ 0 → v x = U ‖x‖) ∧
      ∃ g : ℕ → Profile N, (∀ j, FiniteInwardPolarization f (g j)) ∧
        TendstoUniformly g v atTop := by
  obtain ⟨v, hv, hVB, hVR, hfix, g, hg, hlim⟩ :=
    exists_fixed_finite_inward_uniform_limit hR hf hB hsupport
  exact ⟨v, hv, hVB, hVR, radial_content_of_fixed_inward hN hv.continuous
    (fun x => (hVB x).1) hfix, g, hg, hlim⟩

end TF082.Polar
end
end

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF082.Polar
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)

theorem finite_gain {f v : X → ℝ} (hf : valid f) (h : FiniteInwardPolarization f v)
    (κ : ℝ) : valid v ∧ M v = M f ∧ (H v).toReal ≤ (H f).toReal ∧ J κ f ≤ J κ v := by
  induction h with
  | refl => exact ⟨hf,rfl,le_rfl,le_rfl⟩
  | step _ n t hn _ ih =>
    obtain ⟨hv,hm,hh,hj⟩ := ih
    obtain ⟨hg,hmg⟩ := polar_valid hn t hv
    exact ⟨hg,hmg.trans hm,(polar_H hn t hv).trans hh,hj.trans (polar_J hn t hv κ)⟩

theorem compact_int {R : ℝ} {f : X → ℝ} (hc : Continuous f)
    (hs : ∀ x, R < ‖x‖ → f x = 0) : Integrable f volume := by
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) R)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hx (hs x h))

theorem compact_observable {R B c : ℝ} {g : ℕ → X → ℝ} {v : X → ℝ}
    (hc : ∀ n, Continuous (g n)) (hb : ∀ n x, 0 ≤ g n x ∧ g n x ≤ B)
    (hs : ∀ n x, R < ‖x‖ → g n x = 0) (hl : TendstoUniformly g v atTop)
    {φ : ℝ → ℝ} (hp : Continuous φ) (h0 : φ 0 = 0)
    (hint : ∀ n, (∫ x, φ (g n x)) = c) : (∫ x, φ (v x)) = c := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := B)).exists_bound_of_continuousOn
    hp.continuousOn
  let s := closedBall (0:X) R
  have hI : Integrable (s.indicator fun _ => D) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have ht : Tendsto (fun n => ∫ x, φ (g n x)) atTop (𝓝 (∫ x, φ (v x))) := by
    apply tendsto_integral_of_dominated_convergence _ (fun n => (hp.comp (hc n)).aestronglyMeasurable) hI
    · intro n
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
        exact hD _ (hb n x)
      · have hx' : R < ‖x‖ := by simpa only [s, mem_closedBall,dist_zero_right,not_le] using hx
        rw [indicator_of_notMem hx,Function.comp_apply,hs n x hx',h0,norm_zero]
    · exact .of_forall (fun x => (hp.tendsto _).comp (hl.tendsto_at x))
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (hint n).symm)

set_option maxHeartbeats 1000000 in
theorem valid_uniform {R B D : ℝ} {g : ℕ → X → ℝ} {v : X → ℝ}
    (hg : ∀ n, valid (g n)) (hd : ∀ n, (H (g n)).toReal ≤ D)
    (hc : ∀ n, Continuous (g n)) (hb : ∀ n x, 0 ≤ g n x ∧ g n x ≤ B)
    (hs : ∀ n x, R < ‖x‖ → g n x = 0) (hl : TendstoUniformly g v atTop)
    (hv : Continuous v) (hn : ∀ x, 0 ≤ v x) (hz : ∀ x, R < ‖x‖ → v x = 0) :
    valid v := by
  have ha : A v = 1 := by
    unfold A
    exact compact_observable (g := g) (v := v) hc hb hs hl (φ := fun r => r^2)
      (continuous_id.pow 2) (by norm_num) (fun n => (hg n).2.2.2.2.1)
  have he : Ent v = 0 := by
    change (∫ x, ent (v x)) = 0
    exact compact_observable (g := g) (v := v) hc hb hs hl ent_cont
      (by simp [ent]) (fun n => (hg n).2.2.2.2.2.1)
  have hv2 : MemLp v 2 volume := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr
    (compact_int (hv.pow 2) (R := R) fun x hx => by simp [hz x hx])
  refine ⟨hv.aemeasurable,.of_forall hn,(H_iff hv2).mp ?_,?_,ha,he,?_⟩
  · apply l1_closed (C := D) (fun n => ((adm_iff _).mpr (hg n)).1.2.1)
      (near_limit (F := g) (.of_forall hl.tendsto_at))
    intro n
    simp_rw [Real.norm_eq_abs,fun z => abs_of_nonneg (near_nn (g n) z)]
    rw [TF086transfer.H_eq ((adm_iff _).mpr (hg n)).1]
    exact hd n
  · have hw : Continuous W := by unfold W; fun_prop (disch := intro x; positivity)
    exact compact_int (hw.mul (hv.pow 2)) (R := R) fun x hx => by simp [hz x hx]
  · exact compact_int ((Real.continuous_mul_log.comp hv).pow 2) (R := R) fun x hx => by
      simp [hz x hx,mom]

end TF082.Polar
end

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF082.Polar
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)

/-- Uniformly bounded test profiles in a common ball have continuous far interaction
under pointwise convergence. Domination is by the product of the two ball indicators. -/
theorem compact_far {R B : ℝ} {g : ℕ → X → ℝ} {v : X → ℝ}
    (hg : ∀ n, valid (g n)) (hv : valid v)
    (hb : ∀ n x, 0 ≤ g n x ∧ g n x ≤ B)
    (hs : ∀ n x, R < ‖x‖ → g n x = 0) (hl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => ∫ z, fr 1 (g n) z) atTop (𝓝 (∫ z, fr 1 v z)) := by
  have he (n : ℕ) := ((adm_iff _).mpr (hg n)).1
  have he' := ((adm_iff _).mpr hv).1
  let s := closedBall (0:X) R
  let b := s.indicator (fun _ => B)
  have hi : Integrable b volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hbg (n : ℕ) (x : X) : g n x ≤ b x := by
    by_cases hx : x ∈ s
    · simpa only [b,indicator_of_mem hx] using (hb n x).2
    · have hx' : R < ‖x‖ := by simpa only [s,mem_closedBall,dist_zero_right,not_le] using hx
      simp only [b,indicator_of_notMem hx,hs n x hx',le_refl]
  have hn (x : X) : 0 ≤ b x := (hb 0 x).1.trans (hbg 0 x)
  have ht : Tendsto (fun n => ∫ z, far (g n) (g n) z ∂μ) atTop (𝓝 (∫ z, far v v z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence _ (fun n => (far_int (he n) (he n)).1)
      (hi.mul_prod hi)
    · intro n
      apply Eventually.of_forall
      intro z
      change ‖far (g n) (g n) z‖ ≤ b z.1 * b z.2
      unfold far
      split
      next h =>
        have h0 := mul_nonneg (hb n z.1).1 (hb n z.2).1
        rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg h0 (by positivity))]
        exact (div_le_self h0 (one_le_pow₀ h)).trans
          (mul_le_mul (hbg n z.1) (hbg n z.2) (hb n z.2).1 (hn z.1))
      next =>
        rw [norm_zero]
        exact mul_nonneg (hn _) (hn _)
    · apply Eventually.of_forall
      intro z
      unfold far
      by_cases h : 1 ≤ ‖z.1-z.2‖
      · simp only [h,ite_true]
        exact ((hl z.1).mul (hl z.2)).div_const _
      · simp [h]
  simp_rw [far_eq he',fun n => far_eq (he n)] at ht
  exact ht

/-- Fatou in a form accepting a moving upper cap. -/
theorem near_pass_cap {g : ℕ → X → ℝ} {v : X → ℝ}
    (hg : ∀ n, valid (g n)) (hv : valid v)
    (hl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (v x)))
    {u : ℕ → ℝ} {b : ℝ} (hu : Tendsto u atTop (𝓝 b))
    (hc : ∀ n, (H (g n)).toReal ≤ u n) : (H v).toReal ≤ b := by
  have he (n : ℕ) := ((adm_iff _).mpr (hg n)).1
  have he' := ((adm_iff _).mpr hv).1
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  rw [← TF086transfer.H_eq he'] at ha'
  have hpass := lower_pass (fun n => (he n).2.1) he'.2.1
    (fun n => .of_forall (near_nn (g n))) (near_limit (F := g) (.of_forall hl)) ha'
  obtain ⟨n,hn,hna⟩ := (hpass.and (hu.eventually_lt_const ha)).exists
  rw [TF086transfer.H_eq (he n)] at hn
  exact hn.not_ge ((hc n).trans hna.le)

theorem compact_J_pass {κ L R B : ℝ} {g : ℕ → X → ℝ} {v : X → ℝ}
    (hg : ∀ n, valid (g n)) (hv : valid v)
    (hb : ∀ n x, 0 ≤ g n x ∧ g n x ≤ B)
    (hs : ∀ n x, R < ‖x‖ → g n x = 0) (hl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (v x)))
    (hj : ∀ n, L ≤ J κ (g n)) : L ≤ J κ v := by
  have hp : 0 < 2 * σ := by unfold σ; positivity
  have ht := compact_far hg hv hb hs hl
  have hu := (((ht.div_const σ).const_add (κ * 1)).sub_const L).mul_const (2 * σ)
  have hd := near_pass_cap hg hv hl hu (by
    intro n
    apply (div_le_iff₀ hp).mp
    have h := hj n
    rw [J,(hg n).2.2.2.2.1] at h
    linarith only [h])
  rw [J,hv.2.2.2.2.1]
  linarith only [(div_le_iff₀ hp).mpr hd]

/-- Actual finite inward polarizations of a valid compact Lipschitz test yield
a centered radial limit. The normalization and entropy are exact in the limit;
the second logarithmic moment is preserved, while the near energy can only go down.
The same limit improves all unpenalized objectives simultaneously. -/
theorem radial_gain {f : X → ℝ} {K : ℝ≥0} {B R : ℝ}
    (hf : valid f) (hR : 0 ≤ R) (hk : LipschitzWith K f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hs : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ v : X → ℝ, valid v ∧ decreasing v ∧ centered v ∧
      LipschitzWith K v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧ (∀ x, R < ‖x‖ → v x = 0) ∧
      A v = A f ∧ Ent v = Ent f ∧ M v = M f ∧ (H v).toReal ≤ (H f).toReal ∧
      (∀ κ, J κ f ≤ J κ v) ∧
      ∃ g : ℕ → X → ℝ, (∀ n, FiniteInwardPolarization f (g n)) ∧
        TendstoUniformly g v atTop ∧
        Tendsto (fun n => ∫ z, fr 1 (g n) z) atTop (𝓝 (∫ z, fr 1 v z)) := by
  obtain ⟨v,hk',hb',hs',⟨U,hU,_,hUv⟩,g,hg,hl⟩ :=
    exists_radial_finite_inward_uniform_limit (N := 3) (by decide) hR hk hb hs
  have hr : decreasing v := by
    refine ⟨U,hU,?_⟩
    filter_upwards [volume.ae_ne (0:X)] with x hx
    exact hUv x hx
  have hcenter : centered v := centered_of_bounded hr (.of_forall fun x => (hb' x).2)
  have hd (n : ℕ) := (hg n).test_class hk hb hs
  have hi (n : ℕ) := finite_gain hf (hg n) 0
  have hf' (n : ℕ) := (hi n).1
  have hD (n : ℕ) := (hi n).2.2.1
  have hc (n : ℕ) := (hd n).1.continuous
  have hB (n : ℕ) := (hd n).2.1
  have hS (n : ℕ) := (hd n).2.2
  have hv := valid_uniform hf' hD hc hB hS hl hk'.continuous (fun x => (hb' x).1) hs'
  have hm : M v = M f := compact_observable (g := g) (v := v) hc hB hS hl
    (φ := mom) (Real.continuous_mul_log.pow 2) (by simp [mom]) (fun n => (hi n).2.1)
  have hh := near_pass_cap hf' hv hl.tendsto_at
    (tendsto_const_nhds (x := (H f).toReal)) hD
  refine ⟨v,hv,hr,hcenter,hk',hb',hs',hv.2.2.2.2.1.trans hf.2.2.2.2.1.symm,
    hv.2.2.2.2.2.1.trans hf.2.2.2.2.2.1.symm,hm,hh,?_,g,hg,hl,
    compact_far hf' hv hB hS hl.tendsto_at⟩
  intro κ
  exact compact_J_pass hf' hv hB hS hl.tendsto_at (fun n => (finite_gain hf (hg n) κ).2.2.2)

/-- A C¹ compactly supported admissible test can be replaced by a radial
nonincreasing one without lowering its penalized value. -/
theorem radial_dominates {f : X → ℝ} (hf : valid f) (hc : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) (κ t : ℝ) :
    ∃ v : X → ℝ, valid v ∧ decreasing v ∧ J κ f - t*M f/2 ≤ J κ v - t*M v/2 := by
  obtain ⟨K,hk⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc (by norm_num)
  obtain ⟨B,hB⟩ := hc.continuous.bounded_above_of_compact_support hs
  obtain ⟨R,hR⟩ := hs.isCompact.isBounded.subset_closedBall (0:X)
  have hb (x : X) : 0 ≤ f x ∧ f x ≤ B :=
    ⟨hn x, (le_abs_self (f x)).trans (by simpa only [Real.norm_eq_abs] using hB x)⟩
  have hz (x : X) (hx : max 0 R < ‖x‖) : f x = 0 := by
    by_contra h
    have hx' : x ∈ tsupport f := subset_closure (show x ∈ Function.support f from h)
    exact hx.not_ge ((mem_closedBall_zero_iff.mp (hR hx')).trans (le_max_right _ _))
  obtain ⟨v,hv,hr,_,_,_,_,_,_,hm,_,hj,_⟩ := radial_gain hf (le_max_left 0 R) hk hb hz
  refine ⟨v,hv,hr,?_⟩
  rw [hm]
  exact sub_le_sub (hj κ) le_rfl
end TF082.Polar
end

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Approx
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open scoped Convolution

def θ (n : ℕ) (x : X) := min 1 (max 0 ((n:ℝ)-‖x‖))
def crop (n : ℕ) (a : ℝ) := min (n:ℝ) (max 0 a)
def cut (f : X → ℝ) (n : ℕ) (x : X) := θ n x * crop n (f x)

theorem θ_bounds (n : ℕ) (x : X) : 0 ≤ θ n x ∧ θ n x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem crop_bounds (n : ℕ) (a : ℝ) : 0 ≤ crop n a ∧ crop n a ≤ n :=
  ⟨le_min (Nat.cast_nonneg _) (le_max_left _ _),min_le_left _ _⟩

theorem crop_le (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : crop n a ≤ a := by
  rw [crop,max_eq_right ha]; exact min_le_right _ _

theorem cut_bounded (f : X → ℝ) (n : ℕ) (x : X) : 0 ≤ cut f n x ∧ cut f n x ≤ n := by
  obtain ⟨ha,hb⟩ := θ_bounds n x
  obtain ⟨hc,hd⟩ := crop_bounds n (f x)
  exact ⟨mul_nonneg ha hc,(mul_le_of_le_one_left hc hb).trans hd⟩

theorem cut_le (f : X → ℝ) (n : ℕ) {x : X} (hx : 0 ≤ f x) : cut f n x ≤ f x :=
  (mul_le_of_le_one_left (crop_bounds n (f x)).1 (θ_bounds n x).2).trans (crop_le n hx)

theorem cut_supp (f : X → ℝ) (n : ℕ) (x : X) (hx : (n:ℝ) < ‖x‖) : cut f n x = 0 := by
  simp [cut,θ,max_eq_left (sub_nonpos.mpr hx.le)]

theorem cut_eventually (f : X → ℝ) {x : X} (hx : 0 ≤ f x) :
    ∀ᶠ n in atTop, cut f n x = f x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1+‖x‖)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n hn ha
  have h : 1 ≤ (n:ℝ) - ‖x‖ := by linarith
  rw [cut,θ,crop,max_eq_right (zero_le_one.trans h),min_eq_left h,
    max_eq_right hx,min_eq_right ha,one_mul]

theorem cut_mem {f : X → ℝ} (hf : valid f) (n : ℕ) : MemLp (cut f n) 2 volume := by
  have hθ : Measurable (θ n) := by unfold θ; fun_prop
  have hc : Measurable (crop n) := by unfold crop; fun_prop
  apply hf.mem.mono' (hθ.aestronglyMeasurable.mul (hc.comp_aemeasurable hf.1).aestronglyMeasurable)
  filter_upwards [hf.2.1] with x hx
  change ‖cut f n x‖ ≤ f x
  rw [Real.norm_eq_abs,abs_of_nonneg (cut_bounded _ _ _).1]
  exact cut_le f n hx

theorem min_diff (u a b : ℝ) : |min u a - min u b| ≤ |a-b| := by
  simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (a-b))] using abs_min_sub_min_le_max u a u b

theorem max_diff (a b : ℝ) : |max 0 a - max 0 b| ≤ |a-b| := by
  simpa only [max_comm a 0,max_comm b 0] using abs_max_sub_max_le_abs a b 0

theorem θ_diff (n : ℕ) (x y : X) : |θ n x - θ n y| ≤ ‖x-y‖ := by
  apply (min_diff _ _ _).trans
  apply (max_diff _ _).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact abs_norm_sub_norm_le _ _

theorem crop_diff (n : ℕ) (a b : ℝ) : |crop n a - crop n b| ≤ |a-b| :=
  (min_diff _ _ _).trans (max_diff _ _)

theorem cut_diff (f : X → ℝ) (n : ℕ) (x y : X) (hx : 0 ≤ f x) :
    (cut f n x - cut f n y)^2 ≤ 2*(f x - f y)^2 + 2*f x^2*‖x-y‖^2 := by
  have h₁ := mul_le_mul (sq_le_sq.mpr ((θ_diff n x y).trans (le_abs_self _)))
    (pow_le_pow_left₀ (crop_bounds n (f x)).1 (crop_le n hx) 2)
    (sq_nonneg _) (sq_nonneg _)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (θ_bounds n y).1 (θ_bounds n y).2 2)
    (sq_le_sq.mpr (crop_diff n (f x) (f y))) (sq_nonneg _) (by norm_num)
  rw [cut,cut,show θ n x * crop n (f x) - θ n y * crop n (f y) =
    (θ n x - θ n y)*crop n (f x) + θ n y * (crop n (f x) - crop n (f y)) by ring]
  nlinarith only [h₁,h₂,sq_nonneg ((θ n x - θ n y)*crop n (f x) -
    θ n y * (crop n (f x) - crop n (f y)))]

def invSmall := (ball (0:X) 1).indicator (fun x : X => ‖x‖⁻¹)
def envelope (f : X → ℝ) (z : X × X) :=
  2 * near f f z + 2 * (f z.1^2 * invSmall (z.1-z.2))

theorem envelope_int {f : X → ℝ} (hf : valid f) : Integrable (envelope f) μ := by
  have hi := ((adm_iff f).mpr hf).1.2.1
  have hh : Integrable (fun z : X × X => f z.1^2 * invSmall (z.1-z.2)) μ := by
    have tmp := (measurePreserving_prod_sub (volume : Measure X) volume).integrable_comp_of_integrable
      (hf.mem.integrable_sq.mul_prod Smooth082.inv_ball_integrable)
    refine tmp.congr (.of_forall fun z => ?_)
    simp only [comp_apply,invSmall,indicator,mem_ball,dist_zero_right,norm_sub_rev z.2 z.1]
  exact (hi.const_mul 2).add (hh.const_mul 2)

theorem cut_near {f : X → ℝ} (hf : valid f) (n : ℕ) :
    ∀ᵐ z ∂μ, ‖near (cut f n) (cut f n) z‖ ≤ envelope f z := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.2.1] with z hx
  rw [Real.norm_eq_abs,abs_of_nonneg (near_nn _ _)]
  simp only [near,envelope,invSmall,indicator,mem_ball,dist_zero_right]
  by_cases hr : ‖z.1-z.2‖ < 1
  · simp only [hr,ite_true,← sq]
    apply (div_le_div_of_nonneg_right (cut_diff f n z.1 z.2 hx) (pow_nonneg (norm_nonneg _) 3)).trans_eq
    rcases (norm_nonneg (z.1-z.2)).eq_or_lt with h|h
    · simp [← h]
    · field_simp
  · simp [hr]

theorem cut_space {f : X → ℝ} (hf : valid f) (n : ℕ) : Espace (cut f n) := by
  have hm := cut_mem hf n
  refine ⟨hm,(envelope_int hf).mono' (near_meas hm.aestronglyMeasurable hm.aestronglyMeasurable) (cut_near hf n),?_⟩
  have hw : Measurable W := by unfold W; fun_prop
  apply hf.2.2.2.1.mono' ((hm.aestronglyMeasurable.pow 2).mul hw.aestronglyMeasurable)
  filter_upwards [hf.2.1] with x hx
  change ‖cut f n x ^ 2 * W x‖ ≤ W x * f x ^ 2
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (W_nonneg _)),mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cut_bounded _ _ _).1 (cut_le f n hx) 2)
    (W_nonneg _)

end TF082.Approx
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Approx
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open scoped Convolution

theorem mom_le {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) :
    mom b ≤ 2 * mom a + 2 * a^2 := by
  rcases hb.eq_or_lt with h|hp
  · rw [← h,mom,mom]
    simp only [zero_mul,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
    positivity
  have hpa := hp.trans_le ha
  have hr := Real.log_le_sub_one_of_pos (div_pos hpa hp)
  rw [Real.log_div hpa.ne' hp.ne'] at hr
  have hd := mul_le_mul_of_nonneg_right hr hp.le
  rw [sub_mul _ 1,div_mul_cancel₀ _ hp.ne'] at hd
  have hl := Real.log_le_log hp ha
  have hg : |b*Real.log b| ≤ |a*Real.log a| + a := by
    rcases le_total 0 (Real.log a) with hs|hs
    · rw [abs_of_nonneg (mul_nonneg hpa.le hs)]
      apply abs_le.mpr
      constructor
      · nlinarith only [hd,mul_nonneg hp.le hs,mul_nonneg hpa.le hs,hp]
      · nlinarith only [mul_le_mul_of_nonneg_left hl hp.le,mul_le_mul_of_nonneg_right ha hs,hpa]
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpa.le hs)]
      apply abs_le.mpr
      constructor
      · nlinarith only [hd,mul_le_mul_of_nonpos_right ha hs,hp]
      · nlinarith only [mul_nonpos_of_nonneg_of_nonpos hp.le (hl.trans hs),
          mul_nonpos_of_nonneg_of_nonpos hpa.le hs,hpa]
  have he := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at he
  unfold mom
  nlinarith only [he,sq_nonneg (|a*Real.log a| - a),sq_abs (a*Real.log a)]

theorem ent_le (a : ℝ) : ‖ent a‖ ≤ a^2 + mom a := by
  rw [Real.norm_eq_abs,ent,sq,mul_assoc,abs_mul,mom,← sq]
  simpa only [sq_abs] using TF086transfer.mul_le_add_sq |a| |a*Real.log a|

theorem cut_integrals {f : X → ℝ} (hf : valid f) {V : ℝ → ℝ}
    (hv : Continuous V) (hh : ∀ a, ‖V a‖ ≤ a^2 + mom a) :
    (∀ n, Integrable (fun x => V (cut f n x)) volume) ∧
    Tendsto (fun n => ∫ x, V (cut f n x)) atTop (𝓝 (∫ x, V (f x))) := by
  let B := fun x => 3 * (f x)^2 + 2 * mom (f x)
  have hi : Integrable B volume :=
    (hf.mem.integrable_sq.const_mul 3).add (hf.2.2.2.2.2.2.const_mul 2)
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => V (cut f n x)) volume :=
    (hv.measurable.comp_aemeasurable (cut_mem hf n).aemeasurable).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂volume, ‖V (cut f n x)‖ ≤ B x := by
    filter_upwards [hf.2.1] with x hx
    have h₁ := (cut_bounded f n x).1
    have h₂ := cut_le f n hx
    unfold B
    linarith only [hh (cut f n x),pow_le_pow_left₀ h₁ h₂ 2,mom_le h₁ h₂]
  refine ⟨fun n => hi.mono' (hm n) (hb n),tendsto_integral_of_dominated_convergence B hm hi hb ?_⟩
  filter_upwards [hf.2.1] with x hx
  exact tendsto_const_nhds.congr' ((cut_eventually f hx).mono (fun n h => congrArg V h.symm))

theorem cut_A {f : X → ℝ} (hf : valid f) : Tendsto (fun n => A (cut f n)) atTop (𝓝 (A f)) :=
  (cut_integrals hf (V := fun a => a^2) (by fun_prop) (fun a => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a)]
    exact le_add_of_nonneg_right (sq_nonneg _))).2

theorem cut_Ent {f : X → ℝ} (hf : valid f) :
    Tendsto (fun n => Ent (cut f n)) atTop (𝓝 (Ent f)) :=
  (cut_integrals hf ent_cont ent_le).2

theorem cut_M {f : X → ℝ} (hf : valid f) :
    (∀ n, Integrable (fun x => mom (cut f n x)) volume) ∧
    Tendsto (fun n => M (cut f n)) atTop (𝓝 (M f)) :=
  cut_integrals hf (V := mom) (Real.continuous_mul_log.pow 2) (fun a => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ mom a from sq_nonneg _)]
    exact le_add_of_nonneg_left (sq_nonneg _))

theorem cut_far {f : X → ℝ} (hf : valid f) :
    Tendsto (fun n => ∫ z, far (cut f n) (cut f n) z ∂μ) atTop (𝓝 (∫ z, far f f z ∂μ)) := by
  have he := ((adm_iff _).mpr hf).1
  apply tendsto_integral_of_dominated_convergence (far f f)
    (fun n => (far_int (cut_space hf n) (cut_space hf n)).1) (far_int he he)
  · intro n
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.2.1,
      Measure.quasiMeasurePreserving_snd.ae hf.2.1] with z hx hy
    unfold far
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg
        (mul_nonneg (cut_bounded f n z.1).1 (cut_bounded f n z.2).1) (by positivity))]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (cut_le f n hx) (cut_le f n hy) (cut_bounded f n z.2).1 hx) (by positivity)
    · simp
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.2.1,
      Measure.quasiMeasurePreserving_snd.ae hf.2.1] with z hx hy
    apply tendsto_const_nhds.congr'
    filter_upwards [cut_eventually f hx,cut_eventually f hy] with n hn hm
    simp only [far,hn,hm]

theorem cut_H {f : X → ℝ} (hf : valid f) :
    Tendsto (fun n => (H (cut f n)).toReal) atTop (𝓝 (H f).toReal) := by
  have he := ((adm_iff _).mpr hf).1
  simp_rw [← TF086transfer.H_eq he,fun n => (TF086transfer.H_eq (cut_space hf n)).symm]
  apply tendsto_integral_of_dominated_convergence (envelope f)
    (fun n => (cut_space hf n).2.1.1) (envelope_int hf) (cut_near hf)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.2.1,
    Measure.quasiMeasurePreserving_snd.ae hf.2.1] with z hx hy
  apply tendsto_const_nhds.congr'
  filter_upwards [cut_eventually f hx,cut_eventually f hy] with n hn hm
  simp only [near,hn,hm]

end TF082.Approx
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Approx
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open scoped Convolution

-- Reuse of our verified TF086-02 kernels and Jensen argument (Old.lean).
def moll (φ u : X → ℝ) : X → ℝ :=
  (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)

def raw086 (r : ℝ) (x : X) := smoothTransition (2 - (2 * ‖x‖ ^ 2) / r ^ 2)

def ker086 (r : ℝ) (x : X) := raw086 r x / (∫ y, raw086 r y)

theorem raw086_diff (r : ℝ) (n : ℕ) : ContDiff ℝ n (raw086 r) := by
  exact smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_id.norm_sq ℝ)).div_const _))

theorem raw086_supp {r : ℝ} (hr : 0 < r) : support (raw086 r) ⊆ ball 0 r := by
  apply support_subset_iff'.mpr
  intro x hx
  rw [mem_ball_zero_iff, not_lt] at hx
  apply smoothTransition.zero_of_nonpos
  rw [sub_nonpos, le_div_iff₀ (by positivity : 0 < r ^ 2)]
  gcongr

theorem ker086_supp {r : ℝ} (hr : 0 < r) : support (ker086 r) ⊆ ball 0 r := by
  apply support_subset_iff'.mpr
  intro x hx
  rw [ker086, support_subset_iff'.mp (raw086_supp hr) x hx, zero_div]

theorem ker086_diff (r : ℝ) (n : ℕ) : ContDiff ℝ n (ker086 r) :=
  (raw086_diff r n).div_const _

theorem ker086_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (ker086 r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) r)
    ((ker086_supp hr).trans ball_subset_closedBall)

theorem raw086_int {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall (0 : X) (r/2)) ≤ ∫ x, raw086 r x := by
  have hi : Integrable (raw086 r) volume :=
    (raw086_diff r 1).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) r)
        ((raw086_supp hr).trans ball_subset_closedBall))
  calc
    _ = ∫ _x in closedBall (0 : X) (r/2), (1:ℝ) := by simp
    _ = ∫ x in closedBall (0 : X) (r/2), raw086 r x := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro x hx
      rw [mem_closedBall_zero_iff] at hx
      symm
      apply smoothTransition.one_of_one_le
      have hc := pow_le_pow_left₀ (norm_nonneg x) hx 2
      have hd : 2 * ‖x‖ ^ 2 / r ^ 2 ≤ 1 := by
        rw [div_le_iff₀ (by positivity : 0 < r ^ 2)]
        nlinarith [sq_nonneg r]
      linarith
    _ ≤ _ := setIntegral_le_integral hi (.of_forall fun _ => smoothTransition.nonneg _)

theorem raw086_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ x, raw086 r x := by
  apply lt_of_lt_of_le _ (raw086_int hr)
  exact ENNReal.toReal_pos
    (measure_closedBall_pos _ _ (by positivity : 0 < r/2)).ne' measure_closedBall_lt_top.ne

theorem ker086_integral {r : ℝ} (hr : 0 < r) : (∫ x, ker086 r x) = 1 := by
  unfold ker086
  rw [integral_div, div_self (raw086_pos hr).ne']

theorem ker086_nn {r : ℝ} (hr : 0 < r) (x : X) : 0 ≤ ker086 r x :=
  div_nonneg (smoothTransition.nonneg _) (raw086_pos hr).le

theorem ker086_bound {r : ℝ} (hr : 0 < r) (x : X) :
    ker086 r x ≤ 2 ^ Module.finrank ℝ X / volume.real (closedBall (0 : X) r) := by
  have hb : volume.real (closedBall (0 : X) r) =
      2 ^ Module.finrank ℝ X * volume.real (closedBall (0 : X) (r / 2)) := by
    rw [Measure.addHaar_real_closedBall' _ _ hr.le,
      Measure.addHaar_real_closedBall' _ _ (by positivity : 0 ≤ r / 2),
      ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hp : 0 < volume.real (closedBall (0 : X) r) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' measure_closedBall_lt_top.ne
  rw [ker086, div_le_div_iff₀ (raw086_pos hr) hp]
  calc
    _ ≤ 1 * volume.real (closedBall (0 : X) r) :=
      mul_le_mul_of_nonneg_right (smoothTransition.le_one _) hp.le
    _ ≤ _ := by rw [one_mul, hb]; exact mul_le_mul_of_nonneg_left (raw086_int hr) (by positivity)

theorem ker086_bdd {C r : ℝ} {u : X → ℝ} (hr : 0 < r)
    (hu : LocallyIntegrable u volume) (hc : ∀ x, |u x| ≤ C) (x : X) :
    |moll (ker086 r) u x| ≤ C := by
  have hh := dist_convolution_le (x₀ := x) (z₀ := (0:ℝ))
    ((abs_nonneg _).trans (hc 0)) (ker086_supp hr) (ker086_nn hr) (ker086_integral hr)
    hu.aestronglyMeasurable (fun t _ => by simpa using hc t)
  simpa [moll] using hh

theorem ker086_ae {u : X → ℝ} {r : ℕ → ℝ} (hp : ∀ i, 0 < r i)
    (hr : Tendsto r atTop (𝓝 0)) (hu : LocallyIntegrable u volume) :
    ∀ᵐ x ∂volume, Tendsto (fun n => moll (ker086 (r n)) u x) atTop (𝓝 (u x)) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hu] with x hx
  simp only [moll, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr, Eventually.of_forall hp⟩
  have ht := (hx.comp (Besicovitch.tendsto_filterAt volume x)).comp hr'
  apply tendsto_integral_smul_of_tendsto_average_norm_sub (2 ^ Module.finrank ℝ X) ht
  · filter_upwards with i using hu.integrableOn_isCompact (isCompact_closedBall _ _)
  · apply tendsto_const_nhds.congr (fun i => ?_)
    rw [← integral_neg_eq_self]
    simp only [sub_neg_eq_add, integral_add_left_eq_self, ker086_integral (hp i)]
  · filter_upwards with i
    intro t ht
    have hb : x - t ∈ ball (0 : X) (r i) := ker086_supp (hp i) ht
    simpa [dist_eq_norm_sub'] using (mem_ball_zero_iff.mp hb).le
  · filter_upwards with i hi
    rw [abs_of_nonneg (ker086_nn (hp i) _), Measure.addHaar_real_closedBall_center]
    exact ker086_bound (hp i) _

theorem square_moll_aux {w v : X → ℝ} {a : ℝ}
    (hw : Integrable w volume) (hp : ∀ y, 0 ≤ w y) (hn : (∫ y, w y) = 1)
    (hv : Integrable (fun y => w y * v y) volume)
    (ha : 0 ≤ a) (he : Integrable (fun y => w y * (v y * v y / a)) volume) :
    (∫ y, w y * v y) * (∫ y, w y * v y) / a ≤ ∫ y, w y * (v y * v y / a) := by
  let m := ∫ y, w y * v y
  calc
    _ = ∫ y, ((2 * m) * (w y * v y) - (m * m) * w y) / a := by
      rw [integral_div, integral_sub (hv.const_mul _) (hw.const_mul _),
        integral_const_mul, integral_const_mul, hn]
      unfold m
      ring
    _ ≤ _ := by
      refine integral_mono (((hv.const_mul _).sub (hw.const_mul _)).div_const a) he ?_
      intro y
      change ((2 * m) * (w y * v y) - (m * m) * w y) / a ≤ w y * (v y * v y / a)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg (hp y) (sq_nonneg (v y - m))]) ha

theorem moll_near {φ : X → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hp : ∀ x, 0 ≤ φ x) (hn : (∫ x, φ x) = 1) {u : X → ℝ} (hu : LocallyIntegrable u volume)
    (hE : Integrable (near u u) μ) :
    Integrable (near (moll φ u) (moll φ u)) μ ∧
    (∫ z, near (moll φ u) (moll φ u) z ∂μ) ≤ ∫ z, near u u z ∂μ := by
  have hw : Integrable φ volume := hφ.integrable_of_hasCompactSupport hc
  have hP : MeasurePreserving (fun p : X × (X × X) => (p.1, p.2 - (p.1,p.1)))
      (volume.prod μ) (volume.prod μ) := by
    exact MeasurePreserving.skew_product (g := fun y z => z - (y,y))
      (MeasurePreserving.id volume) (by unfold uncurry; fun_prop)
      (.of_forall fun y => map_sub_right_eq_self μ (y,y))
  let B := fun (y : X) (z : X × X) => φ y * near u u (z - (y,y))
  have hB : Integrable (uncurry B) (volume.prod μ) :=
    hP.integrable_comp_of_integrable (hw.mul_prod hE)
  have hmoll : Continuous (moll φ u) :=
    hc.continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hφ hu
  have hi (x : X) : Integrable (fun y => φ y * u (x-y)) volume :=
    hc.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hφ hu x
  have hj : ∀ᵐ z ∂μ, near (moll φ u) (moll φ u) z ≤ ∫ y, B y z := by
    filter_upwards [hB.prod_left_ae] with z hz
    change Integrable (fun y => B y z) volume at hz
    by_cases hr : ‖z.1-z.2‖ < 1
    · simp only [B, near, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right,
        hr, ite_true] at hz ⊢
      have hd : Integrable (fun y => φ y * (u (z.1 - y) - u (z.2 - y))) volume := by
        simp_rw [mul_sub]
        exact (hi _).sub (hi _)
      have he : moll φ u z.1 - moll φ u z.2 = ∫ y, φ y * (u (z.1-y) - u (z.2-y)) := by
        simp_rw [mul_sub]
        rw [integral_sub (hi _) (hi _)]
        rfl
      rw [he]
      exact square_moll_aux hw hp hn hd (by positivity) hz
    · simp [B, near, sub_sub_sub_cancel_right, hr]
  have hm : Integrable (near (moll φ u) (moll φ u)) μ := by
    refine hB.integral_prod_right.mono'
      (near_meas hmoll.aestronglyMeasurable hmoll.aestronglyMeasurable) ?_
    filter_upwards [hj] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (near_nn _ _)]
    exact hz
  refine ⟨hm, (integral_mono_ae hm hB.integral_prod_right hj).trans_eq ?_⟩
  change (∫ z, ∫ y, B y z ∂volume ∂μ) = _
  rw [← integral_integral_swap hB]
  simp only [B, integral_const_mul, integral_sub_right_eq_self, integral_mul_const, hn, one_mul]


theorem smooth_out {u : X → ℝ} {R r : ℝ} (hr : 0 < r) (hra : r ≤ 1)
    (hs : ∀ x, R < ‖x‖ → u x = 0) (x : X) (hx : R+1 < ‖x‖) :
    moll (ker086 r) u x = 0 := by
  by_contra h
  obtain ⟨v, hv, y, hy, rfl⟩ :=
    support_convolution_subset (f := ker086 r) (g := u)
      (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ) (show x ∈ support (moll (ker086 r) u) from h)
  have hv' := (mem_ball_zero_iff.mp (ker086_supp hr hv)).le.trans hra
  exact hy (hs y (by linarith [norm_add_le v y]))

theorem smooth_nn {u : X → ℝ} {r : ℝ} (hr : 0 < r) (hn : ∀ x, 0 ≤ u x) (x : X) :
    0 ≤ moll (ker086 r) u x := by
  change 0 ≤ ∫ y, ker086 r y * u (x-y)
  exact integral_nonneg fun y => mul_nonneg (ker086_nn hr _) (hn _)

theorem smooth_seq {u : X → ℝ} {C R : ℝ} (hu : Espace u)
    (hn : ∀ x, 0 ≤ u x ∧ u x ≤ C) (hs : ∀ x, R < ‖x‖ → u x = 0) :
    ∃ F : ℕ → X → ℝ, (∀ n, (∀ k : ℕ, ContDiff ℝ k (F n)) ∧ HasCompactSupport (F n) ∧
      (∀ x, 0 ≤ F n x ∧ F n x ≤ C) ∧ (∀ x, R+1 < ‖x‖ → F n x = 0) ∧
      (H (F n)).toReal ≤ (H u).toReal) ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (u x)) := by
  let r : ℕ → ℝ := fun n => 1/(n+1:ℝ)
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  have hb (n : ℕ) : r n ≤ 1 := by unfold r; rw [one_div]; exact inv_le_one_of_one_le₀ (by simp)
  have hl := hu.1.locallyIntegrable (by norm_num)
  refine ⟨fun n => moll (ker086 (r n)) u,?_,ker086_ae hp tendsto_one_div_add_atTop_nhds_zero_nat hl⟩
  intro n
  have hF : ∀ k : ℕ, ContDiff ℝ k (moll (ker086 (r n)) u) := fun k =>
    (ker086_compact (hp n)).contDiff_convolution_left (n := k) _ (ker086_diff _ k) hl
  have hs' := smooth_out (hp n) (hb n) hs
  have hc : HasCompactSupport (moll (ker086 (r n)) u) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) (R+1))
    intro x hx
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (hs' x h))
  refine ⟨hF,hc,?_,hs',?_⟩
  · intro x
    have h := smooth_nn (hp n) (fun y => (hn y).1) x
    refine ⟨h,?_⟩
    dsimp only
    rw [← abs_of_nonneg h]
    exact ker086_bdd (hp n) hl (fun y => by rw [abs_of_nonneg (hn y).1]; exact (hn y).2) x
  · rw [← TF086transfer.H_eq (smooth_space hF hc),← TF086transfer.H_eq hu]
    exact (moll_near (ker086_diff _ 1).continuous (ker086_compact (hp n))
      (ker086_nn (hp n)) (ker086_integral (hp n)) hl hu.2.1).2
end TF082.Approx
end

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Approx
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open scoped Convolution


section
variable {u : X → ℝ} {F : ℕ → X → ℝ} {C R : ℝ}
    (hc : ∀ n, Continuous (F n)) (hb : ∀ n x, 0 ≤ F n x ∧ F n x ≤ C)
    (hs : ∀ n x, R < ‖x‖ → F n x = 0)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (u x)))

include hc hb hs hl
theorem compact_integrals {V : ℝ → ℝ} (hv : Continuous V) (hz : V 0 = 0) :
    Tendsto (fun n => ∫ x, V (F n x)) atTop (𝓝 (∫ x, V (u x))) := by
  obtain ⟨p,_,hp⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 C).Nonempty from ⟨F 0 0,hb 0 0⟩) hv.norm.continuousOn
  let B := (closedBall (0:X) R).indicator (fun _ => ‖V p‖)
  have hi : Integrable B volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  apply tendsto_integral_of_dominated_convergence B (fun n => (hv.comp (hc n)).aestronglyMeasurable) hi
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ closedBall (0:X) R
    · rw [show B x = ‖V p‖ from indicator_of_mem hx _]
      exact hp (hb n x)
    · have h := hs n x (by simpa using hx)
      simp [B,hx,hz,h]
  · filter_upwards [hl] with x hx using (hv.tendsto _).comp hx

theorem compact_far : Tendsto (fun n => ∫ z, far (F n) (F n) z ∂μ) atTop
    (𝓝 (∫ z, far u u z ∂μ)) := by
  let B := (closedBall (0:X) R).indicator (fun _ => C)
  have hi : Integrable B volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  have hb' (n : ℕ) (x : X) : F n x ≤ B x := by
    by_cases hx : x ∈ closedBall (0:X) R
    · rw [show B x = C from indicator_of_mem hx _]
      exact (hb n x).2
    · rw [hs n x (by simpa using hx)]
      exact (indicator_of_notMem hx _).ge
  have hb0 (x : X) := (hb 0 x).1.trans (hb' 0 x)
  apply tendsto_integral_of_dominated_convergence (fun z : X × X => B z.1 * B z.2)
    (fun n => TF086transfer.far_meas (hc n).aestronglyMeasurable (hc n).aestronglyMeasurable)
    (hi.mul_prod hi)
  · intro n
    filter_upwards with z
    unfold far
    split
    · next h =>
      have hn := mul_nonneg (hb n z.1).1 (hb n z.2).1
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hn (by positivity))]
      exact (div_le_self hn (one_le_pow₀ h)).trans
        (mul_le_mul (hb' n _) (hb' n _) (hb n z.2).1 (hb0 _))
    · rw [norm_zero]; exact mul_nonneg (hb0 _) (hb0 _)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl,
      Measure.quasiMeasurePreserving_snd.ae hl] with z hx hy
    unfold far
    by_cases h : 1 ≤ ‖z.1-z.2‖
    · simp only [h,ite_true]; exact (hx.mul hy).div_const _
    · simp [h]

end
end TF082.Approx
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Approx
open TF086transfer (μ far far_eq adm_iff Espace)

/- Renormalizing any nonzero profile to unit mass and zero entropy. -/
def score (t j b e m : ℝ) :=
  j / b - (Real.log b - 2*e/b)/3 - (t/2) * (m/b - (e/b)^2)

def value (κ t : ℝ) (f : X → ℝ) := score t (J κ f) (A f) (Ent f) (M f)

theorem value_valid {f : X → ℝ} (hf : valid f) (κ t : ℝ) :
    value κ t f = J κ f - t*M f/2 := by
  simp [value,score,hf.2.2.2.2.1,hf.2.2.2.2.2.1]
  ring

theorem eventually_above {κ t a : ℝ} {u : X → ℝ} {F : ℕ → X → ℝ} {S : ℕ → ℝ}
    (hu : Espace u) (hf : ∀ n, Espace (F n))
    (hA : Tendsto (fun n => A (F n)) atTop (𝓝 (A u)))
    (hE : Tendsto (fun n => Ent (F n)) atTop (𝓝 (Ent u)))
    (hM : Tendsto (fun n => M (F n)) atTop (𝓝 (M u)))
    (hF : Tendsto (fun n => ∫ z, far (F n) (F n) z ∂μ) atTop (𝓝 (∫ z, far u u z ∂μ)))
    (hS : Tendsto S atTop (𝓝 (H u).toReal))
    (hH : ∀ n, (H (F n)).toReal ≤ S n)
    (hb : 0 < A u) (ha : a < value κ t u) :
    ∀ᶠ n in atTop, 0 < A (F n) ∧ a < value κ t (F n) := by
  let j := fun n => κ * A (F n) - S n/(2*σ) + (∫ z, far (F n) (F n) z ∂μ)/σ
  have hj : Tendsto j atTop (𝓝 (J κ u)) := by
    rw [J,← far_eq hu]
    exact ((hA.const_mul κ).sub (hS.div_const _)).add (hF.div_const _)
  have hp : Tendsto (fun n => score t (j n) (A (F n)) (Ent (F n)) (M (F n)))
      atTop (𝓝 (value κ t u)) :=
    ((hj.div hA hb.ne').sub (((hA.log hb.ne').sub
      ((hE.const_mul 2).div hA hb.ne')).div_const 3)).sub
      (((hM.div hA hb.ne').sub ((hE.div hA hb.ne').pow 2)).const_mul (t/2))
  filter_upwards [hA.eventually_const_lt hb,hp.eventually_const_lt ha] with n hn hv
  refine ⟨hn,hv.trans_le ?_⟩
  unfold value score
  refine sub_le_sub ?_ le_rfl
  refine sub_le_sub ?_ le_rfl
  apply div_le_div_of_nonneg_right _ hn.le
  rw [J,← far_eq (hf n)]
  exact add_le_add (sub_le_sub le_rfl
    (div_le_div_of_nonneg_right (hH n) (by unfold σ; positivity))) le_rfl


theorem normalize_dilation (κ t : ℝ) {f : X → ℝ} (hf : TF086transfer.Espace f)
    (hn : ∀ᵐ x ∂volume, 0 ≤ f x) (hm : Integrable (fun x => mom (f x)) volume)
    (hb : 0 < A f) :
    ∃ g : X → ℝ, valid g ∧ (∃ b L : ℝ, 0 < b ∧ 0 < L ∧ g = dilation b L f) ∧
    J κ g - t*M g/2 = J κ f / A f - (Real.log (A f) - 2*Ent f / A f)/3 -
      (t/2) * (M f/A f - (Ent f/A f)^2) := by
  let a := Real.exp (-(Ent f / A f))
  let L := Real.exp ((Real.log (A f) - 2*Ent f / A f)/3)
  have ha : 0 < a := Real.exp_pos _
  have hl : 0 < L := Real.exp_pos _
  have ha' : Real.log a = -(Ent f / A f) := Real.log_exp _
  have hl' : Real.log L = (Real.log (A f) - 2*Ent f/A f)/3 := Real.log_exp _
  have he : L^3 = a^2*A f := by
    apply Real.log_injOn_pos (show 0 < L^3 by positivity) (show 0 < a^2*A f by positivity)
    change Real.log (L ^ 3) = Real.log (a^2*A f)
    rw [Real.log_pow, Real.log_mul (pow_pos ha 2).ne' hb.ne',Real.log_pow,ha',hl']
    push_cast
    ring
  have hx : a^2/L^3 = (A f)⁻¹ := by rw [he]; field_simp
  have hmap := (volume : Measure X).quasiMeasurePreserving_smul hl.ne'
  have hmeas : AEMeasurable (dilation a L f) volume :=
    (hf.1.aemeasurable.comp_quasiMeasurePreserving hmap).const_mul a
  have hnon : ∀ᵐ x ∂volume, 0 ≤ dilation a L f x := by
    filter_upwards [hmap.ae hn] with x h using mul_nonneg ha.le h
  obtain ⟨hH,hJ⟩ := J_exact hf hl a κ
  obtain ⟨hE,hi,hM⟩ := moment_formulas hf.1 hm hl ha
  rw [hx,ha'] at hE hM
  rw [hx,hl'] at hJ
  refine ⟨dilation a L f,⟨hmeas,hnon,hH,weighted_dil hf hl a,?_,?_,hi⟩,⟨a,L,ha,hl,rfl⟩,?_⟩
  · rw [A_dil hl,hx,inv_mul_cancel₀ hb.ne']
  · rw [hE]; field_simp; ring
  · rw [hJ,hM]
    field_simp
    ring

theorem bounded_moments {C R : ℝ} {u : X → ℝ} {F : ℕ → X → ℝ}
    (hcont : ∀ i, Continuous (F i))
    (hc : ∀ i x, 0 ≤ F i x ∧ F i x ≤ C) (hs' : ∀ i x, R < ‖x‖ → F i x = 0)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun i => F i x) atTop (𝓝 (u x))) :
    Tendsto (fun i => A (F i)) atTop (𝓝 (A u)) ∧
    Tendsto (fun i => Ent (F i)) atTop (𝓝 (Ent u)) ∧
    Tendsto (fun i => M (F i)) atTop (𝓝 (M u)) := by
  refine ⟨?_,?_,?_⟩
  · exact compact_integrals (u := u) (F := F) (C := C) (R := R) hcont hc hs' hl
      (V := fun z : ℝ => z^2) (by fun_prop) (by norm_num)
  · exact compact_integrals (u := u) (F := F) (C := C) (R := R) hcont hc hs' hl
      (V := ent) ent_cont (by simp [ent])
  · exact compact_integrals (u := u) (F := F) (C := C) (R := R) hcont hc hs' hl
      (V := mom) (Real.continuous_mul_log.pow 2) (by simp [mom])

theorem smooth_above {κ t a C R : ℝ} {u : X → ℝ} (hu : Espace u)
    (hn : ∀ x, 0 ≤ u x ∧ u x ≤ C) (hs : ∀ x, R < ‖x‖ → u x = 0)
    (hb : 0 < A u) (hv : a < value κ t u) :
    ∃ v : X → ℝ, (∀ k : ℕ, ContDiff ℝ k v) ∧ HasCompactSupport v ∧
      (∀ x, 0 ≤ v x) ∧ (∀ x, R + 1 < ‖x‖ → v x = 0) ∧ 0 < A v ∧ a < value κ t v := by
  obtain ⟨F,hF,hl⟩ := smooth_seq hu hn hs
  have hcont (i : ℕ) := ((hF i).1 0).continuous
  have hc (i : ℕ) := (hF i).2.2.1
  have hs' (i : ℕ) := (hF i).2.2.2.1
  have he (i : ℕ) := smooth_space (hF i).1 (hF i).2.1
  obtain ⟨hA,hE,hM⟩ := bounded_moments (C := C) (R := R+1) (u := u) (F := F) hcont hc hs' hl
  have hF' := compact_far (C := C) (R := R+1) (u := u) (F := F) hcont hc hs' hl
  obtain ⟨i,hi,hi'⟩ := (eventually_above (κ := κ) (t := t) (a := a) (u := u) (F := F)
    (S := fun _ => (H u).toReal) hu he hA hE hM hF' tendsto_const_nhds
    (fun j => (hF j).2.2.2.2) hb hv).exists
  exact ⟨F i,(hF i).1,(hF i).2.1,fun x => (hc i x).1,hs' i,hi,hi'⟩

theorem smooth_norm {κ t a R : ℝ} {v : X → ℝ}
    (hd : ∀ k : ℕ, ContDiff ℝ k v) (hc : HasCompactSupport v)
    (hn : ∀ x, 0 ≤ v x) (hs : ∀ x, R < ‖x‖ → v x = 0)
    (hi : 0 < A v) (hv : a < value κ t v) :
    ∃ h : X → ℝ, valid h ∧ (∀ k : ℕ, ContDiff ℝ k h) ∧ HasCompactSupport h ∧
      (∀ x, 0 ≤ h x) ∧ a < J κ h - t*M h/2 := by
  have hm : Integrable (fun x => mom (v x)) volume := (Smooth082.smooth_test hd hc).2.2.2
  obtain ⟨g,hg,⟨b,L,hb,hL,rfl⟩,hg'⟩ := normalize_dilation κ t (smooth_space hd hc)
    (.of_forall hn) hm hi
  refine ⟨dilation b L v,hg,?_,?_,fun x => mul_nonneg hb.le (hn (L • x)),?_⟩
  · intro k
    have hs' : ContDiff ℝ k (fun x : X => L • x) := by fun_prop
    exact contDiff_const.mul ((hd k).comp hs')
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) (R/L))
    intro x hx
    refine mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx ?_)
    have hh : R < ‖L • x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hL,mul_comm]
      exact (div_lt_iff₀ hL).mp h
    rw [dilation,hs _ hh,mul_zero]
  · rw [hg']
    exact hv

theorem approximate {κ t a : ℝ} {f : X → ℝ} (hf : valid f)
    (ha : a < J κ f - t*M f/2) :
    ∃ h : X → ℝ, valid h ∧ (∀ k : ℕ, ContDiff ℝ k h) ∧ HasCompactSupport h ∧
      (∀ x, 0 ≤ h x) ∧ a < J κ h - t*M h/2 := by
  have hfA : 0 < A f := by rw [hf.2.2.2.2.1]; exact zero_lt_one
  have hva : a < value κ t f := (value_valid hf κ t).symm ▸ ha
  obtain ⟨n,hb,hv⟩ := (eventually_above (κ := κ) (t := t) (a := a)
    (F := cut f) (S := fun i => (H (cut f i)).toReal) ((adm_iff _).mpr hf).1 (cut_space hf)
    (cut_A hf) (cut_Ent hf) (cut_M hf).2 (cut_far hf) (cut_H hf)
    (fun _ => le_rfl) hfA hva).exists
  obtain ⟨v,hd,hc,hn,hs,hi,h⟩ := smooth_above (cut_space hf n) (cut_bounded f n)
    (cut_supp f n) hb hv
  exact smooth_norm hd hc hn hs hi h

end TF082.Approx
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

theorem centered_existence (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ f : X → ℝ, valid f ∧ centered f ∧
      ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2 := by
  apply (centered_existence_iff κ ht).mpr
  intro g hg a ha
  obtain ⟨h,hh,hd,hc,hn,hv⟩ := Approx.approximate hg ha
  obtain ⟨v,hv',hr,hi⟩ := Polar.radial_dominates hh (hd 1) hc hn κ t
  exact ⟨v,hv',hr,hv.trans_le hi⟩

end TF082
end


theorem TF082.variational_branch : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3);
    let σ := 4*Real.pi;
    let ψ := fun x : ℝ => deriv Real.Gamma x / Real.Gamma x;
    let κ := -(ψ (3/2)+ψ 1)/2-Real.log 2;
    let W := fun x : X => 1+Real.log (2+‖x‖);
    let H := fun (f : X → ℝ) => ∫⁻ z : X, if 0<‖z‖ ∧ ‖z‖<1 then
      ENNReal.ofReal (‖z‖^(-(3:ℝ))*(∫ x : X, (f (x+z)-f x)^2)) else 0;
    let area := fun (f : X → ℝ) => ∫ x : X, (f x)^2;
    let Ent := fun (f : X → ℝ) => ∫ x : X, (f x)^2*Real.log (f x);
    let M := fun (f : X → ℝ) => ∫ x : X, (f x*Real.log (f x))^2;
    let J := fun (f : X → ℝ) => κ*area f-(H f).toReal/(2*σ) +
      (∫ z : X, if 1 < ‖z‖ then ‖z‖^(-(3:ℝ))*(∫ x : X, f x*f (x+z)) else 0)/σ;
    let A := fun (f : X → ℝ) => AEMeasurable f MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      H f≠⊤ ∧ MeasureTheory.Integrable (fun x => W x*(f x)^2) MeasureTheory.volume ∧ area f=1 ∧ Ent f=0 ∧
      MeasureTheory.Integrable (fun x => (f x*Real.log (f x))^2) MeasureTheory.volume;
    let F := fun (s : ℝ) (f : X → ℝ) => J f-s*M f/2;
    let S := fun (s : ℝ) => sSup {a : ℝ | ∃ f, A f ∧ a=F s f};
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let G := fun (s : ℝ) (f : X → ℝ) => A f ∧ centered f ∧ (∀ g, A g → F s g ≤ F s f);
    ∀ t : ℝ, 0 < t → (∃ f, G t f) ∧
      (∀ f, A f → (∀ g, A g → F t g ≤ F t f) → ∀ b : ℝ, 0 < b → ¬(∀ᵐ x ∂MeasureTheory.volume, b < ‖x‖ → f x=0)) ∧
      (∀ f, G t f → (∀ b : ℝ, 0 < b → ∃ d : ℝ, 0 < d ∧ ∀ᵐ x ∂MeasureTheory.volume, ‖x‖ ≤ b → d ≤ f x) ∧
        ∀ h : X → ℝ, (∀ k : ℕ, ContDiff ℝ k h) → HasCompactSupport h →
          (J (fun x => f x+h x)-J (fun x => f x-h x))/4 =
          ∫ x : X, f x*h x*(S t-(2/3)*Real.log (f x)+t/2*((Real.log (f x))^2+Real.log (f x))))) := by
  intro X σ ψ κ W H area Ent M J A F S centered G t ht
  exact ⟨TF082.centered_existence κ ht,TF082.tail_floor_euler t ht⟩
