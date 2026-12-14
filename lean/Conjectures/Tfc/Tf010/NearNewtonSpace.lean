import Conjectures.Tfc.Tf000.Definitions
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.ContinuousMap.Bounded.Normed

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The literal real weighted radial Banach space

F043 / TF008, weighted-map Section 1. Elements are stored in weighted
coordinates in the closed radial subspace of bounded continuous functions.
`physical sigma V` is the original unweighted physical function. The proved
exhaustive correspondence and weighted supremum identity make this an actual
realization of X_sigma, rather than a new function class or a completeness
premise. No Riesz-map estimate or compactness is asserted here.
-/

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.NearNewtonSpace

/-- Radiality means equality at every pair with equal Euclidean norms. -/
def radialSubmodule (N : ℕ) : Submodule ℝ (Space N →ᵇ ℝ) :=
  Submodule.ofLinearComb {V | ∀ x y : Space N, ‖x‖ = ‖y‖ → V x = V y}
    ⟨0, by intro x y hxy; rfl⟩ (by
      intro V hV W hW a b x y hxy
      change a * V x + b * W x = a * V y + b * W y
      rw [hV x y hxy, hW x y hxy])

/-- Each radial equality is a closed condition in the uniform norm. -/
theorem radialSubmodule_isClosed (N : ℕ) :
    IsClosed (radialSubmodule N : Set (Space N →ᵇ ℝ)) := by
  have heq : (radialSubmodule N : Set (Space N →ᵇ ℝ)) =
      ⋂ x : Space N, ⋂ y : Space N, ⋂ (_h : ‖x‖ = ‖y‖), {V | V x = V y} := by
    ext V
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rfl
  rw [heq]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq (continuous_eval_const x) (continuous_eval_const y)

/-- Closedness is proved, so the inherited real normed space is complete. -/
def radialClosedSubmodule (N : ℕ) : ClosedSubmodule ℝ (Space N →ᵇ ℝ) where
  toSubmodule := radialSubmodule N
  isClosed' := radialSubmodule_isClosed N

/-- Weighted-coordinate realization of X_sigma. The physical interpretation
below carries sigma; the coordinate space is the same closed radial space. -/
abbrev WeightedRadial (N : ℕ) (_sigma : ℝ) : Type := radialClosedSubmodule N

instance weightedRadial_normedAddCommGroup (N : ℕ) (sigma : ℝ) :
    NormedAddCommGroup (WeightedRadial N sigma) :=
  Submodule.normedAddCommGroup (radialClosedSubmodule N).toSubmodule

instance weightedRadial_normedSpace (N : ℕ) (sigma : ℝ) :
    NormedSpace ℝ (WeightedRadial N sigma) :=
  Submodule.normedSpace (radialClosedSubmodule N).toSubmodule

instance weightedRadial_complete (N : ℕ) (sigma : ℝ) :
    CompleteSpace (WeightedRadial N sigma) := by
  unfold WeightedRadial
  infer_instance

/-- The exact positive source weight. No restriction on sigma is needed for
this representation; the original strict sigma interval is paid later. -/
def weight {N : ℕ} (sigma : ℝ) (x : Space N) : ℝ := (1 + ‖x‖) ^ sigma

theorem weight_pos {N : ℕ} (sigma : ℝ) (x : Space N) : 0 < weight sigma x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem weight_continuous {N : ℕ} (sigma : ℝ) :
    Continuous (weight (N := N) sigma) := by
  exact (continuous_const.add continuous_norm).rpow_const (fun x =>
    Or.inl (show (1 : ℝ) + ‖x‖ ≠ 0 from (by positivity)))

/-- Decode the actual original physical function from weighted coordinates. -/
def physical {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma) : Profile N :=
  fun x => (V : Space N →ᵇ ℝ) x / weight sigma x

theorem physical_continuous {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma) :
    Continuous (physical sigma V) :=
  (V : Space N →ᵇ ℝ).continuous.div (weight_continuous sigma)
    (fun x => (weight_pos sigma x).ne')

theorem physical_radial {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    {x y : Space N} (hxy : ‖x‖ = ‖y‖) : physical sigma V x = physical sigma V y := by
  have hV : (V : Space N →ᵇ ℝ) x = (V : Space N →ᵇ ℝ) y := V.property x y hxy
  simp only [physical, weight, hxy, hV]

theorem weight_mul_physical {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    (x : Space N) : weight sigma x * physical sigma V x = (V : Space N →ᵇ ℝ) x := by
  dsimp only [physical]
  rw [mul_comm (weight sigma x), div_mul_cancel₀ _ (weight_pos sigma x).ne']

theorem weight_mul_abs_physical {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    (x : Space N) : weight sigma x * |physical sigma V x| = |(V : Space N →ᵇ ℝ) x| := by
  simpa only [abs_mul, abs_of_pos (weight_pos sigma x)] using
    congrArg abs (weight_mul_physical sigma V x)

theorem physical_injective {N : ℕ} (sigma : ℝ) :
    Function.Injective (physical (N := N) sigma) := by
  intro V W hVW
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  rw [← weight_mul_physical sigma V x, ← weight_mul_physical sigma W x, congrFun hVW x]

/-- The inherited coordinate norm is exactly the original weighted supremum. -/
theorem norm_eq_weighted_iSup {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma) :
    ‖V‖ = ⨆ x : Space N, weight sigma x * |physical sigma V x| := by
  change ‖(V : Space N →ᵇ ℝ)‖ = _
  rw [BoundedContinuousFunction.norm_eq_iSup_norm]
  congr 1
  funext x
  rw [Real.norm_eq_abs, weight_mul_abs_physical]

theorem weighted_abs_le_norm {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    (x : Space N) : weight sigma x * |physical sigma V x| ≤ ‖V‖ := by
  rw [weight_mul_abs_physical]
  exact (V : Space N →ᵇ ℝ).norm_coe_le_norm x

theorem norm_le_iff_weighted {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    {C : ℝ} (hC : 0 ≤ C) :
    ‖V‖ ≤ C ↔ ∀ x : Space N, weight sigma x * |physical sigma V x| ≤ C := by
  change ‖(V : Space N →ᵇ ℝ)‖ ≤ C ↔ _
  rw [BoundedContinuousFunction.norm_le hC]
  simp only [Real.norm_eq_abs, weight_mul_abs_physical]

/-- The literal continuous radial finite-weight input class. -/
def PhysicalClass {N : ℕ} (sigma : ℝ) (f : Profile N) : Prop :=
  Continuous f ∧ (∀ x y : Space N, ‖x‖ = ‖y‖ → f x = f y) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space N, weight sigma x * |f x| ≤ C

/-- Every source physical function is represented; no closure/approximability
or differentiability requirement is added to it. -/
def ofPhysical {N : ℕ} (sigma : ℝ) (f : Profile N)
    (hf : Continuous f) (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → f x = f y)
    (C : ℝ) (hC : ∀ x : Space N, weight sigma x * |f x| ≤ C) : WeightedRadial N sigma :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x => weight sigma x * f x)
    ((weight_continuous sigma).mul hf) C (fun x => by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos sigma x)] using hC x),
    by
      intro x y hxy
      change weight sigma x * f x = weight sigma y * f y
      simp only [weight, hxy, hr x y hxy]⟩

theorem physical_ofPhysical {N : ℕ} (sigma : ℝ) (f : Profile N)
    (hf : Continuous f) (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → f x = f y)
    (C : ℝ) (hC : ∀ x : Space N, weight sigma x * |f x| ≤ C) :
    physical sigma (ofPhysical sigma f hf hr C hC) = f := by
  funext x
  change weight sigma x * f x / weight sigma x = f x
  rw [mul_div_cancel_left₀ _ (weight_pos sigma x).ne']

theorem exists_physical_iff {N : ℕ} (sigma : ℝ) (f : Profile N) :
    (∃ V : WeightedRadial N sigma, physical sigma V = f) ↔ PhysicalClass sigma f := by
  constructor
  · rintro ⟨V, rfl⟩
    exact ⟨physical_continuous sigma V, fun x y hxy => physical_radial sigma V hxy,
      ‖V‖, norm_nonneg V, weighted_abs_le_norm sigma V⟩
  · rintro ⟨hf, hr, C, hC0, hC⟩
    exact ⟨ofPhysical sigma f hf hr C hC, physical_ofPhysical sigma f hf hr C hC⟩

/-- The usual source decay bound follows from the actual Banach norm. -/
theorem physical_abs_le_rpow {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    (x : Space N) : |physical sigma V x| ≤ ‖V‖ * (1 + ‖x‖) ^ (-sigma) := by
  have hx := div_le_div_of_nonneg_right ((V : Space N →ᵇ ℝ).norm_coe_le_norm x)
    (weight_pos sigma x).le
  change |(V : Space N →ᵇ ℝ) x / weight sigma x| ≤
    ‖(V : Space N →ᵇ ℝ)‖ * (1 + ‖x‖) ^ (-sigma)
  calc
    _ = |(V : Space N →ᵇ ℝ) x| / weight sigma x := by
      rw [abs_div, abs_of_pos (weight_pos sigma x)]
    _ ≤ ‖(V : Space N →ᵇ ℝ)‖ / weight sigma x := by
      simpa only [Real.norm_eq_abs] using hx
    _ = _ := by
      rw [weight, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖), div_eq_mul_inv]

@[simp] theorem physical_zero {N : ℕ} (sigma : ℝ) :
    physical (N := N) sigma (0 : WeightedRadial N sigma) = 0 := by
  funext x
  change 0 / weight sigma x = 0
  exact zero_div _

@[simp] theorem physical_add {N : ℕ} (sigma : ℝ) (V W : WeightedRadial N sigma) :
    physical sigma (V + W) = physical sigma V + physical sigma W := by
  funext x
  change ((V : Space N →ᵇ ℝ) x + (W : Space N →ᵇ ℝ) x) / weight sigma x = _
  exact add_div _ _ _

@[simp] theorem physical_smul {N : ℕ} (sigma : ℝ) (c : ℝ) (V : WeightedRadial N sigma) :
    physical sigma (c • V) = c • physical sigma V := by
  funext x
  change (c * (V : Space N →ᵇ ℝ) x) / weight sigma x = c * _
  exact mul_div_assoc _ _ _

end TfcTf000.NearNewtonSpace
