import Conjectures.Tfc.Tf000.HalfspacePolarization
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# The exact two-point self-interaction algebra and a.e. orientation criterion

Claim TfcTf000-F029. Burchard--Hajaiej Lemma 6.3, specialized to two equal
functions, and Burchard's Theorem 2.10 proof. The literal quartet coefficients
are kSame and kCross. The strict gain has coefficient kSame - kCross;
the reversed graph labels on the pinned paper's p. 15 are not imported.

No integral equality, reflection orientation, or radiality is assumed for a
ground state here. The scalar equality criterion is proved, and a separately
proved product-a.e. sign criterion prepares its genuine integral consumer.
Root owns promotion and machine checking.
-/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TfcTf000.PolarizationAlgebra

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

theorem sortedQuartet_gt_of_opposite {kSame kCross a b c d : ℝ}
    (hk : kCross < kSame) (hopp : (a - b) * (c - d) < 0) :
    quartet kSame kCross a b c d < sortedQuartet kSame kCross a b c d := by
  apply sub_pos.mp
  rw [sortedQuartet_gain]
  apply mul_pos (div_pos (sub_pos.mpr hk) (by norm_num))
  have hnonneg : 0 ≤ |a - b| * |c - d| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith

theorem sortedQuartet_eq_iff_orientation {kSame kCross a b c d : ℝ}
    (hk : kCross < kSame) :
    sortedQuartet kSame kCross a b c d = quartet kSame kCross a b c d ↔
      0 ≤ (a - b) * (c - d) := by
  rw [← sub_eq_zero, sortedQuartet_gain]
  have hc : (kSame - kCross) / 2 ≠ 0 :=
    (div_pos (sub_pos.mpr hk) (by norm_num)).ne'
  rw [mul_eq_zero, or_iff_right hc, sub_eq_zero]
  constructor
  · intro h
    rw [← h]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  · intro h
    rw [← abs_mul, abs_of_nonneg h]

/-- On the genuine interior halfspace the literal Gamma-Riesz coefficients
are strictly ordered away from the diagonal. The chosen zero representative
at the origin is not silently treated as a singular infinite kernel value. -/
theorem riesz_cross_lt_same {params : Parameters} (hp : params.IsAdmissible)
    {n : Space params.N} (hn : ‖n‖ = 1) {t : ℝ} {x y : Space params.N}
    (hx : x ∈ HalfspacePolarization.side n t)
    (hy : y ∈ HalfspacePolarization.side n t) (hxy : x ≠ y) :
    rieszKernel params.N params.alpha (x - HalfspacePolarization.reflection n t y) <
      rieszKernel params.N params.alpha (x - y) := by
  have hnorm := HalfspacePolarization.same_side_distance_lt_cross hn hx hy
  have hsame : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hsamepos : 0 < ‖x - y‖ := norm_pos_iff.mpr hsame
  have hcross : x - HalfspacePolarization.reflection n t y ≠ 0 :=
    norm_pos_iff.mp (lt_trans hsamepos hnorm)
  rw [rieszKernel_eq_of_ne_zero _ _ hcross, rieszKernel_eq_of_ne_zero _ _ hsame]
  apply mul_lt_mul_of_pos_left _ (rieszConstant_pos hp.alpha_pos hp.alpha_lt_N)
  exact Real.rpow_lt_rpow_of_neg hsamepos hnorm (sub_neg.mpr hp.alpha_lt_N)

/-- Product-a.e. coherent signs force a single a.e. orientation on the whole
specified side. No first moment, center, finite side measure, or pointwise
choice of representatives is required. -/
theorem oneSidedSign_of_pairwise_nonneg {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [SFinite mu] (side : Set X) (h : X → ℝ)
    (hpair : ∀ᵐ z ∂mu.prod mu, z.1 ∈ side → z.2 ∈ side → 0 ≤ h z.1 * h z.2) :
    (∀ᵐ x ∂mu, x ∈ side → 0 ≤ h x) ∨
      (∀ᵐ x ∂mu, x ∈ side → h x ≤ 0) := by
  have hfub : ∀ᵐ x ∂mu, ∀ᵐ y ∂mu,
      x ∈ side → y ∈ side → 0 ≤ h x * h y :=
    MeasureTheory.Measure.ae_ae_of_ae_prod hpair
  by_cases hpos : ∀ᵐ x ∂mu, x ∈ side → 0 ≤ h x
  · exact Or.inl hpos
  · right
    have hex : ∃ x, x ∈ side ∧ h x < 0 ∧
        (∀ᵐ y ∂mu, x ∈ side → y ∈ side → 0 ≤ h x * h y) := by
      by_contra! hnone
      apply hpos
      filter_upwards [hfub] with x hx
      intro hside
      by_contra! hneg
      apply hnone x hside hneg
      filter_upwards [hx] with y hy
      rintro ⟨hxs, hys, hbad⟩
      exact hbad.not_ge (hy hxs hys)
    obtain ⟨x, hside, hneg, hrow⟩ := hex
    filter_upwards [hrow] with y hy
    intro hyside
    by_contra! hypos
    exact (mul_neg_of_neg_of_pos hneg hypos).not_ge (hy hside hyside)

end TfcTf000.PolarizationAlgebra
