import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIJacobiReciprocity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPsiMod
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIBoxModel

/-!
# Continuous 2D Box Density and Exact Integral Factorization (Theorem 1)

Provides the continuous box density `boxDensityF` and exact 2D Lebesgue change-of-variables
factorization (`boxDensityF_integral_sub_pairInteriorSum_le`) via `Measure.addHaar_preimage_linearMap`
and the `≤ 16 * H` real boundary rectangle bound `card_rectBoundary_le`.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section BoxDensityDefs

/-- Real part of `w * z` for `w : GaussianInt` and `z : ℝ × ℝ`. -/
def reProdR (w : GaussianInt) (z : ℝ × ℝ) : ℝ :=
  (w.re : ℝ) * z.1 - (w.im : ℝ) * z.2

/-- Imaginary part of `w * z` for `w : GaussianInt` and `z : ℝ × ℝ`. -/
def imProdR (w : GaussianInt) (z : ℝ × ℝ) : ℝ :=
  (w.re : ℝ) * z.2 + (w.im : ℝ) * z.1

/-- Squared-interval length `subRight(j)^2 - subLeft(j)^2` of the `j`-th `b`-subinterval. -/
noncomputable def subSqLen (X H j : ℕ) : ℝ :=
  ((subRight X H j : ℝ) ^ 2) - ((subLeft X H j : ℝ) ^ 2)

/-- Continuous 2D box density matching `gaussPosWeight X z₀ w z`. -/
noncomputable def boxDensityF (X z₀ H : ℕ) (w : GaussianInt) (z : ℝ × ℝ) : ℝ :=
  if (2 : ℝ) ≤ reProdR w z ∧ reProdR w z ≤ (2 * (boxK X : ℝ)) then
    ∑ j ∈ Finset.range H,
      if ((subLeft X H j : ℝ) ^ 2 < imProdR w z ∧ imProdR w z ≤ (subRight X H j : ℝ) ^ 2) then
        ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j
      else 0
  else 0

/-- Unit-coordinate continuous box density (`w = 1`). -/
noncomputable def boxDensityUnit (X z₀ H : ℕ) (u : ℝ × ℝ) : ℝ :=
  if (2 : ℝ) ≤ u.1 ∧ u.1 ≤ (2 * (boxK X : ℝ)) then
    ∑ j ∈ Finset.range H,
      if ((subLeft X H j : ℝ) ^ 2 < u.2 ∧ u.2 ≤ (subRight X H j : ℝ) ^ 2) then
        ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j
      else 0
  else 0

/-- Interior sub-box area sum matching `canonicalPairMainTerm`. -/
noncomputable def pairInteriorSum (X z₀ H : ℕ) (w₁ w₂ : GaussianInt) : ℝ :=
  ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
    if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
      ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ)
    else 0

lemma reProdR_intCast (w z : GaussianInt) :
    reProdR w ((z.re : ℝ), (z.im : ℝ)) = ((w * z).re : ℝ) := by
  unfold reProdR; rw [gmul_re]; push_cast; ring

lemma imProdR_intCast (w z : GaussianInt) :
    imProdR w ((z.re : ℝ), (z.im : ℝ)) = ((w * z).im : ℝ) := by
  unfold imProdR; rw [gmul_im]; push_cast; ring

lemma reProdR_sq_add_imProdR_sq (w : GaussianInt) (z : ℝ × ℝ) :
    (reProdR w z) ^ 2 + (imProdR w z) ^ 2 = (w.norm : ℝ) * (z.1 ^ 2 + z.2 ^ 2) := by
  unfold reProdR imProdR; rw [gnorm_eq]; push_cast; ring

lemma boxDensityF_eq_unit (X z₀ H : ℕ) (w : GaussianInt) (z : ℝ × ℝ) :
    boxDensityF X z₀ H w z = boxDensityUnit X z₀ H (reProdR w z, imProdR w z) := rfl

lemma subSqLen_nonneg (X H j : ℕ) : 0 ≤ subSqLen X H j := by
  unfold subSqLen
  have hle : (subLeft X H j : ℝ) ≤ (subRight X H j : ℝ) := by exact_mod_cast subLeft_le_subRight X H j
  nlinarith [Nat.cast_nonneg (α := ℝ) (subLeft X H j)]

lemma subSqLen_pos_of_lt {X H j : ℕ} (hlt : subLeft X H j < subRight X H j) :
    0 < subSqLen X H j := by
  unfold subSqLen
  have hlt' : (subLeft X H j : ℝ) < (subRight X H j : ℝ) := by exact_mod_cast hlt
  nlinarith [Nat.cast_nonneg (α := ℝ) (subLeft X H j)]

lemma subLeft_lt_subRight_of_hH4 {X H j : ℕ} (hH : 1 ≤ H)
    (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1)) :
    subLeft X H j + 4 ≤ subRight X H j := by
  unfold subLeft subRight
  set L := boxP2 X - (boxP1 X - 1)
  have hmul : (j * L / H + 4) * H ≤ (j + 1) * L := by
    have ha : j * L / H * H ≤ j * L := Nat.div_mul_le_self _ _
    calc (j * L / H + 4) * H = j * L / H * H + 4 * H := by ring
      _ ≤ j * L + L := Nat.add_le_add ha hH4
      _ = (j + 1) * L := by ring
  have hdiv : j * L / H + 4 ≤ (j + 1) * L / H :=
    (Nat.le_div_iff_mul_le (by omega : 0 < H)).mpr hmul
  omega

lemma subSqLen_pos {X H j : ℕ} (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1)) :
    0 < subSqLen X H j :=
  subSqLen_pos_of_lt (by have := subLeft_lt_subRight_of_hH4 (j := j) hH hH4; omega)

lemma boxDensityF_nonneg (X z₀ H : ℕ) (w : GaussianInt) (z : ℝ × ℝ) :
    0 ≤ boxDensityF X z₀ H w z := by
  unfold boxDensityF
  split_ifs
  · exact Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact div_nonneg (Nat.cast_nonneg _) (subSqLen_nonneg X H j)
      · exact le_rfl
  · exact le_rfl

lemma card_subRoughs_le_sub_endpoints (X z₀ H j : ℕ) :
    (subRoughs X z₀ H j).card ≤ subRight X H j - subLeft X H j := by
  have hsub : subRoughs X z₀ H j ⊆ Finset.Icc (subLeft X H j + 1) (subRight X H j) := fun b hb => by
    rw [subRoughs, mem_roughInterval_iff] at hb; exact Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩
  calc (subRoughs X z₀ H j).card
      ≤ (Finset.Icc (subLeft X H j + 1) (subRight X H j)).card := Finset.card_le_card hsub
    _ = subRight X H j - subLeft X H j := by rw [Nat.card_Icc]; omega

lemma subCoeff_le_inv_boxP1 {X z₀ H j : ℕ} (hX : 100000 ≤ X)
    (hlt : subLeft X H j < subRight X H j) :
    ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j ≤ 1 / (boxP1 X : ℝ) := by
  have hP1 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hL_ge : boxP1 X ≤ subLeft X H j + 1 := boxP1_le_subLeft_add_one hX
  have hR_ge : boxP1 X ≤ subRight X H j := by omega
  have hcard : ((subRoughs X z₀ H j).card : ℝ) ≤ (subRight X H j : ℝ) - (subLeft X H j : ℝ) := by
    have h2 : ((subRight X H j - subLeft X H j : ℕ) : ℝ) = (subRight X H j : ℝ) - (subLeft X H j : ℝ) :=
      Nat.cast_sub hlt.le
    rw [← h2]; exact_mod_cast card_subRoughs_le_sub_endpoints X z₀ H j
  have hdiff_pos : (0 : ℝ) < (subRight X H j : ℝ) - (subLeft X H j : ℝ) := by
    have : (subLeft X H j : ℝ) < (subRight X H j : ℝ) := by exact_mod_cast hlt
    linarith
  have hP1_pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have hsum_ge : (boxP1 X : ℝ) ≤ (subRight X H j : ℝ) + (subLeft X H j : ℝ) := by
    have : (boxP1 X : ℝ) ≤ (subRight X H j : ℝ) := by exact_mod_cast hR_ge
    linarith [Nat.cast_nonneg (α := ℝ) (subLeft X H j)]
  have hsq : subSqLen X H j =
      ((subRight X H j : ℝ) - (subLeft X H j : ℝ)) * ((subRight X H j : ℝ) + (subLeft X H j : ℝ)) := by
    unfold subSqLen; ring
  rw [hsq, div_le_div_iff₀ (mul_pos hdiff_pos (lt_of_lt_of_le hP1_pos hsum_ge)) hP1_pos]
  nlinarith

lemma subIntervalSq_disjoint {X H j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) {v : ℝ}
    (h1 : (subLeft X H j₁ : ℝ) ^ 2 < v ∧ v ≤ (subRight X H j₁ : ℝ) ^ 2)
    (h2 : (subLeft X H j₂ : ℝ) ^ 2 < v ∧ v ≤ (subRight X H j₂ : ℝ) ^ 2) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (subRight X H j₁ : ℝ) ≤ (subLeft X H j₂ : ℝ) := by
      exact_mod_cast (show subRight X H j₁ ≤ subLeft X H j₂ by rw [subRight_eq_subLeft_succ]; exact subLeft_mono hlt)
    nlinarith [Nat.cast_nonneg (α := ℝ) (subRight X H j₁)]
  · have hle : (subRight X H j₂ : ℝ) ≤ (subLeft X H j₁ : ℝ) := by
      exact_mod_cast (show subRight X H j₂ ≤ subLeft X H j₁ by rw [subRight_eq_subLeft_succ]; exact subLeft_mono hgt)
    nlinarith [Nat.cast_nonneg (α := ℝ) (subRight X H j₂)]

/-- Pointwise upper bound `boxDensityF X z₀ H w z ≤ 1 / boxP1 X`. -/
lemma boxDensityF_le {X z₀ H : ℕ} (hX : 100000 ≤ X) (w : GaussianInt) (z : ℝ × ℝ) :
    boxDensityF X z₀ H w z ≤ 1 / (boxP1 X : ℝ) := by
  have hP1 : 4 ≤ boxP1 X := (box_params_ge hX).1
  unfold boxDensityF
  split_ifs with hre
  · by_cases hex : ∃ j ∈ Finset.range H,
        (subLeft X H j : ℝ) ^ 2 < imProdR w z ∧ imProdR w z ≤ (subRight X H j : ℝ) ^ 2
    · rcases hex with ⟨j₀, hj₀, hcond⟩
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left hcond]
        have hlt : subLeft X H j₀ < subRight X H j₀ := by
          by_contra hge; push Not at hge
          have heq : subLeft X H j₀ = subRight X H j₀ := le_antisymm (subLeft_le_subRight X H j₀) hge
          rw [heq] at hcond; linarith [hcond.1, hcond.2]
        exact subCoeff_le_inv_boxP1 hX hlt
      · intro j _ hne; exact ite_eq_right fun h2 => subIntervalSq_disjoint hne h2 hcond
      · intro hnot; exact absurd hj₀ hnot
    · push Not at hex
      have h0 : (∑ j ∈ Finset.range H,
          if (subLeft X H j : ℝ) ^ 2 < imProdR w z ∧ imProdR w z ≤ (subRight X H j : ℝ) ^ 2 then
            ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => ite_eq_right fun ⟨h1, h2⟩ => absurd h2 (not_le.mpr (hex j hj h1))
      rw [h0]; positivity
  · positivity

/-- Support bound on `ℝ × ℝ`: if `boxDensityF X z₀ H w z ≠ 0` and `w ∈ primaryPrimitiveSet M`,
then `0 < z.1^2 + z.2^2 ≤ X / M`. -/
lemma boxDensityF_support_zBox {X z₀ H M : ℕ} {w : GaussianInt} {z : ℝ × ℝ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hw : w ∈ primaryPrimitiveSet M) (hne : boxDensityF X z₀ H w z ≠ 0) :
    0 < z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / (M : ℝ) := by
  have hpp := mem_primaryPrimitiveSet_iff.mp hw
  have hwn_ge : (M : ℝ) ≤ (w.norm : ℝ) := by exact_mod_cast hpp.1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hwn_pos : (0 : ℝ) < (w.norm : ℝ) := lt_of_lt_of_le hM_pos hwn_ge
  unfold boxDensityF at hne
  by_cases hre : (2 : ℝ) ≤ reProdR w z ∧ reProdR w z ≤ 2 * (boxK X : ℝ)
  · rw [ite_eq_left hre] at hne
    have hex : ∃ j ∈ Finset.range H,
        (subLeft X H j : ℝ) ^ 2 < imProdR w z ∧ imProdR w z ≤ (subRight X H j : ℝ) ^ 2 := by
      by_contra hall; push Not at hall
      exact hne (Finset.sum_eq_zero fun j hj => ite_eq_right fun ⟨h1, h2⟩ => absurd h2 (not_le.mpr (hall j hj h1)))
    rcases hex with ⟨j, hj, him1, him2⟩
    have hR_le : (subRight X H j : ℝ) ≤ (boxP2 X : ℝ) := by
      exact_mod_cast subRight_le_boxP2 hX hH (Finset.mem_range.mp hj)
    have him_nn : 0 ≤ imProdR w z := le_trans (sq_nonneg _) him1.le
    have him_le : imProdR w z ≤ (boxP2 X : ℝ) ^ 2 :=
      him2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2)
    have hbox_le : (2 * (boxK X : ℝ)) ^ 2 + ((boxP2 X : ℝ) ^ 2) ^ 2 ≤ (X : ℝ) := by
      have hcast : (((2 * boxK X) ^ 2 + (boxP2 X) ^ 4 : ℕ) : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast box_sum_le (X := X) (k := boxK X) (b := boxP2 X) le_rfl le_rfl
      push_cast at hcast; linarith
    have hnorm_eq := reProdR_sq_add_imProdR_sq w z
    have hre_sq : (reProdR w z) ^ 2 ≤ (2 * (boxK X : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith [hre.1]) hre.2 2
    have him_sq : (imProdR w z) ^ 2 ≤ ((boxP2 X : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ him_nn him_le 2
    have hprod_le : (w.norm : ℝ) * (z.1 ^ 2 + z.2 ^ 2) ≤ (X : ℝ) := by linarith
    have hprod_pos : (0 : ℝ) < (w.norm : ℝ) * (z.1 ^ 2 + z.2 ^ 2) := by
      have : (4 : ℝ) ≤ (reProdR w z) ^ 2 := by nlinarith [hre.1]
      nlinarith [sq_nonneg (imProdR w z)]
    refine ⟨by nlinarith, (le_div_iff₀ hM_pos).mpr (by nlinarith [show 0 ≤ z.1 ^ 2 + z.2 ^ 2 by positivity])⟩
  · rw [ite_eq_right hre] at hne; exact absurd rfl hne

/-- Discrete support containment: if `boxDensityF X z₀ H w (z.re, z.im) ≠ 0` and
`w ∈ primaryPrimitiveSet M`, then `z ∈ zBox X M`. -/
lemma boxDensityF_mem_zBox {X z₀ H M : ℕ} {w z : GaussianInt}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hw : w ∈ primaryPrimitiveSet M)
    (hne : boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) ≠ 0) :
    z ∈ zBox X M := by
  have hsup := boxDensityF_support_zBox hX hH hM hw hne
  dsimp only at hsup
  rw [mem_zBox_iff]
  have hzn_eq : (z.norm : ℝ) = (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 := by rw [gnorm_eq]; push_cast; ring
  have hzn_ge1 : (1 : ℤ) ≤ z.norm := by
    have : (0 : ℤ) < z.norm := by exact_mod_cast (by linarith [hsup.1] : (0 : ℝ) < (z.norm : ℝ))
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hmul_z : (M : ℤ) * z.norm ≤ (X : ℤ) := by
    have h1 := (le_div_iff₀ hM_pos).mp hsup.2
    rw [← hzn_eq] at h1
    exact_mod_cast (by linarith : (M : ℝ) * (z.norm : ℝ) ≤ (X : ℝ))
  have hzn_nat : z.norm.natAbs ≤ X / M := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < M)]
    have h1 : ((M * z.norm.natAbs : ℕ) : ℤ) ≤ (X : ℤ) := by
      rw [Nat.cast_mul, Int.natAbs_of_nonneg (by omega : 0 ≤ z.norm)]; exact hmul_z
    rw [mul_comm] at h1
    exact_mod_cast h1
  refine ⟨hzn_ge1, ?_⟩
  have : (z.norm.natAbs : ℤ) ≤ (X / M : ℤ) := by exact_mod_cast hzn_nat
  rwa [Int.natAbs_of_nonneg (by omega : 0 ≤ z.norm)] at this

end BoxDensityDefs

section ExactIntegral

/-- Real scaled-range predicate corresponding to `inScaledRange`. -/
def inScaledRangeR (lo hi Δ val : ℝ) : Prop :=
  if 0 < Δ then lo * Δ ≤ val ∧ val ≤ hi * Δ else hi * Δ ≤ val ∧ val ≤ lo * Δ

/-- Real box condition `inKBoxR X w₁ w₂ u₁ u₂` corresponding to `inKBox`. -/
def inKBoxR (X : ℕ) (w₁ w₂ : GaussianInt) (u₁ u₂ : ℝ) : Prop :=
  inScaledRangeR 2 (2 * (boxK X : ℝ)) (detIm w₁ w₂ : ℝ)
    ((dotRe w₁ w₂ : ℝ) * u₁ - (w₁.norm : ℝ) * u₂) ∧
  inScaledRangeR 2 (2 * (boxK X : ℝ)) (detIm w₁ w₂ : ℝ)
    ((w₂.norm : ℝ) * u₁ - (dotRe w₁ w₂ : ℝ) * u₂)

lemma inKBox_iff_inKBoxR (X : ℕ) (w₁ w₂ : GaussianInt) (b₁ b₂ : ℕ) :
    inKBox X w₁ w₂ b₁ b₂ ↔ inKBoxR X w₁ w₂ ((b₁ : ℝ) ^ 2) ((b₂ : ℝ) ^ 2) := by
  unfold inKBox inKBoxR inScaledRange inScaledRangeR
  have hpos_iff : (0 : ℤ) < detIm w₁ w₂ ↔ (0 : ℝ) < (detIm w₁ w₂ : ℝ) := by exact_mod_cast Iff.rfl
  by_cases h : (0 : ℤ) < detIm w₁ w₂
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (hpos_iff.mp h), ite_eq_left (hpos_iff.mp h)]
    constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;>
      exact ⟨⟨by exact_mod_cast a, by exact_mod_cast b⟩, ⟨by exact_mod_cast c, by exact_mod_cast d⟩⟩
  · have hR : ¬ ((0 : ℝ) < (detIm w₁ w₂ : ℝ)) := fun hr => h (hpos_iff.mpr hr)
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right hR, ite_eq_right hR]
    constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;>
      exact ⟨⟨by exact_mod_cast a, by exact_mod_cast b⟩, ⟨by exact_mod_cast c, by exact_mod_cast d⟩⟩

def isRectInterior (X H : ℕ) (w₁ w₂ : GaussianInt) (j₁ j₂ : ℕ) : Prop :=
  ∀ u₁ ∈ Set.Icc ((subLeft X H j₁ : ℝ) ^ 2) ((subRight X H j₁ : ℝ) ^ 2),
  ∀ u₂ ∈ Set.Icc ((subLeft X H j₂ : ℝ) ^ 2) ((subRight X H j₂ : ℝ) ^ 2), inKBoxR X w₁ w₂ u₁ u₂

def isRectExterior (X H : ℕ) (w₁ w₂ : GaussianInt) (j₁ j₂ : ℕ) : Prop :=
  ∀ u₁ ∈ Set.Icc ((subLeft X H j₁ : ℝ) ^ 2) ((subRight X H j₁ : ℝ) ^ 2),
  ∀ u₂ ∈ Set.Icc ((subLeft X H j₂ : ℝ) ^ 2) ((subRight X H j₂ : ℝ) ^ 2), ¬ inKBoxR X w₁ w₂ u₁ u₂

def isRectBoundary (X H : ℕ) (w₁ w₂ : GaussianInt) (j₁ j₂ : ℕ) : Prop :=
  ¬ isRectInterior X H w₁ w₂ j₁ j₂ ∧ ¬ isRectExterior X H w₁ w₂ j₁ j₂

lemma isInteriorBox_of_isRectInterior {X z₀ H : ℕ} {w₁ w₂ : GaussianInt} {j₁ j₂ : ℕ}
    (h : isRectInterior X H w₁ w₂ j₁ j₂) : isInteriorBox X z₀ H w₁ w₂ j₁ j₂ := by
  intro b₁ hb₁ b₂ hb₂
  rw [subRoughs, mem_roughInterval_iff] at hb₁ hb₂
  rw [inKBox_iff_inKBoxR]
  exact h _ ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : subLeft X H j₁ ≤ b₁)) 2,
             pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb₁.2.1) 2⟩
          _ ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : subLeft X H j₂ ≤ b₂)) 2,
             pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb₂.2.1) 2⟩

lemma isExteriorBox_of_isRectExterior {X z₀ H : ℕ} {w₁ w₂ : GaussianInt} {j₁ j₂ : ℕ}
    (h : isRectExterior X H w₁ w₂ j₁ j₂) : isExteriorBox X z₀ H w₁ w₂ j₁ j₂ := by
  intro b₁ hb₁ b₂ hb₂
  rw [subRoughs, mem_roughInterval_iff] at hb₁ hb₂
  rw [inKBox_iff_inKBoxR]
  exact h _ ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : subLeft X H j₁ ≤ b₁)) 2,
             pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb₁.2.1) 2⟩
          _ ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : subLeft X H j₂ ≤ b₂)) 2,
             pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb₂.2.1) 2⟩

def crossesLinIneqR (X H : ℕ) (A B C : ℝ) (j₁ j₂ : ℕ) : Prop :=
  (∃ u₁ ∈ Set.Icc ((subLeft X H j₁ : ℝ) ^ 2) ((subRight X H j₁ : ℝ) ^ 2),
   ∃ u₂ ∈ Set.Icc ((subLeft X H j₂ : ℝ) ^ 2) ((subRight X H j₂ : ℝ) ^ 2), A * u₁ + B * u₂ ≤ C) ∧
  (∃ u₁ ∈ Set.Icc ((subLeft X H j₁ : ℝ) ^ 2) ((subRight X H j₁ : ℝ) ^ 2),
   ∃ u₂ ∈ Set.Icc ((subLeft X H j₂ : ℝ) ^ 2) ((subRight X H j₂ : ℝ) ^ 2), C < A * u₁ + B * u₂)

private lemma subLeft_sub_subRight_ge_aux {X H j j' : ℕ} (hH : 1 ≤ H) (hjj : j + 1 ≤ j') :
    (j' - (j + 1)) * ((boxP2 X - (boxP1 X - 1)) / H) ≤ subLeft X H j' - subRight X H j := by
  unfold subLeft subRight; set L := boxP2 X - (boxP1 X - 1)
  have h1 : (j + 1) * L + (j' - (j + 1)) * L = j' * L := by
    rw [← add_mul, show j + 1 + (j' - (j + 1)) = j' by omega]
  have hmul : ((j + 1) * L / H + (j' - (j + 1)) * (L / H)) * H ≤ j' * L := by
    have ha := Nat.div_mul_le_self ((j + 1) * L) H
    have hc : (j' - (j + 1)) * (L / H) * H ≤ (j' - (j + 1)) * L := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self L H)
    rw [add_mul]; omega
  have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < H)).mpr hmul
  omega

private lemma subRect_sq_span_lt_gap4 {X H j₁ j j' : ℕ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hj₁ : j₁ < H) (_hj : j < H) (_hj' : j' < H) (hgap : j + 4 ≤ j') :
    (subRight X H j₁ : ℝ) ^ 2 - (subLeft X H j₁ : ℝ) ^ 2 <
      (subLeft X H j' : ℝ) ^ 2 - (subRight X H j : ℝ) ^ 2 := by
  set L := boxP2 X - (boxP1 X - 1); set d := L / H
  have hd : 4 ≤ d := (Nat.le_div_iff_mul_le (by omega : 0 < H)).mpr (by omega)
  have hP1 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hP2_le : boxP2 X ≤ 2 * boxP1 X + 1 := by
    unfold boxP1 boxP2; set N := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)); omega
  have hR₁_le := subRight_le_boxP2 hX hH hj₁
  have hL₁_le := subLeft_le_subRight X H j₁
  have hspan_nat : subRight X H j₁ - subLeft X H j₁ ≤ d + 1 := subRight_sub_subLeft_le (X := X) (H := H) (j := j₁) hH
  have hgap_nat : 3 * d ≤ subLeft X H j' - subRight X H j :=
    (Nat.mul_le_mul_right d (by omega : 3 ≤ j' - (j + 1))).trans (subLeft_sub_subRight_ge_aux hH (by omega))
  have hR_le_L' : subRight X H j ≤ subLeft X H j' := by rw [subRight_eq_subLeft_succ]; exact subLeft_mono (by omega)
  have hR_ge : boxP1 X ≤ subRight X H j := by
    have := boxP1_le_subLeft_add_one (H := H) (j := j) hX
    have := subLeft_lt_subRight_of_hH4 (j := j) hH hH4; omega
  have h4span : (4 : ℝ) * ((subRight X H j₁ : ℝ) - (subLeft X H j₁ : ℝ)) ≤ 5 * (d : ℝ) := by
    have h2 : ((subRight X H j₁ - subLeft X H j₁ : ℕ) : ℝ) = (subRight X H j₁ : ℝ) - (subLeft X H j₁ : ℝ) :=
      Nat.cast_sub hL₁_le
    rw [← h2]; exact_mod_cast (by omega : 4 * (subRight X H j₁ - subLeft X H j₁) ≤ 5 * d)
  have hsum1 : (subRight X H j₁ : ℝ) + (subLeft X H j₁ : ℝ) ≤ 4 * (boxP1 X : ℝ) + 2 := by
    exact_mod_cast (by omega : subRight X H j₁ + subLeft X H j₁ ≤ 4 * boxP1 X + 2)
  have hgapR : 3 * (d : ℝ) ≤ (subLeft X H j' : ℝ) - (subRight X H j : ℝ) := by
    have h2 : ((subLeft X H j' - subRight X H j : ℕ) : ℝ) = (subLeft X H j' : ℝ) - (subRight X H j : ℝ) :=
      Nat.cast_sub hR_le_L'
    rw [← h2]; exact_mod_cast hgap_nat
  have hsum2 : 2 * (boxP1 X : ℝ) ≤ (subLeft X H j' : ℝ) + (subRight X H j : ℝ) := by
    exact_mod_cast (by omega : 2 * boxP1 X ≤ subLeft X H j' + subRight X H j)
  have hP1R : (4 : ℝ) ≤ (boxP1 X : ℝ) := by exact_mod_cast hP1
  have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (4 : ℝ) * ((subRight X H j₁ : ℝ) ^ 2 - (subLeft X H j₁ : ℝ) ^ 2) ≤
      (5 * (d : ℝ)) * (4 * (boxP1 X : ℝ) + 2) := by
    have hfac : (4 : ℝ) * ((subRight X H j₁ : ℝ) ^ 2 - (subLeft X H j₁ : ℝ) ^ 2) =
        ((4 : ℝ) * ((subRight X H j₁ : ℝ) - (subLeft X H j₁ : ℝ))) *
          ((subRight X H j₁ : ℝ) + (subLeft X H j₁ : ℝ)) := by ring
    rw [hfac]; exact mul_le_mul h4span hsum1 (by positivity) (by positivity)
  have h2 : (4 : ℝ) * (3 * (d : ℝ)) * (2 * (boxP1 X : ℝ)) ≤
      (4 : ℝ) * ((subLeft X H j' : ℝ) ^ 2 - (subRight X H j : ℝ) ^ 2) := by
    have hfac : (4 : ℝ) * ((subLeft X H j' : ℝ) ^ 2 - (subRight X H j : ℝ) ^ 2) =
        (4 : ℝ) * ((subLeft X H j' : ℝ) - (subRight X H j : ℝ)) *
          ((subLeft X H j' : ℝ) + (subRight X H j : ℝ)) := by ring
    rw [hfac]
    exact mul_le_mul (by linarith) hsum2 (by positivity) (by linarith)
  nlinarith

private lemma card_crossesLinIneqR_fixed_j1_le {X H j₁ : ℕ} {A B C : ℝ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hj₁ : j₁ < H) (hAB : |A| ≤ |B|) :
    ((Finset.range H).filter (fun j₂ => crossesLinIneqR X H A B C j₁ j₂)).card ≤ 4 := by
  set S := (Finset.range H).filter (fun j₂ => crossesLinIneqR X H A B C j₁ j₂)
  by_cases hne : S.Nonempty
  · set m := S.min' hne
    have hm_mem := Finset.min'_mem S hne
    have hm_lt : m < H := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_cr : crossesLinIneqR X H A B C j₁ m := (Finset.mem_filter.mp hm_mem).2
    have hsub : S ⊆ Finset.Ico m (m + 4) := by
      intro j₂ hj₂
      have hj₂_lt : j₂ < H := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      have hj₂_cr : crossesLinIneqR X H A B C j₁ j₂ := (Finset.mem_filter.mp hj₂).2
      refine Finset.mem_Ico.mpr ⟨Finset.min'_le S j₂ hj₂, ?_⟩
      by_contra hge; push Not at hge
      have hgap := subRect_sq_span_lt_gap4 hX hH hH4 hj₁ hm_lt hj₂_lt hge
      by_cases hB0 : B = 0
      · have hA0 : A = 0 := abs_eq_zero.mp (le_antisymm (hAB.trans (by rw [hB0, abs_zero])) (abs_nonneg _))
        rcases hm_cr with ⟨⟨_, _, _, _, h1⟩, ⟨_, _, _, _, h2⟩⟩; rw [hA0, hB0] at h1 h2; linarith
      · rcases lt_or_gt_of_ne hB0 with hBneg | hBpos
        · -- B < 0: pick hm_cr.1 (≤ C) and hj₂_cr.2 (> C) so (-B)*(u₂'-u₂) < A*(u₁'-u₁)
          rcases hm_cr.1 with ⟨u₁, hu₁, u₂, hu₂, hle⟩
          rcases hj₂_cr.2 with ⟨u₁', hu₁', u₂', hu₂', hgt⟩
          have hdiff1 : |u₁' - u₁| ≤ (subRight X H j₁ : ℝ) ^ 2 - (subLeft X H j₁ : ℝ) ^ 2 := by
            rw [abs_le]; constructor <;> linarith [hu₁.1, hu₁.2, hu₁'.1, hu₁'.2]
          have hA_term : A * (u₁' - u₁) ≤ (-B) * ((subRight X H j₁ : ℝ) ^ 2 - (subLeft X H j₁ : ℝ) ^ 2) := by
            calc A * (u₁' - u₁) ≤ |A * (u₁' - u₁)| := le_abs_self _
              _ = |A| * |u₁' - u₁| := abs_mul _ _
              _ ≤ |B| * ((subRight X H j₁ : ℝ) ^ 2 - (subLeft X H j₁ : ℝ) ^ 2) :=
                  mul_le_mul hAB hdiff1 (abs_nonneg _) (abs_nonneg _)
              _ = (-B) * ((subRight X H j₁ : ℝ) ^ 2 - (subLeft X H j₁ : ℝ) ^ 2) := by rw [abs_of_neg hBneg]
          have hdiff2 : (subLeft X H j₂ : ℝ) ^ 2 - (subRight X H m : ℝ) ^ 2 ≤ u₂' - u₂ := by linarith [hu₂.2, hu₂'.1]
          nlinarith
        · -- B > 0: pick hm_cr.2 (> C) and hj₂_cr.1 (≤ C) so B*(u₂'-u₂) < A*(u₁-u₁')
          rcases hm_cr.2 with ⟨u₁, hu₁, u₂, hu₂, hgt⟩
          rcases hj₂_cr.1 with ⟨u₁', hu₁', u₂', hu₂', hle⟩
          have hdiff1 : |u₁ - u₁'| ≤ (subRight X H j₁ : ℝ) ^ 2 - (subLeft X H j₁ : ℝ) ^ 2 := by
            rw [abs_le]; constructor <;> linarith [hu₁.1, hu₁.2, hu₁'.1, hu₁'.2]
          have hA_term : A * (u₁ - u₁') ≤ B * ((subRight X H j₁ : ℝ) ^ 2 - (subLeft X H j₁ : ℝ) ^ 2) := by
            calc A * (u₁ - u₁') ≤ |A * (u₁ - u₁')| := le_abs_self _
              _ = |A| * |u₁ - u₁'| := abs_mul _ _
              _ ≤ |B| * ((subRight X H j₁ : ℝ) ^ 2 - (subLeft X H j₁ : ℝ) ^ 2) :=
                  mul_le_mul hAB hdiff1 (abs_nonneg _) (abs_nonneg _)
              _ = B * ((subRight X H j₁ : ℝ) ^ 2 - (subLeft X H j₁ : ℝ) ^ 2) := by rw [abs_of_pos hBpos]
          have hdiff2 : (subLeft X H j₂ : ℝ) ^ 2 - (subRight X H m : ℝ) ^ 2 ≤ u₂' - u₂ := by linarith [hu₂.2, hu₂'.1]
          nlinarith
    calc S.card ≤ (Finset.Ico m (m + 4)).card := Finset.card_le_card hsub
      _ = 4 := by rw [Nat.card_Ico]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

lemma card_crossesLinIneqR_le {X H : ℕ} (A B C : ℝ)
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1)) :
    ((Finset.range H ×ˢ Finset.range H).filter
      (fun jj => crossesLinIneqR X H A B C jj.1 jj.2)).card ≤ 4 * H := by
  by_cases hAB : |A| ≤ |B|
  · rw [Finset.card_filter, Finset.sum_product]
    calc _ = ∑ j₁ ∈ Finset.range H,
              ((Finset.range H).filter (fun j₂ => crossesLinIneqR X H A B C j₁ j₂)).card :=
              Finset.sum_congr rfl fun j₁ _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _j₁ ∈ Finset.range H, 4 :=
              Finset.sum_le_sum fun j₁ hj₁ => card_crossesLinIneqR_fixed_j1_le hX hH hH4 (Finset.mem_range.mp hj₁) hAB
      _ = 4 * H := by simp [mul_comm]
  · have hsym : ∀ j₁ j₂, crossesLinIneqR X H A B C j₁ j₂ ↔ crossesLinIneqR X H B A C j₂ j₁ := fun j₁ j₂ => by
      unfold crossesLinIneqR
      constructor <;> rintro ⟨⟨u₁, h1, u₂, h2, hle⟩, ⟨u₁', h1', u₂', h2', hgt⟩⟩ <;>
        exact ⟨⟨u₂, h2, u₁, h1, by linarith⟩, ⟨u₂', h2', u₁', h1', by linarith⟩⟩
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    calc _ = ∑ j₂ ∈ Finset.range H,
              ((Finset.range H).filter (fun j₁ => crossesLinIneqR X H B A C j₂ j₁)).card :=
              Finset.sum_congr rfl fun j₂ _ => by
                rw [Finset.card_filter]; exact Finset.sum_congr rfl fun j₁ _ => by simp only [hsym j₁ j₂]
      _ ≤ ∑ _j₂ ∈ Finset.range H, 4 :=
              Finset.sum_le_sum fun j₂ hj₂ =>
                card_crossesLinIneqR_fixed_j1_le hX hH hH4 (Finset.mem_range.mp hj₂) (by linarith)
      _ = 4 * H := by simp [mul_comm]

/-- At most `16 * H` real sub-rectangles `(j₁, j₂)` in `range H × range H` are real boundary boxes. -/
theorem card_rectBoundary_le {X H : ℕ} (w₁ w₂ : GaussianInt)
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1)) :
    ((Finset.range H ×ˢ Finset.range H).filter
      (fun jj => isRectBoundary X H w₁ w₂ jj.1 jj.2)).card ≤ 16 * H := by
  set Δ : ℝ := (detIm w₁ w₂ : ℝ); set D : ℝ := (dotRe w₁ w₂ : ℝ)
  set N₁ : ℝ := (w₁.norm : ℝ); set N₂ : ℝ := (w₂.norm : ℝ)
  set L : ℝ := if 0 < Δ then 2 * Δ else 2 * (boxK X : ℝ) * Δ
  set U : ℝ := if 0 < Δ then 2 * (boxK X : ℝ) * Δ else 2 * Δ
  have hiff : ∀ u₁ u₂ : ℝ, inKBoxR X w₁ w₂ u₁ u₂ ↔
      ((-D) * u₁ + N₁ * u₂ ≤ -L) ∧ (D * u₁ + (-N₁) * u₂ ≤ U) ∧
      ((-N₂) * u₁ + D * u₂ ≤ -L) ∧ (N₂ * u₁ + (-D) * u₂ ≤ U) := by
    intro u₁ u₂; unfold inKBoxR inScaledRangeR
    change (if 0 < Δ then 2 * Δ ≤ D * u₁ - N₁ * u₂ ∧ D * u₁ - N₁ * u₂ ≤ 2 * (boxK X : ℝ) * Δ
            else 2 * (boxK X : ℝ) * Δ ≤ D * u₁ - N₁ * u₂ ∧ D * u₁ - N₁ * u₂ ≤ 2 * Δ) ∧
           (if 0 < Δ then 2 * Δ ≤ N₂ * u₁ - D * u₂ ∧ N₂ * u₁ - D * u₂ ≤ 2 * (boxK X : ℝ) * Δ
            else 2 * (boxK X : ℝ) * Δ ≤ N₂ * u₁ - D * u₂ ∧ N₂ * u₁ - D * u₂ ≤ 2 * Δ) ↔ _
    by_cases hΔ : 0 < Δ
    · dsimp only [L, U]; simp only [hΔ, ↓reduceIte]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨a, b, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · dsimp only [L, U]; simp only [hΔ, ↓reduceIte]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨a, b, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set G := Finset.range H ×ˢ Finset.range H
  set S₁ := G.filter (fun jj => crossesLinIneqR X H (-D) N₁ (-L) jj.1 jj.2)
  set S₂ := G.filter (fun jj => crossesLinIneqR X H D (-N₁) U jj.1 jj.2)
  set S₃ := G.filter (fun jj => crossesLinIneqR X H (-N₂) D (-L) jj.1 jj.2)
  set S₄ := G.filter (fun jj => crossesLinIneqR X H N₂ (-D) U jj.1 jj.2)
  have hsub : G.filter (fun jj => isRectBoundary X H w₁ w₂ jj.1 jj.2) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro jj hjj
    rcases Finset.mem_filter.mp hjj with ⟨hmem, hnint, hnext⟩
    unfold isRectInterior at hnint; push Not at hnint
    unfold isRectExterior at hnext; push Not at hnext
    rcases hnint with ⟨u₁', hu₁', u₂', hu₂', hfail⟩
    rcases hnext with ⟨u₁, hu₁, u₂, hu₂, hpass⟩
    rw [hiff] at hpass hfail; rcases hpass with ⟨hp1, hp2, hp3, hp4⟩
    by_cases hf1 : (-D) * u₁' + N₁ * u₂' ≤ -L
    · by_cases hf2 : D * u₁' + (-N₁) * u₂' ≤ U
      · by_cases hf3 : (-N₂) * u₁' + D * u₂' ≤ -L
        · have hf4 : U < N₂ * u₁' + (-D) * u₂' := by by_contra h4; push Not at h4; exact hfail ⟨hf1, hf2, hf3, h4⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, ⟨⟨u₁, hu₁, u₂, hu₂, hp4⟩, ⟨u₁', hu₁', u₂', hu₂', hf4⟩⟩⟩)
        · push Not at hf3
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, ⟨⟨u₁, hu₁, u₂, hu₂, hp3⟩, ⟨u₁', hu₁', u₂', hu₂', hf3⟩⟩⟩))
      · push Not at hf2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, ⟨⟨u₁, hu₁, u₂, hu₂, hp2⟩, ⟨u₁', hu₁', u₂', hu₂', hf2⟩⟩⟩)))
    · push Not at hf1
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, ⟨⟨u₁, hu₁, u₂, hu₂, hp1⟩, ⟨u₁', hu₁', u₂', hu₂', hf1⟩⟩⟩)))
  have c1 : S₁.card ≤ 4 * H := card_crossesLinIneqR_le (-D) N₁ (-L) hX hH hH4
  have c2 : S₂.card ≤ 4 * H := card_crossesLinIneqR_le D (-N₁) U hX hH hH4
  have c3 : S₃.card ≤ 4 * H := card_crossesLinIneqR_le (-N₂) D (-L) hX hH hH4
  have c4 : S₄.card ≤ 4 * H := card_crossesLinIneqR_le N₂ (-D) U hX hH hH4
  have h0 := Finset.card_le_card hsub
  have h1 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃) S₄
  have h2 := Finset.card_union_le (S₁ ∪ S₂) S₃
  have h3 := Finset.card_union_le S₁ S₂
  omega

/-- Linear map `z ↦ (imProdR w₁ z, imProdR w₂ z)` on `ℝ × ℝ`. -/
def imProdLinearMap (w₁ w₂ : GaussianInt) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (imProdR w₁ z, imProdR w₂ z)
  map_add' x y := by ext <;> (dsimp [imProdR]; ring)
  map_smul' c x := by ext <;> (dsimp [imProdR]; ring)

lemma linearMap_det_imProdLinearMap (w₁ w₂ : GaussianInt) :
    LinearMap.det (imProdLinearMap w₁ w₂) = (detIm w₁ w₂ : ℝ) := by
  let b := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, LinearMap.toMatrix_apply, imProdLinearMap, imProdR, Module.Basis.finTwoProd, detIm]

/-- Linear map `z ↦ (reProdR w z, imProdR w z)` on `ℝ × ℝ`. -/
def mulGaussLinearMap (w : GaussianInt) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (reProdR w z, imProdR w z)
  map_add' x y := by ext <;> (dsimp [reProdR, imProdR]; ring)
  map_smul' c x := by ext <;> (dsimp [reProdR, imProdR]; ring)

lemma linearMap_det_mulGaussLinearMap (w : GaussianInt) :
    LinearMap.det (mulGaussLinearMap w) = (w.norm : ℝ) := by
  let b := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, LinearMap.toMatrix_apply, mulGaussLinearMap, reProdR, imProdR, Module.Basis.finTwoProd, gnorm_eq]
  ring

lemma cramer_reProdR (w₁ w₂ : GaussianInt) (z : ℝ × ℝ) :
    (detIm w₁ w₂ : ℝ) * reProdR w₁ z = (dotRe w₁ w₂ : ℝ) * imProdR w₁ z - (w₁.norm : ℝ) * imProdR w₂ z ∧
    (detIm w₁ w₂ : ℝ) * reProdR w₂ z = (w₂.norm : ℝ) * imProdR w₁ z - (dotRe w₁ w₂ : ℝ) * imProdR w₂ z := by
  unfold detIm dotRe reProdR imProdR; rw [gnorm_eq, gnorm_eq]; push_cast; constructor <;> ring

lemma inKBoxR_imProd_iff {X : ℕ} {w₁ w₂ : GaussianInt} (hdet : detIm w₁ w₂ ≠ 0) (z : ℝ × ℝ) :
    ((2 : ℝ) ≤ reProdR w₁ z ∧ reProdR w₁ z ≤ 2 * (boxK X : ℝ) ∧
     (2 : ℝ) ≤ reProdR w₂ z ∧ reProdR w₂ z ≤ 2 * (boxK X : ℝ)) ↔
    inKBoxR X w₁ w₂ (imProdR w₁ z) (imProdR w₂ z) := by
  have hcr := cramer_reProdR w₁ w₂ z
  unfold inKBoxR inScaledRangeR; rw [← hcr.1, ← hcr.2]
  have hΔ_ne : (detIm w₁ w₂ : ℝ) ≠ 0 := by exact_mod_cast hdet
  by_cases hpos : (0 : ℝ) < (detIm w₁ w₂ : ℝ)
  · rw [ite_eq_left hpos, ite_eq_left hpos]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · have hneg : (detIm w₁ w₂ : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hΔ_ne
    rw [ite_eq_right hpos, ite_eq_right hpos]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Sub-box region `S(j₁, j₂)` in `ℝ × ℝ` for `boxDensityF w₁ * boxDensityF w₂`. -/
noncomputable def pairSubBoxSet (X H : ℕ) (w₁ w₂ : GaussianInt) (j₁ j₂ : ℕ) : Set (ℝ × ℝ) :=
  { z | (2 : ℝ) ≤ reProdR w₁ z ∧ reProdR w₁ z ≤ 2 * (boxK X : ℝ) ∧
        (2 : ℝ) ≤ reProdR w₂ z ∧ reProdR w₂ z ≤ 2 * (boxK X : ℝ) ∧
        (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ z ∧ imProdR w₁ z ≤ (subRight X H j₁ : ℝ) ^ 2 ∧
        (subLeft X H j₂ : ℝ) ^ 2 < imProdR w₂ z ∧ imProdR w₂ z ≤ (subRight X H j₂ : ℝ) ^ 2 }

/-- Image of `pairSubBoxSet` under `imProdLinearMap w₁ w₂`. -/
noncomputable def pairSubBoxImage (X H : ℕ) (w₁ w₂ : GaussianInt) (j₁ j₂ : ℕ) : Set (ℝ × ℝ) :=
  (Set.Ioc ((subLeft X H j₁ : ℝ) ^ 2) ((subRight X H j₁ : ℝ) ^ 2) ×ˢ
   Set.Ioc ((subLeft X H j₂ : ℝ) ^ 2) ((subRight X H j₂ : ℝ) ^ 2)) ∩
  { u | inKBoxR X w₁ w₂ u.1 u.2 }

lemma pairSubBoxSet_eq_preimage {X H : ℕ} {w₁ w₂ : GaussianInt} (hdet : detIm w₁ w₂ ≠ 0) (j₁ j₂ : ℕ) :
    pairSubBoxSet X H w₁ w₂ j₁ j₂ = (imProdLinearMap w₁ w₂) ⁻¹' (pairSubBoxImage X H w₁ w₂ j₁ j₂) := by
  ext z
  simp only [pairSubBoxSet, pairSubBoxImage, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
    Set.mem_Ioc, Set.mem_ofPred_eq, imProdLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← inKBoxR_imProd_iff hdet z]; tauto

lemma measurableSet_inKBoxR (X : ℕ) (w₁ w₂ : GaussianInt) :
    MeasurableSet { u : ℝ × ℝ | inKBoxR X w₁ w₂ u.1 u.2 } := by
  unfold inKBoxR inScaledRangeR
  have h1 : ∀ a b c : ℝ, MeasurableSet { u : ℝ × ℝ | c ≤ a * u.1 - b * u.2 } := fun a b c =>
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have h2 : ∀ a b c : ℝ, MeasurableSet { u : ℝ × ℝ | a * u.1 - b * u.2 ≤ c } := fun a b c =>
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  split_ifs <;> exact ((h1 _ _ _).inter (h2 _ _ _)).inter ((h1 _ _ _).inter (h2 _ _ _))

lemma measurableSet_pairSubBoxSet {X H : ℕ} {w₁ w₂ : GaussianInt} (hdet : detIm w₁ w₂ ≠ 0) (j₁ j₂ : ℕ) :
    MeasurableSet (pairSubBoxSet X H w₁ w₂ j₁ j₂) := by
  rw [pairSubBoxSet_eq_preimage hdet]
  exact ((measurableSet_Ioc.prod measurableSet_Ioc).inter (measurableSet_inKBoxR X w₁ w₂)).preimage
    (imProdLinearMap w₁ w₂).continuous_of_finiteDimensional.measurable

lemma volume_Ioc_prod_Ioc (a₁ b₁ a₂ b₂ : ℝ) :
    volume (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) = ENNReal.ofReal (b₁ - a₁) * ENNReal.ofReal (b₂ - a₂) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]

lemma volume_pairSubBoxSet_lt_top {X H : ℕ} {w₁ w₂ : GaussianInt} (hdet : detIm w₁ w₂ ≠ 0) (j₁ j₂ : ℕ) :
    volume (pairSubBoxSet X H w₁ w₂ j₁ j₂) < ⊤ := by
  have hdet_ne : LinearMap.det (imProdLinearMap w₁ w₂) ≠ 0 := by
    rw [linearMap_det_imProdLinearMap]; exact_mod_cast hdet
  rw [pairSubBoxSet_eq_preimage hdet, Measure.addHaar_preimage_linearMap volume hdet_ne]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  exact (measure_mono Set.inter_subset_left).trans_lt (by
    rw [volume_Ioc_prod_Ioc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

lemma integrable_pairSubBoxIndicator {X H : ℕ} {w₁ w₂ : GaussianInt} (hdet : detIm w₁ w₂ ≠ 0)
    (j₁ j₂ : ℕ) (c : ℝ) :
    Integrable ((pairSubBoxSet X H w₁ w₂ j₁ j₂).indicator (fun _ => c)) volume :=
  (integrable_indicator_iff (measurableSet_pairSubBoxSet hdet j₁ j₂)).mpr
    (integrableOn_const (volume_pairSubBoxSet_lt_top hdet j₁ j₂).ne)

lemma boxDensityF_integrable {X z₀ H : ℕ} {w : GaussianInt} (hw : w ≠ 0) :
    Integrable (boxDensityF X z₀ H w) volume := by
  have hdet_ne : LinearMap.det (mulGaussLinearMap w) ≠ 0 := by
    rw [linearMap_det_mulGaussLinearMap]
    have hwn : w.norm ≠ 0 := by
      rw [gnorm_eq]; intro h0
      have hre0 : w.re = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg w.im])
      have him0 : w.im = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg w.re])
      exact hw (Zsqrtd.ext hre0 him0)
    exact_mod_cast hwn
  have hcont : Continuous (mulGaussLinearMap w) := (mulGaussLinearMap w).continuous_of_finiteDimensional
  have heq : boxDensityF X z₀ H w = fun z => ∑ j ∈ Finset.range H,
      ((mulGaussLinearMap w) ⁻¹' (Set.Icc (2 : ℝ) (2 * (boxK X : ℝ)) ×ˢ
        Set.Ioc ((subLeft X H j : ℝ) ^ 2) ((subRight X H j : ℝ) ^ 2))).indicator
        (fun _ => ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j) z := by
    ext z; unfold boxDensityF
    by_cases hre : (2 : ℝ) ≤ reProdR w z ∧ reProdR w z ≤ 2 * (boxK X : ℝ)
    · rw [ite_eq_left hre]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases him : (subLeft X H j : ℝ) ^ 2 < imProdR w z ∧ imProdR w z ≤ (subRight X H j : ℝ) ^ 2
      · rw [ite_eq_left him, Set.indicator_of_mem]; exact ⟨hre, him⟩
      · rw [ite_eq_right him, Set.indicator_of_notMem]; rintro ⟨_, h2⟩; exact him h2
    · rw [ite_eq_right hre]; symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Set.indicator_of_notMem]; rintro ⟨h1, _⟩; exact hre h1
  rw [heq]; refine integrable_finsetSum _ fun j _ => ?_
  have hmeas : MeasurableSet ((mulGaussLinearMap w) ⁻¹' (Set.Icc (2 : ℝ) (2 * (boxK X : ℝ)) ×ˢ
      Set.Ioc ((subLeft X H j : ℝ) ^ 2) ((subRight X H j : ℝ) ^ 2))) :=
    (measurableSet_Icc.prod measurableSet_Ioc).preimage hcont.measurable
  have hvol : volume ((mulGaussLinearMap w) ⁻¹' (Set.Icc (2 : ℝ) (2 * (boxK X : ℝ)) ×ˢ
      Set.Ioc ((subLeft X H j : ℝ) ^ 2) ((subRight X H j : ℝ) ^ 2))) < ⊤ := by
    rw [Measure.addHaar_preimage_linearMap volume hdet_ne, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  exact (integrable_indicator_iff hmeas).mpr (integrableOn_const hvol.ne)

lemma boxDensityF_mul_eq_sum_indicators {X z₀ H : ℕ} (w₁ w₂ : GaussianInt) (z : ℝ × ℝ) :
    boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z =
      ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        (pairSubBoxSet X H w₁ w₂ j₁ j₂).indicator
          (fun _ => (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
                    (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) z := by
  unfold boxDensityF
  by_cases h1 : (2 : ℝ) ≤ reProdR w₁ z ∧ reProdR w₁ z ≤ 2 * (boxK X : ℝ)
  · by_cases h2 : (2 : ℝ) ≤ reProdR w₂ z ∧ reProdR w₂ z ≤ 2 * (boxK X : ℝ)
    · rw [ite_eq_left h1, ite_eq_left h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => ?_
      by_cases hm1 : (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ z ∧ imProdR w₁ z ≤ (subRight X H j₁ : ℝ) ^ 2
      · by_cases hm2 : (subLeft X H j₂ : ℝ) ^ 2 < imProdR w₂ z ∧ imProdR w₂ z ≤ (subRight X H j₂ : ℝ) ^ 2
        · rw [ite_eq_left hm1, ite_eq_left hm2, Set.indicator_of_mem]
          exact ⟨h1.1, h1.2, h2.1, h2.2, hm1.1, hm1.2, hm2.1, hm2.2⟩
        · rw [ite_eq_left hm1, ite_eq_right hm2, mul_zero, Set.indicator_of_notMem]
          intro hm; exact hm2 ⟨hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩
      · rw [ite_eq_right hm1, zero_mul, Set.indicator_of_notMem]
        intro hm; exact hm1 ⟨hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩
    · rw [ite_eq_left h1, ite_eq_right h2, mul_zero]; symm
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      rw [Set.indicator_of_notMem]; intro hm; exact h2 ⟨hm.2.2.1, hm.2.2.2.1⟩
  · rw [ite_eq_right h1, zero_mul]; symm
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    rw [Set.indicator_of_notMem]; intro hm; exact h1 ⟨hm.1, hm.2.1⟩

lemma boxDensityF_mul_integrable {X z₀ H : ℕ} {w₁ w₂ : GaussianInt} (hdet : detIm w₁ w₂ ≠ 0) :
    Integrable (fun z : ℝ × ℝ => boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) volume := by
  rw [funext (boxDensityF_mul_eq_sum_indicators w₁ w₂)]
  exact integrable_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ =>
    integrable_pairSubBoxIndicator hdet j₁ j₂ _

/-- Sharper version of Theorem 1 (without the redundant `isBoundaryBox` term). -/
theorem boxDensityF_integral_sub_pairInteriorSum_le_pure
    {X z₀ H : ℕ} {w₁ w₂ : GaussianInt}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hdet : detIm w₁ w₂ ≠ 0) :
    let q := (detIm w₁ w₂).natAbs
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    |(∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) -
      pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ)| ≤
    (16 * (H : ℝ) * (W : ℝ) ^ 2) / (q : ℝ) := by
  dsimp only; set q := (detIm w₁ w₂).natAbs; set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
  have hdet_ne : LinearMap.det (imProdLinearMap w₁ w₂) ≠ 0 := by rw [linearMap_det_imProdLinearMap]; exact_mod_cast hdet
  have habs_det : |(LinearMap.det (imProdLinearMap w₁ w₂))⁻¹| = (q : ℝ)⁻¹ := by
    rw [linearMap_det_imProdLinearMap, abs_inv]
    have : |(detIm w₁ w₂ : ℝ)| = (q : ℝ) := by dsimp only [q]; rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [this]
  have hint_expand : (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) =
      ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        (volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal *
          ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
           (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) := by
    rw [funext (boxDensityF_mul_eq_sum_indicators w₁ w₂),
      integral_finsetSum _ (fun j₁ _ => integrable_finsetSum _ fun j₂ _ => integrable_pairSubBoxIndicator hdet j₁ j₂ _)]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [integral_finsetSum _ (fun j₂ _ => integrable_pairSubBoxIndicator hdet j₁ j₂ _)]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [integral_indicator_const _ (measurableSet_pairSubBoxSet hdet j₁ j₂), smul_eq_mul]; rfl
  rw [hint_expand]; unfold pairInteriorSum; rw [Finset.sum_div]; simp_rw [Finset.sum_div]
  rw [← Finset.sum_sub_distrib]
  have hper : ∀ j₁ ∈ Finset.range H, ∀ j₂ ∈ Finset.range H,
      |(volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal *
          ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
           (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) -
        (if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
          ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0) / (q : ℝ)| ≤
      if isRectBoundary X H w₁ w₂ j₁ j₂ then (W : ℝ) ^ 2 / (q : ℝ) else 0 := by
    intro j₁ _ j₂ _
    have hL1_pos := subSqLen_pos (X := X) (j := j₁) hH hH4
    have hL2_pos := subSqLen_pos (X := X) (j := j₂) hH hH4
    have hvol_eq : (volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal =
        (q : ℝ)⁻¹ * (volume (pairSubBoxImage X H w₁ w₂ j₁ j₂)).toReal := by
      rw [pairSubBoxSet_eq_preimage hdet, Measure.addHaar_preimage_linearMap volume hdet_ne,
        habs_det, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hvol_rect : (volume (Set.Ioc ((subLeft X H j₁ : ℝ) ^ 2) ((subRight X H j₁ : ℝ) ^ 2) ×ˢ
        Set.Ioc ((subLeft X H j₂ : ℝ) ^ 2) ((subRight X H j₂ : ℝ) ^ 2))).toReal =
        subSqLen X H j₁ * subSqLen X H j₂ := by
      rw [volume_Ioc_prod_Ioc, ENNReal.toReal_mul]
      have h1 : 0 ≤ (subRight X H j₁ : ℝ) ^ 2 - (subLeft X H j₁ : ℝ) ^ 2 := subSqLen_nonneg X H j₁
      have h2 : 0 ≤ (subRight X H j₂ : ℝ) ^ 2 - (subLeft X H j₂ : ℝ) ^ 2 := subSqLen_nonneg X H j₂
      rw [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]; rfl
    by_cases hint : isRectInterior X H w₁ w₂ j₁ j₂
    · rw [ite_eq_right (fun h : isRectBoundary X H w₁ w₂ j₁ j₂ => h.1 hint),
        ite_eq_left (isInteriorBox_of_isRectInterior hint)]
      have himg_eq : pairSubBoxImage X H w₁ w₂ j₁ j₂ =
          Set.Ioc ((subLeft X H j₁ : ℝ) ^ 2) ((subRight X H j₁ : ℝ) ^ 2) ×ˢ
          Set.Ioc ((subLeft X H j₂ : ℝ) ^ 2) ((subRight X H j₂ : ℝ) ^ 2) := by
        ext u; simp only [pairSubBoxImage, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc,
          Set.mem_ofPred_eq, and_iff_left_iff_imp]
        rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact hint u.1 ⟨a.le, b⟩ u.2 ⟨c.le, d⟩
      rw [hvol_eq, himg_eq, hvol_rect]
      have hcancel : (q : ℝ)⁻¹ * (subSqLen X H j₁ * subSqLen X H j₂) *
          (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ *
           (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) =
          ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) / (q : ℝ) := by
        field_simp [hL1_pos.ne', hL2_pos.ne', hq_pos.ne']
      rw [hcancel, sub_self, abs_zero]
    · by_cases hext : isRectExterior X H w₁ w₂ j₁ j₂
      · rw [ite_eq_right (fun h : isRectBoundary X H w₁ w₂ j₁ j₂ => h.2 hext)]
        have himg_eq : pairSubBoxImage X H w₁ w₂ j₁ j₂ = ∅ := by
          ext u; simp only [pairSubBoxImage, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc,
            Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hbox⟩; exact hext u.1 ⟨a.le, b⟩ u.2 ⟨c.le, d⟩ hbox
        rw [hvol_eq, himg_eq, measure_empty, ENNReal.toReal_zero, mul_zero, zero_mul, zero_sub, abs_neg]
        have hzero_rhs : (if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
            ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0) = 0 := by
          by_cases hi : isInteriorBox X z₀ H w₁ w₂ j₁ j₂
          · rw [ite_eq_left hi]
            by_cases h1 : (subRoughs X z₀ H j₁).Nonempty
            · by_cases h2 : (subRoughs X z₀ H j₂).Nonempty
              · rcases h1 with ⟨b₁, hb₁⟩; rcases h2 with ⟨b₂, hb₂⟩
                exact absurd (hi b₁ hb₁ b₂ hb₂) (isExteriorBox_of_isRectExterior hext b₁ hb₁ b₂ hb₂)
              · rw [Finset.not_nonempty_iff_eq_empty.mp h2]; simp
            · rw [Finset.not_nonempty_iff_eq_empty.mp h1]; simp
          · exact ite_eq_right hi
        rw [hzero_rhs, zero_div, abs_zero]
      · have hbd : isRectBoundary X H w₁ w₂ j₁ j₂ := ⟨hint, hext⟩
        rw [ite_eq_left hbd]
        have hvol_le : (volume (pairSubBoxImage X H w₁ w₂ j₁ j₂)).toReal ≤ subSqLen X H j₁ * subSqLen X H j₂ := by
          rw [← hvol_rect]; refine ENNReal.toReal_mono ?_ (measure_mono Set.inter_subset_left)
          rw [volume_Ioc_prod_Ioc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        have h1_nn : 0 ≤ (volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal *
            ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
             (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) := by positivity
        have h1_le : (volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal *
            ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
             (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) ≤
            ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) / (q : ℝ) := by
          rw [hvol_eq]
          calc _ ≤ (q : ℝ)⁻¹ * (subSqLen X H j₁ * subSqLen X H j₂) *
                (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ *
                 (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_le (by positivity)) (by positivity)
            _ = _ := by field_simp [hL1_pos.ne', hL2_pos.ne', hq_pos.ne']
        have h2_nn : 0 ≤ (if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
            ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0) / (q : ℝ) := by
          split_ifs <;> positivity
        have h2_le : (if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
            ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0) / (q : ℝ) ≤
            ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) / (q : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hq_pos.le
          split_ifs
          · exact le_rfl
          · positivity
        have hR1 : ((subRoughs X z₀ H j₁).card : ℝ) ≤ (W : ℝ) := by
          exact_mod_cast (card_subRoughs_le_sub_endpoints X z₀ H j₁).trans (subRight_sub_subLeft_le (j := j₁) hH)
        have hR2 : ((subRoughs X z₀ H j₂).card : ℝ) ≤ (W : ℝ) := by
          exact_mod_cast (card_subRoughs_le_sub_endpoints X z₀ H j₂).trans (subRight_sub_subLeft_le (j := j₂) hH)
        have hprod_le : ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) / (q : ℝ) ≤
            (W : ℝ) ^ 2 / (q : ℝ) :=
          div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_mul hR1 hR2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hq_pos.le
        rw [abs_le]; constructor <;> linarith
  calc _ ≤ ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          |(volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal *
              (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ *
               (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) -
            (if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
              ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0) / (q : ℝ)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ _ => ?_)
          rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          if isRectBoundary X H w₁ w₂ j₁ j₂ then (W : ℝ) ^ 2 / (q : ℝ) else 0 :=
          Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hper j₁ hj₁ j₂ hj₂
    _ = (((Finset.range H ×ˢ Finset.range H).filter
            (fun jj => isRectBoundary X H w₁ w₂ jj.1 jj.2)).card : ℝ) * ((W : ℝ) ^ 2 / (q : ℝ)) := by
          rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (16 * (H : ℝ)) * ((W : ℝ) ^ 2 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_rectBoundary_le w₁ w₂ hX hH hH4) (by positivity)
    _ = (16 * (H : ℝ) * (W : ℝ) ^ 2) / (q : ℝ) := by ring

/-- **Theorem 1**: Exact 2D integral factorization of `pairInteriorSum` with explicit boundary error. -/
theorem boxDensityF_integral_sub_pairInteriorSum_le
    {X z₀ H M : ℕ} {w₁ w₂ : GaussianInt}
    (hX : 100000 ≤ X) (_hz₀ : 3 ≤ z₀) (hH : 1 ≤ H)
    (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (_hw₁ : w₁ ∈ primaryPrimitiveSet M) (_hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0) :
    let q := (detIm w₁ w₂).natAbs
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    |(∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) -
      pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ)| ≤
    (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
      if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
        ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ)
      else 0) / (q : ℝ) +
    (16 * (H : ℝ) * (W : ℝ) ^ 2) / (q : ℝ) := by
  dsimp only
  have hpure := boxDensityF_integral_sub_pairInteriorSum_le_pure (z₀ := z₀) hX hH hH4 hdet
  dsimp only at hpure
  have hnn : 0 ≤ (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
      if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
        ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0) / ((detIm w₁ w₂).natAbs : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Nat.cast_nonneg _)
  linarith

end ExactIntegral

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
