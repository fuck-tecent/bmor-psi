import Conjectures.Goldbach.Ogp12FactorWeighted.FwGDiff
import Conjectures.Goldbach.Ogp12FiWeighted.MediumCover

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace Difference
open Finset
noncomputable section

open Conjectures.Goldbach.Ogp12FiWeighted_aux
variable {S W T : Finset Pt} {x y : Pt} {B D : ℝ} {t : ℝ × ℝ}

lemma near_sub {u v : Pt} (hu : NearInteger D (phaseDot u t)) (hv : NearInteger D (phaseDot v t)) :
    NearInteger (2*D) (phaseDot (u-v) t) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨a-b,?_⟩
  have he : phaseDot (u-v) t - (↑(a-b) : ℝ) =
      (phaseDot u t - a) - (phaseDot v t - b) := by
    simp [phaseDot];ring
  rw [he,two_mul]
  exact (abs_sub _ _).trans (add_le_add ha hb)

lemma amplified_cover (h : Frame S x y) (hu : Frame (S ∪ diffs W) x y)
    (hw : W ⊆ S) (hb : Enclosed S B) (hd : 0 < D)
    (hbig : 324 * B ^ 2 * D < (diffs W).card) (he : ∀ w ∈ S, NearInteger D (phaseDot w t)) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ s : ℝ × ℝ, RationalPoint d s ∧
      (S.card : ℝ) * d ≤ 18 * B ^ 2 ∧ (S.card : ℝ) * d * displacement t s ≤ 18 * B * D ∧
      ((diffs W).card : ℝ) * d ≤ 18 * B ^ 2 := by
  let V := S ∪ diffs W
  have hh : ∀ w ∈ V, NearInteger (if w ∈ S then D else 2*D) (phaseDot w t) := by
    intro w hV
    split
    next hw => exact he w hw
    next hs =>
      obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp ((mem_union.mp hV).resolve_left hs)
      obtain ⟨hu,hv,_⟩ := mem_offDiag.mp huv
      exact near_sub (he u (hw hu)) (he v (hw hv))
  choose! n hn using hh
  have hA : S ⊆ V := subset_union_left
  have hB : diffs W ⊆ V := subset_union_right
  have hc := (Nat.cast_le (α := ℝ)).mpr (card_le_card hB)
  have hn' (w : Pt) (hw : w ∈ V) : |phaseDot w t - (n w : ℝ)| ≤ 2 * D := by
    refine (hn w hw).trans ?_
    split <;> linarith
  have hxy := wedge_upper h hb
  have hsmall : 81 * (wedge x y : ℝ) * (2 * D) < V.card := by
    linarith only [hbig,hc,mul_le_mul_of_nonneg_right hxy hd.le]
  obtain ⟨hvol,hcount⟩ := rank_two hu hn' hsmall
  let d := (wedge x y / content x y n).toNat
  have hdp := (h.quotient n).1
  have hcast : (d : ℝ) = (↑(wedge x y / content x y n) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hdp.le
  have ht (w : Pt) (hw : w ∈ S) : phaseDot w (cramer x y n) = n w := by
    have heq := cramer_eq h n w
    rw [hvol w (hA hw),Int.cast_zero] at heq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (Int.cast_ne_zero.mpr h.pos.ne'))).symm
  have hdiff (w : Pt) (hw : w ∈ S) : |phaseDot w t - phaseDot w (cramer x y n)| ≤ D := by
    rw [ht w hw]
    simpa [hw] using hn w (hA hw)
  rw [← hcast] at hcount
  have hS := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hA))
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d)).trans hcount
  have hi := h.invert hb (hdiff x h.left) (hdiff y h.right)
  refine ⟨d,by unfold d;omega,_,cramer_rational h n,by linarith only [hS,hxy],?_,?_⟩
  · have hpos : 0 ≤ displacement t (cramer x y n) := le_max_of_le_left (abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right hS hpos,hi]
  · refine (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d)).trans ?_
    linarith only [hcount,hxy]

end
end Difference
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
