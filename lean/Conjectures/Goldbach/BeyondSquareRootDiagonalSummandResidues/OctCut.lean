import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctAlign
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceBase

/-!
Dense base case for edge deletion. Assign each nonzero edge to one
coordinate at which it selects the fixed half of the table.
-/

namespace GBDiag.Oct
open Finset MrtTt2018
open scoped BigOperators

private theorem has_axis (e : Edge) (hne : e ≠ origin) : ∃ i, e i = true := by
  by_contra! ht
  apply hne
  funext i
  exact Bool.eq_false_iff.mpr (ht i)

private noncomputable def axis (e : Edge) : Fin 3 :=
  if h : e ≠ origin then Classical.choose (has_axis e h) else 0

private theorem axis_spec (e : Edge) (hne : e ≠ origin) : e (axis e) = true := by
  unfold axis
  split
  · exact Classical.choose_spec (has_axis e hne)
  · contradiction

variable {P : ℕ}

private noncomputable def cutTests (h : Edge → Trip (ZMod P) → ℝ)
    (z : Trip (ZMod P)) (i : Fin 3) (y : Trip (ZMod P)) : ℝ :=
  ∏ e ∈ (univ.erase origin).filter (fun e => axis e = i),
    h e (fun t => if e t then z t else y t)

private theorem cutTests_ind (h : Edge → Trip (ZMod P) → ℝ)
    (z : Trip (ZMod P)) (i : Fin 3) : IndepOf3 i (cutTests h z i) := by
  intro x y hxy
  refine prod_congr rfl fun e he => ?_
  obtain ⟨he, hi⟩ := mem_filter.mp he
  have hbit := axis_spec e (mem_erase.mp he).1
  rw [hi] at hbit
  apply congrArg (h e)
  funext t
  by_cases ht : t = i
  · subst t
    simp only [hbit, ↓reduceIte]
  · rw [hxy t ht]

private theorem cutTests_bound {h : Edge → Trip (ZMod P) → ℝ}
    (hh : ∀ e, e ≠ origin → ∀ v, |h e v| ≤ 1)
    (z : Trip (ZMod P)) (i : Fin 3) (y : Trip (ZMod P)) :
    |cutTests h z i y| ≤ 1 := by
  rw [cutTests, abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun e he => ?_
  exact hh e (mem_erase.mp (mem_filter.mp he).1).1 _

private theorem cutTests_prod (h : Edge → Trip (ZMod P) → ℝ)
    (z y : Trip (ZMod P)) :
    (∏ i : Fin 3, cutTests h z i y) =
      ∏ e ∈ univ.erase origin, h e (fun i => if e i then z i else y i) :=
  prod_fiberwise _ axis _

theorem count_dense [NeZero P] {h : Edge → Trip (ZMod P) → ℝ} {f : ZMod P → ℝ} {δ : ℝ}
    (hc : CutSmall3 P f δ) (ho : ∀ v, h origin v = f (∑ i, v i))
    (hh : ∀ e, e ≠ origin → ∀ v, |h e v| ≤ 1) :
    |GBDiag.Oct.count h| ≤ 8 * δ := by
  have he : GBDiag.Oct.count h =
      𝔼 z : Trip (ZMod P), cutCorr3 P f (cutTests h z) := by
    rw [count_turn _ origin]
    simp_rw [origin_turn, dens, mul_expect, ho]
    rw [expect_comm]
    refine expect_congr rfl fun z _ => ?_
    rw [cutCorr3, expect_eq_sum_div_card]
    simp only [cutTests_prod, card_univ, Trip, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_pow]
  rw [he]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun z _ => ?_)
  exact abs_cutCorr3_signed_le hc _ (cutTests_bound hh z) (cutTests_ind h z)

end GBDiag.Oct
