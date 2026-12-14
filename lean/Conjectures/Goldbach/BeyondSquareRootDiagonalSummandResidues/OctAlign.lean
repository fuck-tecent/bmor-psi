import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctDefs

/-!
Coordinate exchange for the octahedral counting argument.
The relabeling sends the selected edge to the distinguished all-false edge.
-/

namespace GBDiag.Oct
open Finset
open scoped BigOperators

def turn (j : Edge) : Equiv.Perm Edge where
  toFun e i := j i ^^ e i
  invFun e i := j i ^^ e i
  left_inv e := by
    funext i
    change (j i ^^ (j i ^^ e i)) = e i
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  right_inv e := by
    funext i
    change (j i ^^ (j i ^^ e i)) = e i
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem turn_origin (j : Edge) : turn j origin = j := by
  funext i
  exact Bool.xor_false _

theorem origin_turn (e : Edge) : turn origin e = e := by
  funext i
  exact Bool.false_xor _

private def splitTable (G : Type) (j : Edge) :
    Trip G × Trip G ≃ (Fin 3 × Bool → G) where
  toFun w x := if x.2 = j x.1 then w.1 x.1 else w.2 x.1
  invFun Y := (fun i => Y (i, j i), fun i => Y (i, !(j i)))
  left_inv w := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp
    · cases h : j i <;> simp [h]
  right_inv Y := by
    funext ⟨i, b⟩
    cases h : j i <;> cases b <;> simp [h]

private theorem splitTable_apply {G : Type} (j e : Edge) (w : Trip G × Trip G) :
    (fun i => splitTable G j w (i, turn j e i)) =
      fun i => if e i then w.2 i else w.1 i := by
  funext i
  change (if (j i ^^ e i) = j i then w.1 i else w.2 i) = _
  cases j i <;> cases e i <;> rfl

variable {P : ℕ} [NeZero P]

theorem count_turn (h : Edge → Trip (ZMod P) → ℝ) (j : Edge) :
    GBDiag.Oct.count h =
      𝔼 y : Trip (ZMod P), h j y * dens (fun e => h (turn j e)) y := by
  let G := ZMod P
  let F (w : Trip G × Trip G) :=
    ∏ e : Edge, h (turn j e) (fun i => if e i then w.2 i else w.1 i)
  have hF (w : Trip G × Trip G) :
      F w = ∏ e : Edge, h e (fun i => splitTable G j w (i, e i)) := by
    refine Fintype.prod_equiv (turn j) _ _ fun e => ?_
    rw [splitTable_apply]
  have hc : (𝔼 w, F w) = GBDiag.Oct.count h :=
    Fintype.expect_equiv (splitTable G j) F _ hF
  rw [← hc, ← univ_product_univ, expect_product]
  refine expect_congr rfl fun y _ => ?_
  rw [dens, mul_expect]
  refine expect_congr rfl fun z _ => ?_
  unfold F
  rw [← mul_prod_erase _ _ (mem_univ origin)]
  simp only [turn_origin, origin, Bool.false_eq_true, ↓reduceIte]

/-- A sign replacing edge j converts the remaining average to its absolute value. -/
noncomputable def replaceEdge (h : Edge → Trip (ZMod P) → ℝ) (j e : Edge)
    (v : Trip (ZMod P)) : ℝ :=
  if e = j then
    (if 0 ≤ dens (fun a => h (turn j a)) v then 1 else -1)
  else h e v

theorem replaceEdge_same (h : Edge → Trip (ZMod P) → ℝ) (j : Edge) (v : Trip (ZMod P)) :
    |replaceEdge h j j v| ≤ 1 := by
  simp only [replaceEdge, ↓reduceIte]
  split <;> norm_num

theorem count_replace (h : Edge → Trip (ZMod P) → ℝ) (j : Edge) :
    GBDiag.Oct.count (replaceEdge h j) =
      𝔼 y : Trip (ZMod P), |dens (fun e => h (turn j e)) y| := by
  rw [count_turn _ j]
  refine expect_congr rfl fun y _ => ?_
  have hrest : dens (fun e => replaceEdge h j (turn j e)) y =
      dens (fun e => h (turn j e)) y := by
    refine expect_congr rfl fun z _ => ?_
    refine prod_congr rfl fun e he => ?_
    have hne : turn j e ≠ j := by
      intro hje
      exact (mem_erase.mp he).1 ((turn j).injective (hje.trans (turn_origin j).symm))
    simp [replaceEdge, hne]
  rw [hrest]
  simp only [replaceEdge, ↓reduceIte]
  split
  · rename_i hpos
    rw [one_mul, abs_of_nonneg hpos]
  · rename_i hneg
    rw [neg_one_mul, abs_of_neg (lt_of_not_ge hneg)]

end GBDiag.Oct
