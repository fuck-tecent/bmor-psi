import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctDefs

/- Four-slot encoding from smooth's octahedral argument, with the distinguished
edge moved to the origin as suggested in the independent check by g22. -/

namespace GBDiag.Oct
open Finset
open scoped BigOperators

def seedLabel (t : Edge × Bool) : Label := fun i =>
  (t.1 i, if t.1 i then t.2 else false)

def takeRow {G : Type} (X : Table G) (a : Label) : Trip G := fun i => X (i, a i)

theorem seedLabel_inj : Set.InjOn seedLabel
    (↑((univ.erase origin) ×ˢ (univ : Finset Bool)) : Set (Edge × Bool)) := by
  rintro ⟨e,b⟩ he ⟨e',b'⟩ _ h
  have heq : e = e' := funext fun i => congrArg Prod.fst (congrFun h i)
  subst e'
  have hn : e ≠ origin := (mem_erase.mp (mem_product.mp he).1).1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have ht : e i = true := Bool.eq_true_of_not_eq_false hi
  have : b = b' := by
    simpa only [seedLabel,ht,ite_true] using congrArg Prod.snd (congrFun h i)
  rw [this]

variable {G : Type}

private def unpack : (Trip G × Trip G × Trip G × Trip G) ≃ Table G where
  toFun t := fun
    | (i,false,false) => t.1 i
    | (i,false,true) => t.2.2.2 i
    | (i,true,false) => t.2.2.1 i
    | (i,true,true) => t.2.1 i
  invFun X := (fun i => X (i,false,false), fun i => X (i,true,true),
      fun i => X (i,true,false), fun i => X (i,false,true))
  left_inv _ := rfl
  right_inv X := by
    funext x
    rcases x with ⟨i,b,c⟩
    cases b <;> cases c <;> rfl

private theorem seedRow (y z z' u : Trip G) (e : Edge) (b : Bool) :
    takeRow (unpack (y,z,z',u)) (seedLabel (e,b)) =
      fun i => if e i then (if b then z i else z' i) else y i := by
  funext i
  simp only [takeRow,seedLabel]
  cases b <;> cases h : e i <;> rfl

variable [Fintype G]

private theorem avg_unpack (F : Table G → ℝ) :
    (𝔼 X, F X) = 𝔼 y, 𝔼 z, 𝔼 z', 𝔼 u, F (unpack (y,z,z',u)) := by
  have h := Fintype.expect_equiv unpack
    (fun t : Trip G × Trip G × Trip G × Trip G => F (unpack t)) F (fun _ => rfl)
  simpa only [← univ_product_univ, expect_product] using h.symm

omit [Fintype G] in
private theorem seedBase (y z z' u : Trip G) :
    (fun i => unpack (y,z,z',u) (i,false,false)) = y := rfl

variable [Nonempty G]

theorem two_averages (f : Trip G → ℝ) (h : Edge → Trip G → ℝ) :
    (𝔼 y : Trip G, f y * (dens h y) ^ 2) =
    𝔼 X : Table G, f (fun i => X (i,false,false)) *
      ∏ t ∈ (univ.erase origin) ×ˢ (univ : Finset Bool),
        h t.1 (takeRow X (seedLabel t)) := by
  rw [avg_unpack]
  simp only [prod_product_right, Fintype.prod_bool, seedRow, ite_true, Bool.false_eq_true,
    ite_false, seedBase, dens, pow_two, Fintype.expect_mul_expect, expect_const univ_nonempty]
  simp only [mul_expect]

theorem one_average (h : Edge → Trip G → ℝ) :
    (𝔼 y : Trip G, dens h y) =
    𝔼 X : Table G, ∏ e ∈ univ.erase origin, h e (takeRow X (seedLabel (e,false))) := by
  rw [avg_unpack]
  simp only [seedRow, Bool.false_eq_true, ite_false, expect_const univ_nonempty, dens]

end GBDiag.Oct
