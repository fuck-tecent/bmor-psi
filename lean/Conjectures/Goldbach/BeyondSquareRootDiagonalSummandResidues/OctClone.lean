import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctState
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctDuplicate

/- One coordinate of the four-slot argument. The z product becomes a
single weight. The two y products use the same label set after moving
the selected slot in that coordinate. -/

namespace GBDiag.Oct.Clone
open Finset Function
open scoped BigOperators Classical

private def zset (i : Fin 3) : Finset Label :=
  univ.filter (fun a : Label => (a i).1 = true)

private def yset (i : Fin 3) (b : Bool) : Finset Label :=
  univ.filter (fun a : Label => a i = (false,b))

private theorem prod_split (i : Fin 3) (f : Label → ℝ) :
    (∏ a, f a) = (∏ a ∈ zset i, f a) * (∏ a ∈ yset i false, f a) *
      ∏ a ∈ yset i true, f a := by
  simp only [zset, yset, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rcases h : a i with ⟨u,v⟩
  cases u <;> cases v <;> simp

variable {G : Type}

private noncomputable def block (A : Finset Label) (f : Label → Trip G → ℝ)
    (X : Table G) : ℝ := ∏ a ∈ A, f a (takeRow X a)

private theorem independent {A : Finset Label} {i : Fin 3} {b : Bool}
    (h : ∀ a ∈ A, a i ≠ (false,b)) (f : Label → Trip G → ℝ) (X : Table G) (u : G) :
    block A f (update X (i,false,b) u) = block A f X := by
  refine prod_congr rfl fun a ha => congrArg (f a) (funext fun j => ?_)
  apply update_of_ne
  rintro he
  have : j = i := congrArg Prod.fst he
  subst j
  exact h a ha (congrArg Prod.snd he)

private theorem z_independent (i : Fin 3) (b : Bool) (f : Label → Trip G → ℝ)
    (X : Table G) (u : G) :
    block (zset i) f (update X (i,false,b) u) = block (zset i) f X := by
  apply independent _ f X u
  intro a ha he
  have ht := (mem_filter.mp ha).2
  simp [he] at ht

private theorem y_independent (i : Fin 3) (f : Label → Trip G → ℝ)
    (X : Table G) (u : G) :
    block (yset i false) f (update X (i,false,true) u) = block (yset i false) f X := by
  apply independent _ f X u
  intro a ha
  have ht := (mem_filter.mp ha).2
  simp [ht]

private theorem row_change {i : Fin 3} {a : Label} (ha : a i = (false,false))
    (b : Bool) (X : Table G) :
    takeRow X (update a i (false,b)) =
      takeRow (update X (i,false,false) (X (i,false,b))) a := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [takeRow, ha,update_self]
  have hn : (j,a j) ≠ (i,false,false) := fun he => hji (congrArg Prod.fst he)
  simp only [takeRow,update_of_ne hji,update_of_ne hn]

variable [AddCommGroup G]
variable {ρ : G → ℝ} {h : Edge → Trip G → ℝ} {W : Finset Edge}
    {S : Finset (Fin 3)} {i : Fin 3}

private theorem y_copy (ρ : G → ℝ) (h : Edge → Trip G → ℝ) (W : Finset Edge)
    (S : Finset (Fin 3)) (i : Fin 3) (b : Bool) (X : Table G) :
    block (yset i b) (factor ρ h W (insert i S)) X =
      block (yset i false) (factor ρ h W S) (update X (i,false,false) (X (i,false,b))) := by
  symm
  refine prod_bij' (fun a _ => update a i (false,b)) (fun a _ => update a i (false,false))
    (fun a _ => mem_filter.mpr ⟨mem_univ _, update_self ..⟩)
    (fun a _ => mem_filter.mpr ⟨mem_univ _, update_self ..⟩) ?_ ?_ ?_
  · intro a ha
    rw [update_idem]
    exact update_eq_self_iff.mpr (mem_filter.mp ha).2.symm
  · intro a ha
    rw [update_idem]
    exact update_eq_self_iff.mpr (mem_filter.mp ha).2.symm
  · intro a ha
    have ha' : a i = (false,false) := (mem_filter.mp ha).2
    rw [row_change ha']
    exact (factor_copy ha' (by simp) (fun j hj => update_of_ne hj _ _) ρ h W S _).symm

variable [Fintype G]

private theorem z_mean {η : ℝ} (hlf : Grid ρ η) (h : Edge → Trip G → ℝ)
    (W : Finset Edge) (S : Finset (Fin 3)) (i : Fin 3) :
    (𝔼 X, block (zset i) (factor ρ h W (insert i S)) X) ≤ 1 + η := by
  have hb := (abs_le.mp (hlf.2 ((zset i).filter
    (fun a => Active S a ∧ shape a ∈ W)))).2
  refine le_trans ?_ (show (𝔼 X : Table G, ∏ a ∈ (zset i).filter
    (fun a => Active S a ∧ shape a ∈ W), ρ (∑ j, X (j, a j))) ≤ 1 + η by linarith only [hb])
  apply le_of_eq
  refine expect_congr rfl fun X _ => ?_
  rw [prod_filter]
  exact prod_congr rfl fun a ha => factor_z (mem_filter.mp ha).2 ρ h W S (takeRow X a)

theorem value_step {η : ℝ} (hlf : Grid ρ η)
    (hh : ∀ e v, |h e v| ≤ major ρ W e v) (hi : i ∉ S) :
    value ρ h W S ^ 2 ≤ (1 + η) * value ρ h W (insert i S) := by
  let A := block (zset i) (factor ρ h W S)
  let U := block (zset i) (factor ρ h W (insert i S))
  let B := block (yset i false) (factor ρ h W S)
  have hold : value ρ h W S = 𝔼 X, A X * B X := by
    refine expect_congr rfl fun X _ => ?_
    rw [prod_split i]
    have he : block (yset i true) (factor ρ h W S) X = 1 :=
      prod_eq_one fun a ha => factor_unused hi (mem_filter.mp ha).2 ρ h W _
    change A X * B X * block (yset i true) (factor ρ h W S) X = _
    rw [he,mul_one]
  have hnew : value ρ h W (insert i S) =
      𝔼 X, U X * B X * B (update X (i,false,false) (X (i,false,true))) := by
    refine expect_congr rfl fun X _ => ?_
    rw [prod_split i]
    change U X * block (yset i false) (factor ρ h W (insert i S)) X *
      block (yset i true) (factor ρ h W (insert i S)) X = _
    rw [y_copy,y_copy,update_eq_self]
  have hu : ∀ X, |A X| ≤ U X := by
    intro X
    unfold A U block
    rw [abs_prod]
    exact prod_le_prod₀ (fun a _ => abs_nonneg _)
      fun a ha => factor_le (mem_filter.mp ha).2 hh S (takeRow X a)
  rw [hold,hnew]
  exact Dup.duplicate (i,false,false) (i,false,true) (by simp) A U B
    (z_independent i false _) (z_independent i false _)
    (z_independent i true _) (y_independent i _) hu (z_mean hlf h W S i)

end GBDiag.Oct.Clone
