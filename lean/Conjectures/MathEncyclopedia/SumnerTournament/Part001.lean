import Conjectures.MathEncyclopedia.SumnerTournament.Part000

section
open Finset
open scoped Classical
namespace Arborescence
variable {V W : Type*} (S : Finset W) (top : W) (parent : W → W) (rank : W → ℕ)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Terminal (x : W) : Prop := ¬∃ y ∈ S, y ≠ top ∧ parent y = x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Rooted : Prop where
  mem : top ∈ S
  closed : ∀ y ∈ S, y ≠ top → parent y ∈ S
  lower : ∀ y ∈ S, y ≠ top → rank (parent y) < rank y

variable {S top parent rank} (rooted : Rooted S top parent rank)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def Rooted.tree : Tree S where
  root := ⟨top,rooted.mem⟩
  parent := fun x => if h : x.val = top then ⟨top,rooted.mem⟩
    else ⟨parent x,rooted.closed x x.property h⟩
  rank := fun x => rank x.val
  lower := by
    intro x hx
    have ne : x.val ≠ top := fun h => hx (Subtype.ext h)
    rw [dif_neg ne]
    exact rooted.lower x x.property ne

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Rooted.parent_val {x : S} (hx : x.val ≠ top) :
    (rooted.tree.parent x).val = parent x.val := by
  simp [Rooted.tree,hx]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Rooted.leaf_iff (x : S) :
    Leaf rooted.tree x ↔ Terminal S top parent x.val := by
  constructor
  · intro leaf
    rintro ⟨y,hy,ne,he⟩
    have p := rooted.parent_val (x := ⟨y,hy⟩) ne
    exact leaf ⟨⟨y,hy⟩,fun e => ne (congrArg Subtype.val e),Subtype.ext (p.trans he)⟩
  · intro terminal
    rintro ⟨y,ne,he⟩
    have neq : y.val ≠ top := fun e => ne (Subtype.ext e)
    exact terminal ⟨y,y.property,neq,(rooted.parent_val neq).symm.trans
      (congrArg Subtype.val he)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Rooted.leaf_card :
    (univ.filter (Leaf rooted.tree)).card = (S.filter (Terminal S top parent)).card := by
  apply card_bij (fun x _ => x.val)
  · intro x hx
    exact mem_filter.mpr ⟨x.property,(rooted.leaf_iff x).mp (mem_filter.mp hx).2⟩
  · intros
    exact Subtype.ext (by assumption)
  · intro y hy
    obtain ⟨mem,term⟩ := mem_filter.mp hy
    exact ⟨⟨y,mem⟩,mem_filter.mpr ⟨mem_univ _,(rooted.leaf_iff _).mpr term⟩,rfl⟩

variable [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (U : Finset V)

omit [DecidableEq V] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem second_site (w : ℕ → U)
    (wu : ∀ i j, i < Fintype.card U → j < Fintype.card U → w i = w j → i = j)
    (feedback : Feedback (fun i j => R (w i).val (w j).val) (Fintype.card U)) :
    U.card - 2 ≤ 2*(U.filter (R (w 1).val)).card := by
  by_cases hs : U.card ≤ 2
  · omega
  rw [Fintype.card_coe] at feedback wu
  have ht := feedback 1 (U.card-1) (by omega) (by omega)
  let A := (Ioc 1 (U.card-1)).filter fun k => R (w 1).val (w k).val
  have le : A.card ≤ (U.filter (R (w 1).val)).card := by
    apply card_le_card_of_injOn (fun k => (w k).val)
    · intro k hk
      exact mem_filter.mpr ⟨(w k).property,(mem_filter.mp hk).2⟩
    · intro k hk l hl he
      have klt := (mem_Ioc.mp (mem_filter.mp hk).1).2
      have llt := (mem_Ioc.mp (mem_filter.mp hl).1).2
      exact wu k l (by omega) (by omega) (Subtype.ext he)
  let P := fun k : ℕ => R (w 1).val (w k).val
  have swap : @Finset.filter ℕ P (fun _ => Classical.propDecidable _) (Ioc 1 (U.card-1)) = A := by
    exact congrArg (fun d => @Finset.filter ℕ P d (Ioc 1 (U.card-1))) (Subsingleton.elim _ _)
  change U.card-1-1 ≤ 2*(@Finset.filter ℕ P (fun _ => Classical.propDecidable _)
    (Ioc 1 (U.card-1))).card at ht
  rw [swap] at ht
  omega

include rooted in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem plant (p : W) (hp : p ∈ S)
    (total : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → R x y ∨ R y x) (hne : U.Nonempty)
    (size : S.card + (S.filter (Terminal S top parent)).card ≤ U.card+1) :
    ∃ f : W → V, S.image f ⊆ U ∧ Set.InjOn f ↑S ∧
      (∀ x ∈ S, x ≠ top → R (f (parent x)) (f x)) ∧
      (p ≠ top → parent p = top → U.card-2 ≤ 2*(U.filter (R (f p))).card) := by
  let A := fun x y : U => R x.val y.val
  have tot : ∀ x y : U, x ≠ y → A x y ∨ A y x :=
    fun x y ne => total x x.property y y.property (fun h => ne (Subtype.ext h))
  have nonempty : 0 < Fintype.card U := by
    rw [Fintype.card_coe]
    exact card_pos.mpr hne
  have budget : Fintype.card S + (univ.filter (Leaf rooted.tree)).card ≤ Fintype.card U+1 := by
    rw [Fintype.card_coe,Fintype.card_coe,rooted.leaf_card]
    exact size
  obtain ⟨g,w,inj,edge,wu,feedback,_,pref⟩ :=
    dross_havet_preferred rooted.tree A ⟨p,hp⟩ tot nonempty budget
  let f := fun x : W => if hx : x ∈ S then (g ⟨x,hx⟩).val else (w 0).val
  have eq : ∀ x : S, f x.val = (g x).val := by
    intro x
    simp [f,x.property]
  refine ⟨f,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [eq ⟨x,hx⟩]
    exact (g _).property
  · intro x hx y hy he
    have eqg : g ⟨x,hx⟩ = g ⟨y,hy⟩ :=
      Subtype.ext ((eq ⟨x,hx⟩).symm.trans (he.trans (eq ⟨y,hy⟩)))
    exact congrArg Subtype.val (inj eqg)
  · intro x hx ne
    let y : S := ⟨x,hx⟩
    have val : (rooted.tree.parent y).val = parent x := rooted.parent_val ne
    have adj := edge y (fun h => ne (congrArg Subtype.val h))
    rw [←val,eq]
    change R (g (rooted.tree.parent y)).val (f y.val)
    rw [eq]
    exact adj
  · intro np pp
    have ep := pref (fun h => np (congrArg Subtype.val h)) (Subtype.ext
      ((rooted.parent_val (x := ⟨p,hp⟩) np).trans pp))
    have ef : f p = (w 1).val := (eq ⟨p,hp⟩).trans (congrArg Subtype.val ep)
    rw [ef]
    exact second_site R U w wu feedback

end Arborescence
end
