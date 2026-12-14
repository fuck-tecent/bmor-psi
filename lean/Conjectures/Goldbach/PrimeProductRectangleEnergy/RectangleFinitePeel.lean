import Mathlib

namespace RectangleFinitePeel
open Finset
variable {I : Type*} [DecidableEq I]

structure Family (R : Finset I) (N : ℕ) (P : ℕ → Finset I → Prop) where
  part : ℕ → Finset I
  in_parent (j : ℕ) : part j ⊆ R
  separated : Pairwise (fun i j => Disjoint (part i) (part j))
  covers (x : I) : x ∈ R → ∃ j ≤ N, x ∈ part j
  vanishes (j : ℕ) : N < j → part j = ∅
  property (j : ℕ) : P j (part j)

theorem regroup (A : Finset I) (N : ℕ) (tag : Finset I → ℕ) (P : ℕ → Finset I → Prop)
    (empty_ok : ∀ j, P j ∅)
    (step : ∀ R ⊆ A, R.Nonempty → ∃ X⊆R, X.Nonempty ∧ tag R ≤ N ∧ P (tag R) X)
    (merge : ∀ R⊆A, ∀ (X Y : Finset I), X⊆R → Y⊆R → Disjoint X Y →
      P (tag R) X → P (tag R) Y → P (tag R) (X∪Y)) :
    Nonempty (Family A N P) := by
  classical
  have go : ∀ R : Finset I, R⊆A → Nonempty (Family R N P) := by
    intro R
    induction R using Finset.strongInductionOn with
    | _ R ih =>
      intro hr
      by_cases hn : R.Nonempty
      · obtain ⟨X,hXR,hX,hTag,hGX⟩ := step R hr hn
        let B := R \ X
        have hb : B ⊂ R := Finset.sdiff_ssubset hXR hX
        obtain ⟨old⟩ := ih B hb ((Finset.sdiff_subset : B⊆R).trans hr)
        let f (j : ℕ) := if j=tag R then X∪old.part j else old.part j
        have hsub (j : ℕ) : old.part j⊆R := (old.in_parent j).trans Finset.sdiff_subset
        have noX (j : ℕ) : Disjoint X (old.part j) := by
          refine Finset.disjoint_left.mpr ?_
          intro z hz hw
          exact (Finset.mem_sdiff.mp (old.in_parent j hw)).2 hz
        refine ⟨⟨f,?_,?_,?_,?_,?_⟩⟩
        · intro j
          by_cases h : j=tag R
          · simpa only [f,ite_eq_left h] using Finset.union_subset hXR (hsub j)
          · simpa only [f,ite_eq_right h] using hsub j
        · intro i j hij
          by_cases h1 : i=tag R
          · have h2 : j≠tag R := fun h => hij (h1.trans h.symm)
            simpa only [f,ite_eq_left h1,ite_eq_right h2,Finset.disjoint_union_left] using
              And.intro (noX j) (old.separated hij)
          · by_cases h2 : j=tag R
            · simpa only [f,ite_eq_right h1,ite_eq_left h2,Finset.disjoint_union_right] using
                And.intro (noX i).symm (old.separated hij)
            · simpa only [f,ite_eq_right h1,ite_eq_right h2] using old.separated hij
        · intro x hx
          by_cases he : x∈X
          · exact ⟨tag R,hTag,by simp [f,he]⟩
          · obtain ⟨j,hj,hm⟩ := old.covers x (Finset.mem_sdiff.mpr ⟨hx,he⟩)
            refine ⟨j,hj,?_⟩
            by_cases hw : j=tag R
            · simpa only [f,ite_eq_left hw] using Finset.mem_union_right X hm
            · simpa only [f,ite_eq_right hw] using hm
        · intro j hj
          have h : j≠tag R := by omega
          simpa only [f,ite_eq_right h] using old.vanishes j hj
        · intro j
          by_cases he : j=tag R
          · subst j
            simpa only [f,ite_eq_left rfl] using
              merge R hr X (old.part (tag R)) hXR (hsub _) (noX _) hGX (old.property _)
          · simpa only [f,ite_eq_right he] using old.property j
      · have h0 : R=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        subst R
        exact ⟨⟨fun _ => ∅,by simp,by simp [Pairwise],by simp,by simp,empty_ok⟩⟩
  exact go A (Subset.refl A)

theorem cover_eq {A : Finset I} {N : ℕ} {P : ℕ→Finset I→Prop}
    (F : Family A N P) : (Finset.range (N+1)).biUnion F.part=A := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,_,hx⟩ := Finset.mem_biUnion.mp hx
    exact F.in_parent j hx
  · intro hx
    obtain ⟨j,hj,hx⟩ := F.covers x hx
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),hx⟩

end RectangleFinitePeel
