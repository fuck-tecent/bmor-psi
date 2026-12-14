import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr

open Finset

namespace LocalCopies

variable {U V : Type} [Fintype U] [Fintype V]

def amplify (J : SimpleGraph U) (A : Finset U) (n : ℕ) : SimpleGraph (Option (Fin n × U)) where
  Adj x y := match x, y with
  | none, none => False
  | none, some b => b.2 ∉ A
  | some b, none => b.2 ∉ A
  | some b, some c => b.1 = c.1 ∧ J.Adj b.2 c.2
  symm.symm x y := by
    cases x <;> cases y <;> simp [SimpleGraph.adj_comm, eq_comm]
  loopless.irrefl x := by
    cases x <;> simp

end LocalCopies

open LocalCopies

theorem Conjectures.Vizing.RelativeTargetLowerBoundByCopying : (by
  classical
  exact
    let dom {A : Type} (K : SimpleGraph A) (X : Finset A) (z : A) :=
      ∃ u ∈ X, u = z ∨ K.Adj u z
    let minD {A : Type} (K : SimpleGraph A) (T : Finset A) (n : ℕ) :=
      IsLeast {l : ℕ | ∃ X : Finset A, X.card = l ∧ ∀ z ∈ T, dom K X z} n
    let prodBound {A : Type} (K : SimpleGraph A) (n : ℕ) :=
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ) (D : Finset (A × W)),
        minD H Finset.univ h → (∀ z, dom (K.boxProd H) D z) → n * h ≤ D.card
    ∀ (V : Type) [Fintype V] (F : SimpleGraph V) (k : ℕ), prodBound F k →
    ∀ (U : Type) [Fintype U] (J : SimpleGraph U) (A : Finset U) (a : ℕ)
        (P : Finset (V × U)), minD J A a →
      (∀ v : V, ∀ x ∈ A, dom (F.boxProd J) P (v,x)) → k * a ≤ P.card) := by
  classical
  intro dom minD prodBound V _ F k h U _ J A a P ha hP
  let n := Fintype.card V + 1
  let W := Option (Fin n × U)
  let H := amplify J A n
  let good (b : ℕ) := ∃ X : Finset W, X.card = b ∧
    ∀ z ∈ (univ : Finset W), ∃ u ∈ X, u = z ∨ H.Adj u z
  have ex : ∃ b, good b :=
    ⟨_, univ, rfl, fun z hz => ⟨z,hz,Or.inl rfl⟩⟩
  let b := Nat.find ex
  have hb : IsLeast {l | good l} b := ⟨Nat.find_spec ex, fun _ ht => Nat.find_min' ex ht⟩
  have low : n * a ≤ b := by
    obtain ⟨X,hX,hd⟩ := hb.1
    let idx : W → Fin n := fun w => w.elim ⟨0, Nat.zero_lt_succ _⟩ Prod.fst
    have row (i : Fin n) : a ≤ (X.filter fun w => idx w = i).card := by
      let R := univ.filter fun u : U => some (i,u) ∈ X
      have ra : a ≤ R.card := by
        apply ha.2
        refine ⟨R,rfl,?_⟩
        intro u hu
        obtain ⟨w,hw,he|he⟩ := hd (some (i,u)) (mem_univ _)
        · subst w
          exact ⟨u,mem_filter.mpr ⟨mem_univ _,hw⟩,Or.inl rfl⟩
        · rcases w with _ | ⟨j,v⟩
          · exact (he hu).elim
          · change j = i ∧ J.Adj v u at he
            obtain ⟨rfl,hvu⟩ := he
            exact ⟨v,mem_filter.mpr ⟨mem_univ _,hw⟩,Or.inr hvu⟩
      apply ra.trans
      apply card_le_card_of_injOn (fun u => some (i,u))
      · exact fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).2,rfl⟩
      · exact fun u _ v _ e => (Prod.mk.inj (Option.some.inj e)).2
    calc
      n * a = ∑ _i : Fin n, a := by simp
      _ ≤ ∑ i : Fin n, (X.filter fun w => idx w = i).card := sum_le_sum fun i _ => row i
      _ ≤ X.card := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_filter_le _ _
      _ = b := hX
  let D₁ : Finset (V × W) := ((univ : Finset (Fin n)) ×ˢ P).image
    (fun z => (z.2.1,some (z.1,z.2.2)))
  let D₂ : Finset (V × W) := univ.image (fun v : V => (v,none))
  have upper : (D₁ ∪ D₂).card ≤ n * P.card + Fintype.card V := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · exact card_image_le.trans (by simp)
    · exact card_image_le.trans (by simp)
  have main : k * b ≤ (D₁ ∪ D₂).card := by
    apply h W H b _ hb
    rintro ⟨v,w⟩
    have hub : (v,none) ∈ D₁ ∪ D₂ :=
      mem_union_right _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩)
    rcases w with _ | ⟨i,u⟩
    · exact ⟨_,hub,Or.inl rfl⟩
    by_cases hu : u ∈ A
    · obtain ⟨⟨v',u'⟩,hp,hs⟩ := hP v u hu
      refine ⟨(v',some (i,u')), mem_union_left _ (mem_image.mpr
        ⟨(i,(v',u')),mem_product.mpr ⟨mem_univ _,hp⟩,rfl⟩),?_⟩
      rcases hs with hs|⟨hadj,he⟩|⟨hadj,he⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
        exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hadj,congrArg (fun x => some (i,x)) he⟩)
      · exact Or.inr (Or.inr ⟨⟨rfl,hadj⟩,he⟩)
    · exact ⟨_,hub,Or.inr (Or.inr ⟨hu,rfl⟩)⟩
  by_contra! bad
  have contra : n * (P.card + 1) ≤ n * P.card + Fintype.card V := (Nat.mul_le_mul_left n (show P.card + 1 ≤ k * a from bad)).trans (by
    rw [← Nat.mul_assoc, Nat.mul_comm n k, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left k low).trans (main.trans upper))
  rw [Nat.mul_add,Nat.mul_one] at contra
  exact Nat.not_succ_le_self _ (Nat.le_of_add_le_add_left contra)
