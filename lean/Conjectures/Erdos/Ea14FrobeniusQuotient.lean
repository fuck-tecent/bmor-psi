import Mathlib
namespace FoldFQ

lemma onto {K V : Type} [AddCommGroup K] [AddCommGroup V] [Finite K] [Finite V]
    (m : K →+ K) (g : V →+ V) (f : K →+ (V ⧸ g.range))
    (he : f.ker = m.range) (e : m.ker ≃ g.ker) : Function.Surjective f := by
  apply AddMonoidHom.range_eq_top.mp
  apply AddSubgroup.eq_top_of_card_eq
  have hk : Nat.card g.ker = Nat.card (V ⧸ g.range) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := g.range))
    rw [AddSubgroup.card_ker_mul_card_range, ← g.range.index_eq_card, g.range.index_mul_card]
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := f.ker))
  rw [AddSubgroup.card_ker_mul_card_range, he, ← hk, ← Nat.card_congr e,
    mul_comm, AddSubgroup.card_ker_mul_card_range]

end FoldFQ

set_option maxHeartbeats 700000 in


theorem Conjectures.Erdos.Ea14FrobeniusQuotient : (by
  classical
  exact
    ∀ (X : Type) [AddCommGroup X] (F : X →+ X) (M : ℕ), 1 ≤ M →
    Function.Surjective (fun y : X => M • y) →
    let V := (nsmulAddMonoidHom (α := X) M).ker
    Finite V → Finite F.ker →
    let D := AddSubgroup.closure {v : V | ∃ w : V, F w = (v : X)}
    ∃ f : F.ker →+ (V ⧸ D), Function.Surjective f ∧
      (∀ x, f x = 0 ↔ ∃ y : F.ker, M • y = x) ∧
      (∀ (x : F.ker) (y : X), M • y = (x : X) →
        ∃ v : V, (v : X) = F y ∧ f x = QuotientAddGroup.mk v)) := by
  classical
  intro X _ F M _ hs V hV hK D
  let g : V →+ V :=
    { toFun := fun v => ⟨F v, show M • F v.val = 0 by
        rw [← map_nsmul, show M • v.val = 0 from v.property, map_zero]⟩
      map_zero' := Subtype.ext F.map_zero
      map_add' := fun v w => Subtype.ext (F.map_add v w) }
  have hd : D = g.range := by
    have he : {v : V | ∃ w : V, F w = (v : X)} = (g.range : Set V) := by
      ext v
      exact ⟨fun ⟨w,h⟩ => ⟨w, Subtype.ext h⟩, fun ⟨w,h⟩ => ⟨w, congrArg Subtype.val h⟩⟩
    unfold D
    rw [he, AddSubgroup.closure_eq]
  rw [hd]
  choose s h using hs
  let L : F.ker → V := fun x => ⟨F (s x.val), show M • F (s x.val) = 0 by
    rw [← map_nsmul, show M • s x.val = x.val from h _, show F x.val = 0 from x.property]⟩
  have lift (x : F.ker) (y : X) (hy : M • y = x.val) (v : V) (hv : v.val = F y) :
      (QuotientAddGroup.mk (L x) : V ⧸ g.range) = QuotientAddGroup.mk v := by
    apply QuotientAddGroup.eq.mpr
    refine ⟨⟨-s x.val + y, show M • (-s x.val + y) = 0 by
      rw [smul_add, smul_neg, hy, show M • s x.val = x.val from h _, neg_add_cancel]⟩, ?_⟩
    apply Subtype.ext
    change F (-s x.val + y) = -F (s x.val) + v.val
    rw [hv, map_add, map_neg]
  let f : F.ker →+ (V ⧸ g.range) :=
    { toFun := fun x => QuotientAddGroup.mk (L x)
      map_zero' := by
        exact (lift 0 0 (by simp) 0 (by simp)).trans (by simp)
      map_add' := by
        intro x y
        exact (lift (x+y) (s x.val + s y.val) (by
          rw [smul_add, show M • s x.val = x.val from h _, show M • s y.val = y.val from h _];rfl)
          (L x + L y) (by rw [map_add];rfl)).trans (by rfl) }
  have ker (x : F.ker) : f x = 0 ↔ ∃ y : F.ker, M • y = x := by
    constructor
    · intro hx
      obtain ⟨w,hw⟩ := (QuotientAddGroup.eq_zero_iff (N := g.range) (L x)).mp hx
      refine ⟨⟨s x.val - w.val, show F (s x.val - w.val) = 0 by
        rw [map_sub, show F w.val = F (s x.val) from congrArg Subtype.val hw, sub_self]⟩, ?_⟩
      apply Subtype.ext
      change M • (s x.val - w.val) = x.val
      rw [smul_sub, show M • w.val = 0 from w.property, sub_zero]
      exact h _
    · rintro ⟨y,hy⟩
      exact (lift x y.val (congrArg Subtype.val hy) 0
        (show (0 : X) = F y.val from (show F y.val = 0 from y.property).symm)).trans (by simp)
  refine ⟨f, ?_, ker, ?_⟩
  · let m := nsmulAddMonoidHom (α := F.ker) M
    apply FoldFQ.onto m g f
    · ext x
      exact ker x
    · exact {
        toFun := fun x => ⟨⟨x.val.val, congrArg Subtype.val (show M • x.val = 0 from x.property)⟩,
          Subtype.ext (show F x.val.val = 0 from x.val.property)⟩
        invFun := fun v => ⟨⟨v.val.val, congrArg Subtype.val (show g v.val = 0 from v.property)⟩,
          Subtype.ext (show M • v.val.val = 0 from v.val.property)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · intro x y hy
    let v : V := ⟨F y, show M • F y = 0 by
      rw [← map_nsmul, hy, show F x.val = 0 from x.property]⟩
    exact ⟨v, rfl, lift x y hy v rfl⟩
