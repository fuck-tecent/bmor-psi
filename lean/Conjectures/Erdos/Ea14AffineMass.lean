import Mathlib
import Conjectures.Erdos.Ea14FixedTest
import Conjectures.Erdos.Ea14SourceOrbit
import Conjectures.Erdos.Ea14CopyWeight

namespace AffineCount
open Finset

lemma total {O P : Type} [Fintype O] [Finite P] [Nonempty P] (T : O → P → P)
    (act : ∀ x y : P, ∃ e : O ≃ O, ∀ z, T z x = x ↔ T (e z) x = y) :
    (∑ z, Nat.card {x : P // T z x = x}) = Nat.card O := by
  classical
  let := Fintype.ofFinite P
  have count (x : P) :
      Fintype.card P * Nat.card {z : O // T z x = x} = Nat.card O := by
    calc
      _ = ∑ y : P, Nat.card {z : O // T z x = y} := by
        rw [← card_univ, ← smul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro y _
        obtain ⟨e,h⟩ := act x y
        exact Nat.card_congr (e.subtypeEquiv h)
      _ = _ := by
        simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
        have h (y : P) : (univ.filter (fun z => T z x = y)).card =
            ∑ z, if T z x = y then 1 else 0 := by simp
        simp_rw [h]
        rw [sum_comm]
        simp
  have swap : (∑ z, Nat.card {x : P // T z x = x}) =
      ∑ x : P, Nat.card {z : O // T z x = x} := by
    have h {U : Type} [Fintype U] (p : U → Prop) [DecidablePred p] :
        Nat.card {u // p u} = ∑ u, if p u then 1 else 0 := by
      simp [Fintype.card_subtype]
    simp_rw [h]
    rw [sum_comm]
  rw [swap]
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := P))
  rw [mul_sum]
  simp only [count,sum_const,card_univ,smul_eq_mul]
end AffineCount

namespace AffineCount
variable {V A : Type} [AddCommGroup V] [AddCommGroup A] {r : ℕ}
abbrev Test (V A : Type) [AddCommGroup V] [AddCommGroup A] (r : ℕ) :=
  {z : (V →+ A) × (Fin r → A) // Function.Surjective z.1}
abbrev Ops (V : Type) [AddCommGroup V] (r : ℕ) := (V ≃+ V) × (Fin r → V)

def move (z : Ops V r) (x : Test V A r) : Test V A r :=
  ⟨(x.val.1.comp z.1.symm.toAddMonoidHom,fun i => x.val.2 i + x.val.1 (z.1.symm (z.2 i))),
    x.property.comp z.1.symm.surjective⟩

def shift (a : Ops V r) : Ops V r ≃ Ops V r where
  toFun z := (z.1.trans a.1,fun i => a.2 i + a.1 (z.2 i))
  invFun z := (z.1.trans a.1.symm,fun i => a.1.symm (z.2 i - a.2 i))
  left_inv := by
    rintro ⟨g,v⟩
    apply Prod.ext
    · ext x
      simp
    · funext i
      simp
  right_inv := by
    rintro ⟨g,v⟩
    apply Prod.ext
    · ext x
      simp
    · funext i
      simp

lemma combine (a z : Ops V r) (x : Test V A r) :
    move (shift a z) x = move a (move z x) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext i
    simp [move,shift,add_comm,add_left_comm]

lemma inj (a : Ops V r) : Function.Injective (move (A := A) a) := by
  rintro ⟨⟨f,b⟩,hf⟩ ⟨⟨h,c⟩,hh⟩ e
  have h1 : f = h := by
    ext y
    have k := congrArg (fun x : Test V A r => x.val.1 (a.1 y)) e
    simpa [move] using k
  subst h
  refine Subtype.ext (Prod.ext rfl ?_)
  funext i
  have k := congrArg (fun x : Test V A r => x.val.2 i) e
  simpa [move] using k
end AffineCount

namespace AffineCount
variable {V : Type} [AddCommGroup V] [Finite V] {r : ℕ}

lemma fixed (A : Type) [AddCommGroup A] [Finite A] (z : Ops V r) :
    let D := AddSubgroup.closure (Set.range (fun x : V => z.1 x - x) ∪ Set.range z.2)
    Nat.card {x : Test V A r // move z x = x} =
      Nat.card A ^ r * Nat.card {f : V ⧸ D →+ A // Function.Surjective f} := by
  intro D
  refine Eq.trans ?_ (Conjectures.Erdos.Ea14FixedTest A V r z.1 z.2)
  apply Nat.card_congr
  let p := fun x : (V →+ A) × (Fin r → A) => Function.Surjective x.1
  let q := fun x : (V →+ A) × (Fin r → A) =>
    (∀ t, x.1 (z.1.symm t) = x.1 t) ∧ (∀ i, x.2 i + x.1 (z.1.symm (z.2 i)) = x.2 i)
  refine Equiv.trans ?_ (Equiv.subtypeSubtypeEquivSubtypeInter p q)
  refine Equiv.subtypeEquiv (Equiv.refl _) (fun x => ?_)
  rw [Subtype.ext_iff, Prod.ext_iff, AddMonoidHom.ext_iff, funext_iff]
  rfl
end AffineCount

open AffineCount in
theorem Conjectures.Erdos.Ea14AffineMass : (by
  classical
  exact
    ∀ (A : Type) [AddCommGroup A] [Finite A],
    ∀ (M : ℕ) [NeZero M],
    let V := Fin 2 → ZMod M
    ∀ r : ℕ,
    let Ω := (V ≃+ V) × (Fin r → V)
    letI := Fintype.ofFinite Ω
    let W := fun z : Ω =>
      let g := z.1
      let v := z.2
      let D := AddSubgroup.closure (Set.range (fun x : V => g x - x) ∪ Set.range v)
      let C := V ⧸ D
      Nat.card {B : AddSubgroup C // Nonempty (B ≃+ A)}
    (∃ f : V →+ A, Function.Surjective f) →
    (Nat.card A ^ r * Nat.card (A ≃+ A)) * (∑ z : Ω, W z) = Nat.card Ω) := by
  classical
  intro A _ _ M _ V r Ω W h
  let := Fintype.ofFinite Ω
  have finHom : Finite (V →+ A) :=
    Finite.of_injective (fun f : V →+ A => (f : V → A)) DFunLike.coe_injective
  obtain ⟨f,hf⟩ := h
  have nonemp : Nonempty (Test V A r) := ⟨⟨(f,0),hf⟩⟩
  have act (x y : Test V A r) :
      ∃ e : Ω ≃ Ω, ∀ z, move z x = x ↔ move (e z) x = y := by
    obtain ⟨g,v,hg,hv⟩ := Conjectures.Erdos.Ea14SourceOrbit A M r x.val.1 y.val.1 x.property y.property x.val.2 y.val.2
    let a : Ops V r := (g,v)
    have e : move a x = y := Subtype.ext (Prod.ext (AddMonoidHom.ext hg) (funext hv))
    refine ⟨shift a,fun z => ?_⟩
    rw [combine, ← e]
    exact (inj a).eq_iff.symm
  refine Eq.trans ?_ (total (P := Test V A r) (O := Ω) move act)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [fixed, Conjectures.Erdos.Ea14CopyWeight, mul_assoc]
