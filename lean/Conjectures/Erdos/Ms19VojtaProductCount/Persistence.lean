import Conjectures.Erdos.Ms19VojtaProductCount.Contradiction
import Conjectures.Erdos.Ms19VojtaProductCount.Model

/-!
A failure at an unbounded test depth persists at every standard depth.
Take the union of the corresponding pairs of values along this chain.
It is a subring, and zero in the first projection forces zero in the
second at every comparison tuple. This gives algebraic independence.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Product

open ManySortedModel Transfer

variable {M : ManySortedModel Context} [M.Basic] [M.NumberFieldTheory F]
variable {m : ℕ} (lawsM : Laws M)

def coords (M : ManySortedModel Context) (m : ℕ) : Fin m → M.ty F :=
  fun i => point M (i.val : M.N)

def occurs (M : ManySortedModel Context) (m : ℕ) (y : M.ty SeqF) (u v : M.ty F) : Prop :=
  ∃ d : ℕ, rep M (m : M.N) (d : M.N) y u v

include lawsM

theorem interpolate (z : Fin m → M.ty F) (s : Finset (Fin m)) :
    ∃ y : M.ty SeqF, ∀ i ∈ s, y (i.val : M.N) = z i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨lawsM.empty.choose, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨w,hw,he⟩ := lawsM.update y (i.val : M.N) (z i)
    refine ⟨w, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hw
    · have h : j ≠ i := fun h => hi (h ▸ hj)
      exact (he _ (fun e => h (Fin.ext (Nat.cast_injective (R := M.N) e)))).trans (hy j hj)

theorem occurs_both {y : M.ty SeqF} {u v w z : M.ty F} (h : occurs M m y u v)
    (g : occurs M m y w z) :
    occurs M m y (u-w) (v-z) ∧ occurs M m y (u*w) (v*z) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  have l := lawsM.mono _ _ _ _ _ _ (Nat.cast_le.mpr (le_max_left a b)) ha
  have r := lawsM.mono _ _ _ _ _ _ (Nat.cast_le.mpr (le_max_right a b)) hb
  constructor
  · refine ⟨max a b + 1, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact lawsM.sub _ _ _ _ _ _ _ l r
  · refine ⟨max a b + 1, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact lawsM.mul _ _ _ _ _ _ _ l r

theorem coordinates_independent
    (h : ∀ (d : ℕ) y v, rep M (m : M.N) (d : M.N) y 0 v → v = 0) :
    AlgebraicIndependent ℚ (coords M m) := by
  apply independent_of_pairs
  intro t
  obtain ⟨y,hy⟩ := interpolate lawsM t Finset.univ
  have h0 : occurs M m y 0 0 := ⟨0, by rw [Nat.cast_zero]; exact lawsM.unitZero _ _⟩
  have hneg {u v : M.ty F} (h : occurs M m y u v) : occurs M m y (-u) (-v) := by
    simpa only [zero_sub] using (occurs_both lawsM h0 h).1
  let S : Subring (M.ty F × M.ty F) :=
    { carrier := {z | occurs M m y z.1 z.2}
      zero_mem' := h0
      one_mem' := show occurs M m y 1 1 from
        ⟨0, by rw [Nat.cast_zero]; exact lawsM.unitOne _ _⟩
      neg_mem' := fun {_} h => hneg h, add_mem' := fun {u v} hu hv => by

        change occurs M m y (u.1 + v.1) (u.2 + v.2)
        simpa only [sub_neg_eq_add] using (occurs_both lawsM hu (hneg hv)).1
      mul_mem' := fun {_ _} hu hv => (occurs_both lawsM hu hv).2 }
  refine ⟨S, ?_, ?_⟩
  · intro i
    change occurs M m y (point M (i.val : M.N)) (t i)
    refine ⟨0, ?_⟩
    rw [Nat.cast_zero, ← hy i (Finset.mem_univ i)]
    exact lawsM.generator _ _ _ (Nat.cast_lt.mpr i.isLt)
  · intro v hv
    obtain ⟨d,hd⟩ := show occurs M m y 0 v from hv
    exact h d y v hd

theorem sum_standard (m : ℕ) :
    sumH M (m : M.N) = ∑ i, M.height (coords M m i) := by
  induction m with
  | zero => simp [lawsM.sumZero]
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, lawsM.sumStep, Fin.sum_univ_castSucc, ih]
    rfl

theorem cannot_persist (jac : NumberFieldJacobianBound M F) (m D : ℕ)
    (fails : ∀ d : ℕ, bad M m D d) : False := by
  have t := lawsM.extract _ _ _ (fails 0)
  have ci (i : Fin m) := t.2.2.1 (i.val : M.N) (Nat.cast_lt.mpr i.isLt)
  have hx (i : Fin m) : coords M m i ≠ 0 ∧ coords M m i ≠ 1 :=
    ⟨(ci i).1,(ci i).2.1⟩
  have ha : AlgebraicIndependent ℚ (coords M m) :=
    coordinates_independent lawsM fun d => (lawsM.extract _ _ _ (fails d)).2.2.2.1
  refine no_unbounded_failure jac ⟨D,t.1⟩ hx ha (budget M) t.2.1 (fun i => (ci i).2.2) ?_
  intro n
  have hn := (lawsM.extract _ _ _ (fails n)).2.2.2.2
  rwa [sum_standard lawsM, M.ofNat_natCast] at hn

end OAI.NumberTheory.EffectiveVojta.Product

end
