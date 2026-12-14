import Conjectures.Erdos.Ms19PortraitGap.Model
import Conjectures.Erdos.Ms19PortraitGap.Global

/-! Counterexamples for all standard depths would force unlimited
height and a nonpositive limiting gap, contradicting the mean estimate. -/

noncomputable section

namespace Portrait
open OAI.NumberTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Product (Context F SeqF point)
open OAI.NumberTheory.EffectiveVojta.ManySortedModel

open OAI.NumberTheory.EffectiveVojta.Transfer

variable {M : ManySortedModel Context} [M.Basic] [M.NumberFieldTheory F]

theorem cannot_persist (rules : Laws M) (jac : NumberFieldJacobianBound M F) (D m n : ℕ)
    (fails : ∀ d : ℕ, bad M D m n d) : False := by
  obtain ⟨hd,hl,hs,hr,hi,_⟩ := rules.extract _ _ _ _ (fails 0)
  have hel : eligible D m n := by
    unfold eligible
    exact_mod_cast hl
  obtain ⟨hD,hn⟩ := (eligible_iff D m n).mp hel
  have orbit (i : ℕ) : it (par M) (point M 0) i = point M (i : M.N) := by
    induction i with
    | zero => rw [it_zero,Nat.cast_zero]
    | succ i ih => rw [it_succ,ih,Nat.cast_succ,hs,pow_two]
  have ret : it (par M) (point M 0) (m+n) = it (par M) (point M 0) m := by
    rw [orbit,orbit,Nat.cast_add,hr]
  have inj : Set.InjOn (it (par M) (point M 0)) (Set.Iio (m+n)) := by
    intro i u j w e
    rw [orbit,orbit] at e
    apply Nat.cast_injective (R := M.N)
    rw [← Nat.cast_add] at hi
    exact hi i j (Nat.cast_lt.mpr u) (Nat.cast_lt.mpr w) e
  have test (d : ℕ) :
      (d : M.R) < M.height (par M) ∧
      (d : M.R) * (M.disc F + M.height (par M)) <
        M.height (par M) + (d : M.R)*((D : M.R)*M.height (par M)) := by
    have e := (rules.extract _ _ _ _ (fails d)).2.2.2.2.2
    rwa [M.ofNat_natCast,M.ofNat_natCast] at e
  apply global_gap jac hd hD hn ret inj (fun d => (test d).1)
  intro d
  linarith only [(test d).2]

end Portrait
end
