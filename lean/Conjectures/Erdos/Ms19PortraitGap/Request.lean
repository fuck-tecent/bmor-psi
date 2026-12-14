import Conjectures.Erdos.Ms19PortraitGap.Persistence
import Conjectures.Erdos.Ms19VojtaProductCount.JacobianTransfer
import Conjectures.Erdos.Ms19VojtaProductCount.IntegerBound

/-! One terminating finite-theory search for each triple. -/

noncomputable section

namespace Portrait
open OAI.NumberTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Product (Context F SeqF point)
open OAI.NumberTheory.EffectiveVojta.ManySortedModel

open OAI.NumberTheory.EffectiveVojta.Transfer

def valid (M : ManySortedModel Context) : Prop :=
  M.Basic ∧ M.NumberFieldTheory F ∧ Laws M ∧
  (∀ [M.Basic] [M.NumberFieldTheory F], NumberFieldJacobianBound M F ∧ Northcott M F) ∧
  (∀ n : ℕ, M.quote n = (n : M.N)) ∧
  (∀ m n : ℕ, M.quote (m,n) = M.pair (M.quote m) (M.quote n)) ∧
  (∀ (D : ℕ) (p : ℕ × ℕ), M.quote (D,p) = M.pair (M.quote D) (M.quote p))

def events : Event valid :=
  (basic Context).and ((nf F).and (laws.and
    ((transfer_of_integerJacobianBound Jacobian.integer_jacobian_bound Context F).and
      (quote_nat.and ((quote_prod ℕ ℕ).and (quote_prod ℕ (ℕ × ℕ)))))))

theorem test_eq (M : ManySortedModel Context) (h : valid M) (D m n d : ℕ) :
    M.test violates (D,m,n) d = bad M D m n d := by
  rw [test, h.2.2.2.2.2.2, h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.1]
  rfl

def request : Request (fun _ => True) violates where
  U := valid
  evt := events
  ready := by
    rintro ⟨D,m,n⟩ _
    refine ⟨Set.univ, ?_, ?_⟩
    · intro M h hf
      have := h.1
      have := h.2.1
      exact cannot_persist h.2.2.1 h.2.2.2.1.1 D m n fun d =>
        (test_eq M h D m n d).mp (hf d (Set.mem_univ d))
    · intro a _ b _
      refine ⟨max a b, Set.mem_univ _, ?_⟩
      intro M h hf
      have := h.1
      rw [test_eq M h] at hf
      rw [test_eq M h, test_eq M h]
      exact ⟨h.2.2.1.down _ _ _ _ _ (Nat.cast_le.mpr (le_max_left a b)) hf,
             h.2.2.1.down _ _ _ _ _ (Nat.cast_le.mpr (le_max_right a b)) hf⟩

def depth (p : ℕ × ℕ × ℕ) : ℕ := (request.cfg.solve p).get (request.halts p trivial)

theorem depth_mem (p : ℕ × ℕ × ℕ) : depth p ∈ request.cfg.solve p :=
  Part.get_mem (request.halts p trivial)

theorem computable_depth : Computable depth :=
  request.cfg.solve_partrec.of_eq_tot depth_mem

theorem sufficient (dict : Traceable request.trail) (D m n : ℕ) :
    ∀ a, ¬violates a (D,m,n) (depth (D,m,n) + 1) :=
  fun a h => request.sound dict (D,m,n) (depth (D,m,n)) (depth_mem _) a
    (violates_anti a _ _ _ (Nat.le_succ _) h)

end Portrait
end
