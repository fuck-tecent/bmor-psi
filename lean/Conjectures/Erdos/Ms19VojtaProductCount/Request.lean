import Conjectures.Erdos.Ms19VojtaProductCount.Persistence
import Conjectures.Erdos.Ms19VojtaProductCount.JacobianTransfer
import Conjectures.Erdos.Ms19VojtaProductCount.IntegerBound

/-!
A search request with output the depth of the finite tests. Downward
closure of the bad condition makes the search criterion directed.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Product

open ManySortedModel Transfer

def valid (M : ManySortedModel Context) : Prop :=
  M.Basic ∧ M.NumberFieldTheory F ∧ Laws M ∧
  (∀ [M.Basic] [M.NumberFieldTheory F], NumberFieldJacobianBound M F ∧ Northcott M F) ∧
  (∀ n : ℕ, M.quote n = (n : M.N)) ∧
  (∀ m D : ℕ, M.quote (m,D) = M.pair (M.quote m) (M.quote D))

def events : Event valid :=
  (basic Context).and ((nf F).and (laws.and
    ((transfer_of_integerJacobianBound Jacobian.integer_jacobian_bound Context F).and
      (quote_nat.and (quote_prod ℕ ℕ)))))

theorem test_eq (M : ManySortedModel Context) (h : valid M) (m D d : ℕ) :
    M.test violates (m,D) d = bad M m D d := by
  rw [test, h.2.2.2.2.2, h.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.1]
  rfl

def request : Request (fun _ => True) violates where
  U := valid
  evt := events
  ready := by
    rintro ⟨m,D⟩ _
    refine ⟨Set.univ, ?_, ?_⟩
    · intro M h hf
      haveI := h.1
      haveI := h.2.1
      exact cannot_persist h.2.2.1 h.2.2.2.1.1 m D fun d =>
        (test_eq M h m D d).mp (hf d (Set.mem_univ d))
    · intro a _ b _
      refine ⟨max a b, Set.mem_univ _, ?_⟩
      intro M h hf
      haveI := h.1
      rw [test_eq M h] at hf
      rw [test_eq M h, test_eq M h]
      exact ⟨h.2.2.1.down _ _ _ _ (Nat.cast_le.mpr (le_max_left a b)) hf,
             h.2.2.1.down _ _ _ _ (Nat.cast_le.mpr (le_max_right a b)) hf⟩

def depth (p : ℕ × ℕ) : ℕ := (request.cfg.solve p).get (request.halts p trivial)

theorem depth_mem (p : ℕ × ℕ) : depth p ∈ request.cfg.solve p :=
  Part.get_mem (request.halts p trivial)

theorem computable_depth : Computable depth :=
  request.cfg.solve_partrec.of_eq_tot depth_mem

theorem computable_cap : Computable (fun p : ℕ × ℕ => degreeCap p.1 (depth p)) :=
  degreeCap_prim.to_comp.comp Computable.fst computable_depth

theorem sufficient (dict : Traceable request.trail) (m D : ℕ) :
    ∀ c, ¬violates c (m,D) (depth (m,D)) :=
  request.sound dict (m,D) (depth (m,D)) (depth_mem _)

end OAI.NumberTheory.EffectiveVojta.Product

end
