import Conjectures.Erdos.Ms19VojtaProductCount
import Conjectures.Goldbach.Anon13Zeros.Persistence

noncomputable section

namespace Anon13Zeros.Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Product (Context F SeqF)
open OAI.NumberTheory.EffectiveVojta.Transfer

def valid (model : ManySortedModel Context) : Prop :=
  model.Basic ∧ model.NumberFieldTheory F ∧ Laws model ∧
  (∀ [model.Basic] [model.NumberFieldTheory F], NumberFieldJacobianBound model F ∧ Northcott model F) ∧
  (∀ num : ℕ, model.quote num = (num : model.N)) ∧
  (∀ left right : ℕ, model.quote (left,right) = model.pair (model.quote left) (model.quote right))

def events : Event valid :=
  (basic Context).and ((nf F).and (laws.and
    ((transfer_of_integerJacobianBound Jacobian.integer_jacobian_bound Context F).and
      (quote_nat.and (quote_prod ℕ ℕ)))))

theorem test_eq (model : ManySortedModel Context) (hv : valid model) (arity degree trial : ℕ) :
    model.test fails (arity,degree) trial = bad model arity degree trial := by
  rw [test,hv.2.2.2.2.2,hv.2.2.2.2.1,hv.2.2.2.2.1,hv.2.2.2.2.1]
  rfl

def request : Request (fun pair => 2 ≤ pair.1) fails where
  U := valid
  evt := events
  ready := by
    rintro ⟨arity,degree⟩ hm
    refine ⟨Set.univ, ?_, ?_⟩
    · intro model hv hall
      have := hv.1
      have := hv.2.1
      exact impossible hv.2.2.1 hv.2.2.2.1.1 degree hm fun trial =>
        (test_eq model hv arity degree trial).mp (hall trial (Set.mem_univ _))
    · intro left _ right _
      refine ⟨max left right, Set.mem_univ _, ?_⟩
      intro model hv hbad
      have := hv.1
      rw [test_eq model hv] at hbad
      rw [test_eq model hv,test_eq model hv]
      exact ⟨hv.2.2.1.down _ _ _ _ (Nat.cast_le.mpr (le_max_left ..)) hbad,
        hv.2.2.1.down _ _ _ _ (Nat.cast_le.mpr (le_max_right ..)) hbad⟩

def queryLabel : Label Context := .sym (.arr (.quote (ℕ × ℕ)) (.arr (.quote ℕ) .prop))
  (.atom 47447483829904575266484193) fails

def sumLabel : Label Context := .sym (.arr SeqF SeqF) (.atom 7201910) weighted

def insertLabel (label : Label Context) (rest : ℕ → Label Context) (key : ℕ) : Label Context :=
  Bool.rec (motive := fun _ => Label Context) (rest key) label (key == label.key)

def dictionary : ℕ → Label Context :=
  insertLabel queryLabel (insertLabel sumLabel
    (insertLabel (.sort (.arr SeqF SeqF)) Product.table))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
theorem consistent : Traceable request.trail := by
  refine ⟨dictionary,?_⟩
  rfl

def enlarge (pair : ℕ × ℕ) := (max pair.1 2,pair.2)

def cutoff (pair : ℕ × ℕ) : ℕ :=
  (request.cfg.solve (enlarge pair)).get (request.halts _ (le_max_right ..))

theorem cutoff_mem (pair : ℕ × ℕ) (hm : 2 ≤ pair.1) : cutoff pair ∈ request.cfg.solve pair := by
  have heq : enlarge pair = pair := by simp [enlarge,max_eq_left hm]
  have h : cutoff pair ∈ request.cfg.solve (enlarge pair) :=
    Part.get_mem (request.halts (enlarge pair) (le_max_right ..))
  rw [heq] at h
  exact h

theorem computable_cutoff : Computable cutoff := by
  have henlarge : Computable enlarge :=
    (Primrec.nat_max.comp Primrec.fst (.const 2)).to_comp.pair Computable.snd
  exact (request.cfg.solve_partrec.comp henlarge).of_eq_tot fun pair =>
    Part.get_mem (request.halts (enlarge pair) (le_max_right ..))

theorem sufficient (arity degree : ℕ) (hm : 2 ≤ arity) :
    ∀ ctx, ¬fails ctx (arity,degree) (cutoff (arity,degree)) :=
  request.sound consistent (arity,degree) _ (cutoff_mem (arity,degree) hm)

end Anon13Zeros.Search
