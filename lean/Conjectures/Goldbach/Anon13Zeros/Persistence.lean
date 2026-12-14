import Conjectures.Goldbach.Anon13Zeros.SearchLaws
import Conjectures.Goldbach.Anon13Zeros.Rigidity

noncomputable section

namespace Anon13Zeros.Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Product (Context F SeqF point budget sumH)
open OAI.NumberTheory.EffectiveVojta.Transfer

variable {model : ManySortedModel Context} [model.Basic] [model.NumberFieldTheory F]
variable {arity : ℕ} (rules : Laws model)

def vector (model : ManySortedModel Context) (count : ℕ) (idx : Fin count) :=
  point model (idx.val : model.N)

include rules

omit [model.NumberFieldTheory F] in
theorem interpolate (vals : Fin arity → model.ty F) (part : Finset (Fin arity)) :
    ∃ mask : model.ty SeqF, ∀ idx ∈ part, mask (idx.val : model.N) = vals idx := by
  induction part using Finset.induction_on with
  | empty => exact ⟨point model,by simp⟩
  | @insert idx part hidx ih =>
    obtain ⟨mask,hm⟩ := ih
    obtain ⟨out,hout,hrest⟩ := rules.update mask (idx.val : model.N) (vals idx)
    refine ⟨out,?_⟩
    intro pos hpos
    rcases Finset.mem_insert.mp hpos with rfl | hin
    · exact hout
    have hne : pos ≠ idx := fun he => hidx (he ▸ hin)
    exact (hrest _ (fun he => hne (Fin.ext (Nat.cast_injective (R := model.N) he)))).trans
      (hm pos hin)

omit [model.NumberFieldTheory F] in
theorem total_vector (count : ℕ) :
    sumH model (count : model.N) = ∑ idx, model.height (vector model count idx) := by
  induction count with
  | zero => simp [rules.sumZero]
  | succ count ih =>
    rw [Nat.cast_add, Nat.cast_one, rules.sumStep, Fin.sum_univ_castSucc, ih]
    rfl

theorem masked_vector (mask : model.ty SeqF) (count : ℕ) :
    masked model mask (count : model.N) = ∑ idx : Fin count,
      mask (idx.val : model.N) * vector model count idx := by
  induction count with
  | zero => simp [rules.maskZero]
  | succ count ih =>
    rw [Nat.cast_add, Nat.cast_one, rules.maskStep, Fin.sum_univ_castSucc, ih]
    rfl

theorem minimal_vector (hm : 2 ≤ arity) (hfirst : point model 0 = 1)
    (hnz : ∀ idx, vector model arity idx ≠ 0)
    (htest : ∀ mask : model.ty SeqF, (∀ idx, idx < (arity : model.N) → mask idx = 0 ∨ mask idx = 1) →
      (masked model mask (arity : model.N) = 0 ↔ ∀ idx, idx < (arity : model.N) → mask idx = mask 0)) :
    Minimal (vector model arity) := by
  classical
  let first : Fin arity := ⟨0,by omega⟩
  have test (vals : Fin arity → model.ty F) (hvals : ∀ idx, vals idx = 0 ∨ vals idx = 1) :
      (∑ idx, vals idx * vector model arity idx) = 0 ↔ ∀ idx, vals idx = vals first := by
    obtain ⟨mask,hmask⟩ := interpolate rules vals Finset.univ
    have he (idx) := hmask idx (Finset.mem_univ _)
    have hf : mask 0 = vals first := by simpa only [first,Nat.cast_zero] using he first
    have hb (idx) (hi : idx < (arity : model.N)) : mask idx = 0 ∨ mask idx = 1 := by
      obtain ⟨num,rfl⟩ := model.exists_natCast_of_le hi.le
      rw [he ⟨num,Nat.cast_lt.mp hi⟩]
      exact hvals _
    have hiff := htest mask hb
    rw [masked_vector rules, hf] at hiff
    simp_rw [he] at hiff
    rw [hiff]
    constructor
    · intro hall idx
      rw [← he idx]
      exact hall _ (Nat.cast_lt.mpr idx.isLt)
    · intro hall idx hi
      obtain ⟨num,rfl⟩ := model.exists_natCast_of_le hi.le
      exact (he ⟨num,Nat.cast_lt.mp hi⟩).trans (hall _)
  refine ⟨hm,⟨first, by simp [first,vector,hfirst]⟩,hnz,?_,?_⟩
  · simpa using (test (fun _ => 1) (fun _ => Or.inr rfl)).mpr (fun _ => rfl)
  · intro part hpart hne hz
    let vals := fun idx => if idx ∈ part then (1 : model.ty F) else 0
    have hall := (test vals (by intro idx; unfold vals; split <;> simp)).mp (by
      simpa [vals,ite_mul,← Finset.sum_filter] using hz)
    obtain ⟨idx,hidx⟩ := hpart
    apply hne
    apply Finset.eq_univ_of_forall
    intro pos
    by_contra hp
    have he := (hall pos).trans (hall idx).symm
    simp [vals,hp,hidx] at he

theorem impossible (jac : NumberFieldJacobianBound model F) (degree : ℕ) (hm : 2 ≤ arity)
    (hall : ∀ trial : ℕ, bad model arity degree trial) : False := by
  obtain ⟨hdegree,hq,hfirst,hcover,htest,_⟩ := rules.extract _ _ _ (hall 0)
  have hc (idx : Fin arity) := hcover (idx.val : model.N) (Nat.cast_lt.mpr idx.isLt)
  have hmin := minimal_vector rules hm hfirst (fun idx => (hc idx).1) htest
  apply no_unbounded_sum jac ⟨degree,hdegree⟩ _ hmin _ hq (fun idx => (hc idx).2)
  intro trial
  have hfail := (rules.extract _ _ _ (hall trial)).2.2.2.2.2
  rwa [total_vector rules,model.ofNat_natCast] at hfail

end Anon13Zeros.Search
