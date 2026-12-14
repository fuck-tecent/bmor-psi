import Conjectures.Erdos.Ms19VojtaProductCount.Determinant
import Conjectures.Erdos.Ms19VojtaProductCount.Arithmetic
import Conjectures.Erdos.Ms19VojtaProductCount.TupleTransfer
import Mathlib.LinearAlgebra.Determinant
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_TheoryExtension

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Tuple Encoding

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u} (M : ManySortedModel C)
variable {I : Type} {d : ℕ} (e : I ≃ Fin d) {A : Fam C}

def idx (i : I) : M.N := (e i).val

class Packing (A : Fam C) : Prop where
  pack {I : Type} {d : ℕ} (e : I ≃ Fin d) (f : I → M.ty A) :
    ∃ g : M.ty (Fam.arr .nat A), ∀ i, g (idx M e i) = f i

def packing (A : Fam C) : ManySortedModel.Event (fun M => Packing M A) := by
  refine (ManySortedModel.pack_apply A).mono ?_
  intro M hp
  constructor
  intro I d e f
  let x := M.fn A ((OAI.NumberTheory.EffectiveVojta.Tag.atom 370129009567861742950073399)) (fun c => Classical.choice (A.nonempty c))
  refine ⟨M.pack x (fun j => f (e.symm j)), fun i => ?_⟩
  simpa [idx] using hp x (fun j => f (e.symm j)) (e i)

section
variable {M} [Packing M A]

def bundle (f : I → M.ty A) : M.ty (Fam.arr .nat A) := (Packing.pack e f).choose

theorem bundle_apply (f : I → M.ty A) (i : I) :
    bundle e f (idx M e i) = f i :=
  (Packing.pack e f).choose_spec i

end

variable [M.Basic]

theorem idx_lt (i : I) : idx M e i < d := Nat.cast_lt.mpr (e i).isLt

theorem idx_inj : Function.Injective (idx M e) := fun _ _ h =>
  e.injective (Fin.ext (Nat.cast_injective h))

theorem exists_idx {n : M.N} (h : n < d) : ∃ i, idx M e i = n := by
  obtain ⟨k, rfl⟩ := M.exists_natCast_of_le h.le
  refine ⟨e.symm ⟨k, Nat.cast_lt.mp h⟩, ?_⟩
  simp [idx]

theorem all_idx {P : M.N → Prop} (h : ∀ i, P (idx M e i)) :
    ∀ n < (d : M.N), P n := by
  intro n hn
  obtain ⟨i, rfl⟩ := exists_idx M e hn
  exact h i

variable {M} [Packing M .rat] [Packing M vec] [DetLaws M]

open Function

theorem det_bundle [Fintype I] [DecidableEq I] (A : I → I → M.Q) :
    det d (bundle e fun i => bundle e (A i)) = (Matrix.of A).det := by
  let D := fun B : I → I → M.Q => det d (bundle e fun i => bundle e (B i))
  have lin [DecidableEq I] (B : I → I → M.Q) (i : I) (x y : I → M.Q) (r s : M.Q) :
      D (update B i (r • x + s • y)) = r * D (update B i x) + s * D (update B i y) := by
    refine DetLaws.lin _ _ _ _ _ _ _ (idx_lt M e i) ?_ ?_
    · refine all_idx M e (fun k h => all_idx M e (fun j => ?_))
      have hk : k ≠ i := ne_of_apply_ne _ h
      simp [bundle_apply, hk]
    · refine all_idx M e (fun j => ?_)
      simp [bundle_apply]

  let alt : (I → M.Q) [⋀^I]→ₗ[M.Q] M.Q :=
    { toFun := D
      map_update_add' := by
        intro _ B i x y; simpa using lin B i x y 1 1
      map_update_smul' := by
        intro _ B i r x; simpa using lin B i x x r 0
      map_eq_zero_of_eq' := by
        intro B i k he h
        refine DetLaws.alt _ _ _ _ (idx_lt M e i) (idx_lt M e k)
          ((idx_inj M e).ne h) (all_idx M e (fun j => ?_))
        simp [bundle_apply, he] }
  have unit : alt (Pi.basisFun M.Q I) = 1 := by
    refine DetLaws.unit _ _ (all_idx M e (fun i => ?_))
      (all_idx M e (fun i => all_idx M e (fun j h => ?_)))
    · simp [bundle_apply]
    · have : i ≠ j := ne_of_apply_ne _ h
      simp [bundle_apply, this.symm]
  change alt A = _
  rw [alt.eq_smul_basis_det (Pi.basisFun M.Q I), unit, one_smul, Pi.basisFun_det]
  rfl

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
