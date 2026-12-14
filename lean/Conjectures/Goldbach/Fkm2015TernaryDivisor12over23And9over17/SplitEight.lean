import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.DiffSocle
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.OverFrob
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.DiskClass
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Radius

/-!
# Semisimplicity from complements of Frobenius-stable subspaces

This generalizes the argument of Dwork.Birch.semisimple_of_no_fixed in
FriedlanderIwaniec1985Tau3Ap58over115.DiffSocle. Here invariants need
complements for the differential operator only. The complement is not
required to be stable under Frobenius.

Take a maximal submodule disjoint from a given submodule. Their sum W is
essential. A Frobenius-stable submodule U contained in W with maximal rank
must be the whole space. Otherwise its complement forces W to contain all
the minimal extensions of U. Their sum is Frobenius-stable and larger.
-/

noncomputable section
namespace Dwork.FKM
open Module

section
variable {K L M : Type*} [Field K] [Field L] [Algebra K L]
    {D : Derivation K L L} [AddCommGroup M] [Module L M] [FiniteDimensional L M]
    {dM : DiffMod K L D M}

private theorem maximal_subspace (P : DiffSubmodule dM → Prop) (h₀ : P ⊥) :
    ∃ U : DiffSubmodule dM, P U ∧ ∀ V, P V → U ≤ V → U = V := by
  classical
  let Q (i : ℕ) := ∃ V, P V ∧ finrank L V.toSubmodule = i
  have hQ : Q 0 := ⟨⊥, h₀, by simp⟩
  obtain ⟨U, hU, hr⟩ := Nat.findGreatest_spec (Nat.zero_le (finrank L M)) hQ
  refine ⟨U, hU, fun V hV hle => DiffSubmodule.ext ?_⟩
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [hr]
  exact Nat.le_findGreatest (P := Q) V.toSubmodule.finrank_le ⟨V, hV, rfl⟩

private def Essential (W : DiffSubmodule dM) : Prop :=
  ∀ V : DiffSubmodule dM, W ⊓ V = ⊥ → V = ⊥

private theorem essential_sum (N : DiffSubmodule dM) :
    ∃ V : DiffSubmodule dM, N ⊓ V = ⊥ ∧ Essential (N ⊔ V) := by
  obtain ⟨V, hV, hmax⟩ := maximal_subspace (fun V => N ⊓ V = ⊥) (by simp)
  refine ⟨V, hV, fun W hW => ?_⟩
  have hg : N ⊓ (V ⊔ W) = ⊥ := by
    have hd : Disjoint (N.toSubmodule ⊔ V.toSubmodule) W.toSubmodule :=
      disjoint_iff.mpr (congrArg DiffSubmodule.toSubmodule hW)
    have he : (V.toSubmodule ⊔ W.toSubmodule) ⊓ (N.toSubmodule ⊔ V.toSubmodule) =
        V.toSubmodule := by
      rw [sup_inf_assoc_of_le _ le_sup_right, disjoint_iff.mp hd.symm, sup_bot_eq]
    apply DiffSubmodule.ext
    refine bot_unique ?_
    change N.toSubmodule ⊓ (V.toSubmodule ⊔ W.toSubmodule) ≤ ⊥
    have he' : N.toSubmodule ⊓ V.toSubmodule = ⊥ := congrArg DiffSubmodule.toSubmodule hV
    refine le_trans (le_inf inf_le_left ?_) he'.le
    exact le_trans (le_inf inf_le_right (le_trans inf_le_left le_sup_left)) he.le
  have hvw : V = V ⊔ W := hmax _ hg le_sup_left
  have hw : W ≤ V := hvw.symm ▸ le_sup_right
  refine bot_unique ?_
  exact le_trans (le_inf (hw.trans le_sup_right) le_rfl) hW.le

omit [FiniteDimensional L M] in
private theorem strict_intersection {U V C W : DiffSubmodule dM}
    (hW : Essential W) (hUW : U ≤ W) (hUC : IsCompl U C) (hlt : U < V) :
    U < V ⊓ W := by
  refine lt_of_le_of_ne (le_inf hlt.le hUW) ?_
  intro he
  have hvc : V ⊓ C = ⊥ := by
    apply hW
    rw [← inf_assoc, inf_comm W V, ← he, hUC.inf_eq_bot]
  have hsup := congrArg DiffSubmodule.toSubmodule hUC.sup_eq_top
  change U.toSubmodule ⊔ C.toSubmodule = ⊤ at hsup
  have hbot : V.toSubmodule ⊓ C.toSubmodule = ⊥ := congrArg DiffSubmodule.toSubmodule hvc
  have hull := sup_inf_assoc_of_le C.toSubmodule
    (show U.toSubmodule ≤ V.toSubmodule from hlt.le)
  rw [hsup, top_inf_eq, inf_comm, hbot, sup_bot_eq] at hull
  exact hlt.ne (DiffSubmodule.ext hull.symm)

private theorem maximal_fixed_top (F : M → M)
    (h₀ : F 0 = 0) (hadd : ∀ x y, F (x + y) = F x + F y)
    (him : ∀ U : DiffSubmodule dM, ∃ V : DiffSubmodule dM,
      V.toSubmodule = Submodule.span L (F '' (U.toSubmodule : Set M)) ∧
      finrank L V.toSubmodule = finrank L U.toSubmodule)
    (hsplit : ∀ U : DiffSubmodule dM, (∀ x ∈ U.toSubmodule, F x ∈ U.toSubmodule) →
      ∃ C : DiffSubmodule dM, IsCompl U C)
    {W : DiffSubmodule dM} (hW : Essential W) : W = ⊤ := by
  classical
  let P (U : DiffSubmodule dM) := U ≤ W ∧ ∀ x ∈ U.toSubmodule, F x ∈ U.toSubmodule
  have hp : P ⊥ := ⟨bot_le, by simp [h₀]⟩
  obtain ⟨U, ⟨hUW, hfix⟩, hmax⟩ := maximal_subspace P hp
  by_cases hu : U = ⊤
  · exact top_unique (hu ▸ hUW)
  obtain ⟨C, hc⟩ := hsplit U hfix
  let Q (i : ℕ) := ∃ V : DiffSubmodule dM, U < V ∧ finrank L V.toSubmodule = i
  have hQ : ∃ i, Q i := ⟨_, ⊤, lt_top_iff_ne_top.mpr hu, rfl⟩
  let d := Nat.find hQ
  let J := {V : DiffSubmodule dM // U < V ∧ finrank L V.toSubmodule = d}
  let T : J → Submodule L M := fun j => j.val.toSubmodule
  let S := ⨆ j, T j
  have hdS : ∀ x ∈ S, dM.nabla x ∈ S := by
    intro x hx
    refine Submodule.iSup_induction T (motive := fun y => dM.nabla y ∈ S) hx
      (fun j y hy => (le_iSup T j) (j.val.nabla_mem hy)) ?_ ?_
    · rw [map_zero]; exact S.zero_mem
    · intro y z hy hz
      rw [map_add]; exact S.add_mem hy hz
  let V : DiffSubmodule dM := ⟨S, fun _ => hdS _⟩
  have hUV : U < V := by
    obtain ⟨V₀, hlt, he⟩ := Nat.find_spec hQ
    exact hlt.trans_le (show V₀ ≤ V from le_iSup T ⟨V₀, hlt, he⟩)
  have hVW : V ≤ W := by
    change S ≤ W.toSubmodule
    refine iSup_le fun j => ?_
    have hi := strict_intersection hW hUW hc j.property.1
    have he : j.val ⊓ W = j.val := by
      apply DiffSubmodule.ext
      refine Submodule.eq_of_le_of_finrank_le inf_le_left (j.property.2.le.trans ?_)
      exact Nat.find_min' hQ ⟨_, hi, rfl⟩
    exact (show j.val ≤ W from he.ge.trans inf_le_right)
  have hUspan : Submodule.span L (F '' (U.toSubmodule : Set M)) = U.toSubmodule := by
    obtain ⟨U', he, hd⟩ := him U
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hfix x hx)
    · exact he ▸ hd
  have hFS : ∀ x ∈ S, F x ∈ S := by
    intro x hx
    refine Submodule.iSup_induction T (motive := fun y => F y ∈ S) hx ?_ ?_ ?_
    · intro j y hy
      obtain ⟨Y, he, hr⟩ := him j.val
      have hUY : U < Y := by
        have hl : U ≤ Y := by
          change U.toSubmodule ≤ Y.toSubmodule
          rw [he]
          exact hUspan.ge.trans (Submodule.span_mono (Set.image_mono j.property.1.le))
        refine lt_of_le_of_ne hl ?_
        intro h
        have hstrict := Submodule.finrank_lt_finrank_of_lt
          (show U.toSubmodule < j.val.toSubmodule from j.property.1)
        exact hstrict.ne ((congrArg (fun W : DiffSubmodule dM => finrank L W.toSubmodule) h).trans hr)
      have hh : F y ∈ Y.toSubmodule := by
        rw [he]
        exact Submodule.subset_span ⟨y, hy, rfl⟩
      exact (le_iSup T ⟨Y, hUY, hr.trans j.property.2⟩) hh
    · rw [h₀]; exact S.zero_mem
    · intro y z hy hz
      rw [hadd]; exact S.add_mem hy hz
  exact (hUV.ne (hmax V ⟨hVW, hFS⟩ hUV.le)).elim

theorem semisimple_of_fixed_complements (F : M → M)
    (h₀ : F 0 = 0) (hadd : ∀ x y, F (x + y) = F x + F y)
    (him : ∀ U : DiffSubmodule dM, ∃ V : DiffSubmodule dM,
      V.toSubmodule = Submodule.span L (F '' (U.toSubmodule : Set M)) ∧
      finrank L V.toSubmodule = finrank L U.toSubmodule)
    (hsplit : ∀ U : DiffSubmodule dM, (∀ x ∈ U.toSubmodule, F x ∈ U.toSubmodule) →
      ∃ C : DiffSubmodule dM, IsCompl U C) :
    IsDiffSemisimple dM := by
  intro N
  obtain ⟨V, hV, hW⟩ := essential_sum N
  exact ⟨V, hV, maximal_fixed_top F h₀ hadd him hsplit hW⟩

end
end Dwork.FKM

end

/-!
# Extending subspaces along a field homomorphism

Write a pivot basis over the smaller field. Its pivot identity persists
over the larger field, so extending a subspace preserves its dimension.
This works also for a non-surjective Frobenius endomorphism.
-/

noncomputable section
namespace Dwork.FKM

open Module
open scoped Matrix

section
variable {K L : Type*} [Field K] [Field L] {n : ℕ}

def spanImage (φ : K →+* L) (W : Submodule K (Fin n → K)) : Submodule L (Fin n → L) :=
  Submodule.span L ((fun v => φ ∘ v) '' (W : Set _))

theorem finrank_spanImage (φ : K →+* L) (W : Submodule K (Fin n → K)) :
    finrank L (spanImage φ W) = finrank K W := by
  let d := finrank K W
  obtain ⟨I, M, hcols, hsub, hrep⟩ := exists_pivot_basis_matrix W (d := d) rfl
  let X : Fin d → Fin n → L := fun j i => φ (M i j)
  have hi : LinearIndependent L X := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hij (j : Fin d) : X j (I i) = if i = j then 1 else 0 := by
      have he := congrFun (congrFun hsub i) j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at he
      simp [X, he]
    simpa [Finset.sum_apply, Pi.smul_apply, hij] using congrFun hf (I i)
  have he : spanImage φ W = Submodule.span L (Set.range X) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, hv, rfl⟩
      have hx : φ ∘ v = ∑ j, φ (v (I j)) • X j := by
        ext i
        have hz := congrArg φ (congrFun (hrep v hv) i)
        simpa [Matrix.mulVec, dotProduct, X, Finset.sum_apply, mul_comm] using hz
      change φ ∘ v ∈ Submodule.span L (Set.range X)
      rw [hx]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, hcols j, rfl⟩)
  rw [he, finrank_span_eq_card hi, Fintype.card_fin]

theorem isCompl_spanImage (φ : K →+* L) {U V : Submodule K (Fin n → K)} (hc : IsCompl U V) :
    IsCompl (spanImage φ U) (spanImage φ V) := by
  have ht : spanImage φ (⊤ : Submodule K (Fin n → K)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_spanImage, finrank_top, finrank_fin_fun, finrank_fin_fun]
  have hs : spanImage φ U ⊔ spanImage φ V = ⊤ := by
    apply top_unique
    rw [← ht, ← hc.sup_eq_top]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    exact Submodule.mem_sup.mpr ⟨φ ∘ x, Submodule.subset_span ⟨x, hx, rfl⟩, φ ∘ y,
      Submodule.subset_span ⟨y, hy, rfl⟩, by ext; simp⟩
  refine ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp ?_), codisjoint_iff.mpr hs⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (spanImage φ U) (spanImage φ V)
  rw [hs, finrank_top, finrank_spanImage, finrank_spanImage,
    Submodule.finrank_add_eq_of_isCompl hc, finrank_fin_fun, finrank_fin_fun] at h
  omega

theorem fwd_rank (σ : L →+* L) (A : Matrix (Fin n) (Fin n) L) (hA : IsUnit A.det)
    (W : Submodule L (Fin n → L)) :
    finrank L (Submodule.span L ((fun x => A⁻¹ *ᵥ (σ ∘ x)) '' (W : Set _))) = finrank L W := by
  have hinj : Function.Injective A⁻¹.mulVecLin := by
    intro x y h
    have hh := congrArg (A *ᵥ ·) h
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA,
      Matrix.one_mulVec] using hh
  have he := (Submodule.equivMapOfInjective _ hinj (spanImage σ W)).finrank_eq.symm
  rw [finrank_spanImage, spanImage, Submodule.map_span, Set.image_image] at he
  exact he

end

theorem stable_span {K L M : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup M] [Module L M] {D : Derivation K L L}
    (dM : DiffMod K L D M) {A : Set M}
    (h : ∀ x ∈ A, dM.nabla x ∈ Submodule.span L A) :
    ∀ x ∈ Submodule.span L A, dM.nabla x ∈ Submodule.span L A := by
  intro x hx
  let W := Submodule.span L A
  refine Submodule.span_induction (p := fun y _ => dM.nabla y ∈ W) h ?_ ?_ ?_ hx
  · rw [map_zero]; exact W.zero_mem
  · intro y z _ _ hy hz
    rw [map_add]; exact W.add_mem hy hz
  · intro a y hy hd
    rw [dM.leibniz]
    exact W.add_mem (W.smul_mem _ hy) (W.smul_mem _ hd)

end Dwork.FKM

end

/-!
# Semisimplicity via the Frobenius intertwiner

The connection calculation adapts Dwork.Birch.semisimple_of_no_intertwined in
FriedlanderIwaniec1985Tau3Ap58over115.OverFrob, following Google DeepMind
formal-papers (Apache-2.0). The hypothesis on the fixed spaces is weakened
to existence of a differential complement.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/FrobeniusDescent.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section
namespace Dwork.FKM
open Birch
open scoped Matrix

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

theorem semisimple_of_complement_intertwined
    {D : Derivation K L L} (G A : Matrix (Fin n) (Fin n) L)
    (σ : L →ₐ[K] L) (c : K)
    (hσ : ∀ x, D (σ x) = c • σ (D x))
    (hA : IsUnit A.det)
    (hode : A.map D + c • (G.map σ * A) = A * G)
    (hfixed : ∀ W : Submodule L (Fin n → L),
      (∀ v ∈ W, (fun i => D (v i) + (G *ᵥ v) i) ∈ W) →
      (∀ x ∈ W, A⁻¹ *ᵥ (σ ∘ x) ∈ W) →
      ∃ V : Submodule L (Fin n → L), IsCompl W V ∧
        ∀ v ∈ V, (fun i => D (v i) + (G *ᵥ v) i) ∈ V) :
    IsDiffSemisimple (DiffMod.ofMatrix D (-G)) := by
  let F : (Fin n → L) → Fin n → L := fun x => A⁻¹ *ᵥ (σ ∘ x)
  have hF : ∀ x, A *ᵥ F x = σ ∘ x := fun x => by
    simp only [F, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  let dM := DiffMod.ofMatrix D (-G)
  have hconn : ∀ x,
      A *ᵥ (dM.nabla x) =
        (fun i => D ((A *ᵥ x) i)) + c • (G.map σ *ᵥ (A *ᵥ x)) := by
    intro x
    dsimp only [dM]
    rw [nabla_neg_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hode,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, deriv_mulVec]
    abel
  have hD : ∀ x, dM.nabla (F x) = (algebraMap K L c) • F (dM.nabla x) := by
    intro x
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr hA)
    rw [hconn, Matrix.mulVec_smul, hF, hF]
    dsimp only [dM]
    rw [nabla_neg_eq]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply]
    simp only [smul_eq_mul, Function.comp_apply, Pi.add_apply, hσ,
      Matrix.mulVec, dotProduct, Matrix.map_apply, map_add, map_sum, map_mul,
      Algebra.smul_def, mul_add]
  refine semisimple_of_fixed_complements F ?_ ?_ ?_ ?_
  · have hzero : σ ∘ (0 : Fin n → L) = 0 := by ext; simp
    rw [show F 0 = A⁻¹ *ᵥ (σ ∘ (0 : Fin n → L)) from rfl, hzero, Matrix.mulVec_zero]
  · intro x y
    have he : σ ∘ (x+y) = σ ∘ x + σ ∘ y := by ext; simp
    simp only [F, he, Matrix.mulVec_add]
  · intro U
    let Y := Submodule.span L (F '' (U.toSubmodule : Set _))
    have hy : ∀ x ∈ Y, dM.nabla x ∈ Y := by
      refine stable_span dM ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [hD]
      exact Y.smul_mem _ (Submodule.subset_span ⟨_, U.nabla_mem hx, rfl⟩)
    exact ⟨⟨Y, fun _ => hy _⟩, rfl, fwd_rank σ.toRingHom A hA U.toSubmodule⟩
  · intro U hf
    have hu : ∀ x ∈ U.toSubmodule, (fun i => D (x i) + (G *ᵥ x) i) ∈ U.toSubmodule := by
      intro x hx
      have h := U.nabla_mem hx
      rw [nabla_neg_eq] at h
      exact h
    obtain ⟨V, hc, hV⟩ := hfixed U.toSubmodule hu hf
    have hv : ∀ x ∈ V, (DiffMod.ofMatrix D (-G)).nabla x ∈ V := by
      intro x hx
      rw [nabla_neg_eq]
      exact hV x hx
    exact ⟨⟨V, fun _ => hv _⟩, (DiffSubmodule.isCompl_iff_toSubmodule _ _).mpr hc⟩

end Dwork.FKM

end

/-!
# A horizontal pairing splits the disk connection

Take the right orthogonal of a stable subspace. A nonzero intersection
would be stable and would force both subspaces to be equal, of rank four.
Symmetry of the pairing is not needed.
-/

noncomputable section
namespace Dwork.FKM

open Module LinearMap.BilinForm
open scoped Matrix

section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

private lemma deriv_pair (D : Derivation K L L) (G J : Matrix (Fin n) (Fin n) L)
    (h : J.map D = G.transpose * J + J * G) (x y : Fin n → L) :
    D (J.toBilin' x y) =
      J.toBilin' ((fun i => D (x i)) + G *ᵥ x) y +
      J.toBilin' x ((fun i => D (y i)) + G *ᵥ y) := by
  have hd (u v : Fin n → L) : D (u ⬝ᵥ v) =
      (fun i => D (u i)) ⬝ᵥ v + u ⬝ᵥ (fun i => D (v i)) := by
    simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.toBilin'_apply', hd, Birch.deriv_mulVec, h, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  rw [Matrix.dotProduct_mulVec x G.transpose, Matrix.vecMul_transpose]
  abel

private lemma stable_orthogonal (D : Derivation K L L) (G J : Matrix (Fin n) (Fin n) L)
    (h : J.map D = G.transpose * J + J * G) (W : Submodule L (Fin n → L))
    (hw : ∀ x ∈ W, (fun i => D (x i) + (G *ᵥ x) i) ∈ W) :
    ∀ y ∈ J.toBilin'.orthogonal W, (fun i => D (y i) + (G *ᵥ y) i) ∈ J.toBilin'.orthogonal W := by
  intro y hy
  rw [mem_orthogonal_iff] at hy ⊢
  intro x hx
  have hxy := deriv_pair D G J h x y
  rw [hy x hx, map_zero, hy ((fun i => D (x i)) + G *ᵥ x) (hw x hx), zero_add] at hxy
  exact hxy.symm

end

section

variable {p : ℕ} [Fact p.Prime] {r : PosReal}

theorem exists_disk_complement (G J : Matrix (Fin 8) (Fin 8) (TateDisk p r))
    (hJ : J.det ≠ 0)
    (hD : J.map TateDisk.D = G.transpose * J + J * G)
    (hsep : Separated G) (W : Submodule (FractionRing (TateDisk p r))
      (Fin 8 → FractionRing (TateDisk p r))) (hw : Stable G W) :
    ∃ V, IsCompl W V ∧ Stable G V := by
  let K := FractionRing (TateDisk p r)
  let φ := algebraMap (TateDisk p r) K
  let D := fractionRingDeriv (tateDiskDeriv p r)
  let V := (J.map φ).toBilin'.orthogonal W
  have hφ : (J.map φ).det ≠ 0 := by
    have hh := (map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr hJ
    rw [RingHom.map_det] at hh
    exact hh
  have he : (J.map φ).map D = (G.map φ).transpose * J.map φ + J.map φ * G.map φ := by
    have he₁ : (J.map φ).map D = (J.map TateDisk.D).map φ := by
      ext i j
      exact fractionRingDeriv_algebraMap (tateDiskDeriv p r) (J i j)
    rw [he₁, hD, Matrix.map_add φ (map_add φ), Matrix.map_mul, Matrix.map_mul,
      Matrix.transpose_map]
  have hv : Stable G V := stable_orthogonal D _ _ he W hw
  have hd : finrank K V = 8 - finrank K W := by
    have hh := finrank_orthogonal (nondegenerate_toBilin'_of_det_ne_zero' _ hφ) W
    rwa [finrank_fin_fun] at hh
  dsimp only [K] at hd
  refine ⟨V, (Submodule.isCompl_iff_disjoint _ _ ?_).mpr ?_, hv⟩
  · rw [finrank_fin_fun]
    omega
  · rw [disjoint_iff]
    by_contra h
    have hW₀ : W ≠ ⊥ := fun he => h (by rw [he, bot_inf_eq])
    have hV₀ : V ≠ ⊥ := fun he => h (by rw [he, inf_bot_eq])
    have hW : W ≠ ⊤ := by
      intro ht
      rw [ht, finrank_top, finrank_fin_fun] at hd
      exact hV₀ (Submodule.finrank_eq_zero.mp hd)
    have hV : V ≠ ⊤ := by
      intro ht
      rw [ht, finrank_top, finrank_fin_fun] at hd
      exact hW₀ (Submodule.finrank_eq_zero.mp (by omega))
    have hi : Stable G (W ⊓ V) := fun x hx => ⟨hw x hx.1, hv x hx.2⟩
    have hEq := (hsep.2 _ _ h hW hi hw inf_le_left).symm.trans
      (hsep.2 _ _ h hV hi hv inf_le_right)
    rw [← hEq] at hd
    exact hsep.1 W hW₀ hW hw (by omega)

end
end Dwork.FKM

end

/-!
# Semisimplicity for a separated rank-eight disk connection

The private scalar and radius computations are adapted from
FriedlanderIwaniec1985Tau3Ap58over115.Radius and use the Frobenius descent
of Google DeepMind formal-papers (Apache-2.0).
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/FrobeniusDescent.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE

Here we descend an entire pivot basis. This allows a differential
complement over the disk to be extended back to the overconvergent field.
-/

noncomputable section
namespace Dwork.FKM

open Birch
open scoped Matrix

section
variable {p n d : ℕ} [Fact p.Prime] {r : PosReal}

private lemma unit_intertwined_formal (hr : 1 < r.1)
    (A : Matrix (Fin n) (Fin n) (TateDisk p r)) (I : Fin d → Fin n)
    (M : Matrix (Fin n) (Fin d) (OverconvergentField p))
    (hu : IsUnit (((A.map (ofTateDiskField (p := p) hr)) * M).submatrix I id).det)
    (he : M.map (frobOver p) = ((A.map (ofTateDiskField (p := p) hr)) * M) *
      (((A.map (ofTateDiskField (p := p) hr)) * M).submatrix I id)⁻¹) :
    ∀ i c, toFormalField p (M i c) ∈ Set.range (tateFracToFormal p (PosReal.pow r p)) := by
  let φ := toFormalField p
  let P := A.map (ofTateDiskField (p := p) hr) * M
  let Q := P.submatrix I id
  let R := A.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
    (TateDisk.toPowerSeries g)) * M.map φ
  have hP : P.map φ = R := by
    have hA : (A.map (ofTateDiskField (p := p) hr)).map φ =
        A.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
          (TateDisk.toPowerSeries g)) := by
      ext i j
      exact toFormalField_ofTateDiskField hr (A i j)
    dsimp only [P, R]
    rw [Matrix.map_mul, hA]
  have hQ : Q.map φ = R.submatrix I id := by rw [← hP]; rfl
  have hm : (Q.map φ) * (Q⁻¹.map φ) = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv Q hu]
    ext i j
    simp [Matrix.one_apply]
  refine boost_intertwined hr A I M ?_ ?_
  · change IsUnit (R.submatrix I id).det
    rw [← hQ]
    have hdet := (AlgHom.map_det φ Q).symm
    change IsUnit (φ.mapMatrix Q).det
    rw [hdet]
    exact hu.map φ
  · change (M.map φ).map (frobFormal p) = R * (R.submatrix I id)⁻¹
    have he' : (M.map φ).map (frobFormal p) = (M.map (frobOver p)).map φ := by
      ext i j
      exact (toFormalField_frobOver (M i j)).symm
    rw [he', he]
    change (P * Q⁻¹).map φ = R * (R.submatrix I id)⁻¹
    rw [Matrix.map_mul, hP, ← hQ, Matrix.inv_eq_right_inv hm]

private def toOver (p : ℕ) [Fact p.Prime] (hr : 1 < r.1) :
    FractionRing (TateDisk p r) →ₐ[ℂ_[p]] OverconvergentField p :=
  liftFractionAlgHom (ofTateDisk hr) (ofTateDisk_injective hr)

private lemma toOver_map (hr : 1 < r.1) (x : TateDisk p r) :
    toOver p hr (algebraMap (TateDisk p r) _ x) = ofTateDiskField (p := p) hr x :=
  liftFractionAlgHom_algebraMap (ofTateDisk hr) (ofTateDisk_injective hr) x

private lemma toOver_D (hr : 1 < r.1) (x : FractionRing (TateDisk p r)) :
    overconvergentFieldDeriv p (toOver p hr x) =
      toOver p hr (fractionRingDeriv (tateDiskDeriv p r) x) :=
  fractionRingDeriv_liftFractionAlgHom (D_R := tateDiskDeriv p r) (D_S := overconvergentDeriv p)
    (ofTateDisk hr) (ofTateDisk_injective hr) (overconvergentDeriv_ofTateDisk hr) x

private lemma toOver_formal (hr : 1 < r.1) (x : FractionRing (TateDisk p r)) :
    toFormalField p (toOver p hr x) = tateFracToFormal p r x := by
  obtain ⟨b, c, _, rfl⟩ := IsFractionRing.div_surjective (A := TateDisk p r) x
  simp only [map_div₀, toOver_map, toFormalField_ofTateDiskField, tateFracToFormal_algebraMap]

private lemma covariant_map (hr : 1 < r.1) (G : Matrix (Fin n) (Fin n) (TateDisk p r))
    (x : Fin n → FractionRing (TateDisk p r)) :
    (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p) hr)))).nabla (toOver p hr ∘ x) =
    toOver p hr ∘ (fun i => fractionRingDeriv (tateDiskDeriv p r) (x i) +
      (G.map (algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) *ᵥ x) i) := by
  rw [nabla_neg_eq]
  ext i
  simp only [Pi.add_apply, Function.comp_apply, toOver_D, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_add, map_sum, map_mul, toOver_map]

private lemma split_by_columns
    (hr : 1 < r.1) (G : Matrix (Fin n) (Fin n) (TateDisk p r))
    (hsplit : ∀ V : Submodule (FractionRing (TateDisk p r))
      (Fin n → FractionRing (TateDisk p r)), Stable G V → ∃ C, IsCompl V C ∧ Stable G C)
    (W : Submodule (OverconvergentField p) (Fin n → OverconvergentField p))
    (hW : ∀ v ∈ W, (fun i => overconvergentFieldDeriv p (v i) +
      (G.map (ofTateDiskField (p := p) hr) *ᵥ v) i) ∈ W)
    (I : Fin d → Fin n) (M : Matrix (Fin n) (Fin d) (OverconvergentField p))
    (hcols : ∀ c : Fin d, (fun i => M i c) ∈ W)
    (hrep : ∀ v ∈ W, v = M *ᵥ (v ∘ I))
    (hboost : ∀ i c, toFormalField p (M i c) ∈ Set.range (tateFracToFormal p r)) :
    ∃ V : Submodule (OverconvergentField p) (Fin n → OverconvergentField p), IsCompl W V ∧
      ∀ v ∈ V, (fun i => overconvergentFieldDeriv p (v i) +
        (G.map (ofTateDiskField (p := p) hr) *ᵥ v) i) ∈ V := by
  let K := FractionRing (TateDisk p r)
  let φ := toOver p hr
  let f : (Fin n → K) →ₛₗ[φ.toRingHom] (Fin n → OverconvergentField p) := {
    toFun := fun v => φ ∘ v
    map_add' := fun _ _ => by ext; simp
    map_smul' := fun _ _ => by ext; simp }
  let U := W.comap f
  have hU : Stable G U := by
    intro v hv
    change toOver p hr ∘ (fun i => fractionRingDeriv (tateDiskDeriv p r) (v i) +
      (G.map (algebraMap (TateDisk p r) K) *ᵥ v) i) ∈ W
    rw [← covariant_map, nabla_neg_eq]
    exact hW (φ ∘ v) hv
  have he : spanImage φ.toRingHom U = W := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    intro v hv
    have hv' : v = ∑ c, v (I c) • (fun i => M i c) := by
      ext i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun (hrep v hv) i
    rw [hv']
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    let x := fun i => (hboost i c).choose
    have hx : φ ∘ x = fun i => M i c := by
      ext i
      apply toFormalField_injective p
      rw [Function.comp_apply, toOver_formal]
      exact (hboost i c).choose_spec
    have hxu : x ∈ U := by
      change φ ∘ x ∈ W
      rw [hx]
      exact hcols c
    exact Submodule.subset_span ⟨x, hxu, hx⟩
  obtain ⟨C, hc, hC⟩ := hsplit U hU
  refine ⟨spanImage φ.toRingHom C, he ▸ isCompl_spanImage φ.toRingHom hc, ?_⟩
  let dM := DiffMod.ofMatrix (overconvergentFieldDeriv p)
    (-(G.map (ofTateDiskField (p := p) hr)))
  have hy : ∀ x ∈ spanImage φ.toRingHom C, dM.nabla x ∈ spanImage φ.toRingHom C := by
    refine stable_span dM ?_
    rintro _ ⟨x, hx, rfl⟩
    change dM.nabla (toOver p hr ∘ x) ∈ _
    dsimp only [dM]
    rw [covariant_map]
    exact Submodule.subset_span ⟨_, hC x hx, rfl⟩
  intro x hx
  have h := hy x hx
  dsimp only [dM] at h
  rw [nabla_neg_eq] at h
  exact h

end

theorem semisimple_of_separated {p : ℕ} [Fact p.Prime]
    {r_c : PosReal} (hr_c : 1 < r_c.1)
    (G : Matrix (Fin 8) (Fin 8) (TateDisk p (PosReal.pow r_c p)))
    (A_p : Matrix (Fin 8) (Fin 8) (TateDisk p r_c))
    (hAp0 : (A_p.map TateDisk.evalZero).det ≠ 0)
    (hFrob : ∀ i j, TateDisk.D (A_p i j) +
      (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G i k) * A_p k j =
      ∑ k, A_p i k * TateDisk.restrict (PosReal.le_pow hr_c.le (Fact.out : p.Prime).one_le)
        (G k j))
    (J : Matrix (Fin 8) (Fin 8) (TateDisk p (PosReal.pow r_c p)))
    (hJ : J.det ≠ 0)
    (hD : J.map TateDisk.D = G.transpose * J + J * G)
    (hsep : Separated G) :
    IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p)
        (PosReal.one_lt_pow hr_c (Fact.out : p.Prime).pos))))) := by
  have hp : p.Prime := Fact.out
  let hr₁ := PosReal.one_lt_pow hr_c hp.pos
  let A := A_p.map (ofTateDiskField (p := p) hr_c)
  have hA := unit_of_invertible_constant hr_c A_p hAp0
  refine semisimple_of_complement_intertwined _ A (frobOver p) (p : ℂ_[p])
    deriv_frobOver hA (over_frob_ode hr_c G A_p hFrob) ?_
  intro W hW hF
  let d := Module.finrank (OverconvergentField p) W
  obtain ⟨I, M, hcols, hsub, hrep⟩ := exists_pivot_basis_matrix W (d := d) rfl
  obtain ⟨hu, he⟩ := pivot_intertwined (frobOver p) A hA W hF I M hcols hsub hrep
  have hboost := unit_intertwined_formal hr_c A_p I M hu he
  exact split_by_columns hr₁ G (exists_disk_complement G J hJ hD hsep) W hW
    I M hcols hrep hboost

end Dwork.FKM

end
