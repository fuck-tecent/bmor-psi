import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups LinearAlgebra.Projectivization commutatorElement

namespace SelectionLeinster

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma f2_nonzero_eq_one {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide +kernel
  exact (h c).resolve_left hc

lemma sl2_transvection_commutator {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    ⁅(transvection hik (1 : ZMod 2) : SpecialLinearGroup ι (ZMod 2)),
      (transvection hkj (1 : ZMod 2) : SpecialLinearGroup ι (ZMod 2))⁆ =
        transvection hij (1 : ZMod 2) := by
  rw [commutatorElement_def, transvection_inv, transvection_inv]
  apply Subtype.ext
  simp only [coe_mul, transvection_coe, Matrix.transvection]
  simp [Matrix.add_mul, Matrix.mul_add, hij.symm, hik.symm, hkj.symm]
  ext a b
  simp only [Matrix.add_apply]
  ring_nf
  have h2 : (2 : ZMod 2) = 0 := by decide +kernel
  have h3 : (3 : ZMod 2) = 1 := by decide +kernel
  simp only [h2, h3, mul_zero, mul_one, add_zero]

lemma sl_f2_transvection_induction [Nontrivial ι]
    (P : SpecialLinearGroup ι (ZMod 2) → Prop) (M : SpecialLinearGroup ι (ZMod 2))
    (h1 : P 1)
    (htrans : ∀ (i j : ι) (hij : i ≠ j) (c : ZMod 2), P (transvection hij c))
    (hmul : ∀ A B, P A → P B → P (A * B)) : P M := by
  apply diagonal_transvection_induction' P M _ htrans hmul
  intro i j hij c hc
  have hc1 := f2_nonzero_eq_one hc
  have hd : diag2n hij c hc = 1 := by
    apply Subtype.ext
    simp [diag2n_coe, hc1, Matrix.diagonal_one]
  rw [hd]
  exact h1

lemma third_index (hcard : 3 ≤ Fintype.card ι) (i j : ι) :
    ∃ k : ι, k ≠ i ∧ k ≠ j := by
  classical
  have hsmall : (Finset.card ({i,j} : Finset ι)) < Finset.card (Finset.univ : Finset ι) := by
    have : Finset.card ({i,j} : Finset ι) ≤ 2 := by
      by_cases h : i = j <;> simp [h]
    simp only [Finset.card_univ]
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  exact ⟨k, by simpa using hk⟩

lemma sl_f2_commutator_eq_top [Nontrivial ι] (hcard : 3 ≤ Fintype.card ι) :
    commutator (SpecialLinearGroup ι (ZMod 2)) = ⊤ := by
  apply le_antisymm le_top
  intro M _
  apply sl_f2_transvection_induction (fun A => A ∈ commutator (SpecialLinearGroup ι (ZMod 2))) M
  · exact Subgroup.one_mem _
  · intro i j hij c
    by_cases hc : c = 0
    · simp [hc]
    · obtain ⟨k, hki, hkj⟩ := third_index hcard i j
      rw [f2_nonzero_eq_one hc, ← sl2_transvection_commutator hij hki.symm hkj]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · intro A B hA hB
    exact Subgroup.mul_mem _ hA hB

lemma sl_f2_iSup_lineStab [Nontrivial ι] :
    (⨆ p : ℙ (ZMod 2) (ι → ZMod 2), lineStab p.submodule) =
      (⊤ : Subgroup (SpecialLinearGroup ι (ZMod 2))) := by
  apply le_antisymm le_top
  intro M _
  apply sl_f2_transvection_induction
    (fun A => A ∈ (⨆ p : ℙ (ZMod 2) (ι → ZMod 2), lineStab p.submodule)) M
  · exact Subgroup.one_mem _
  · intro i j hij c
    have hv : (Pi.single i (1 : ZMod 2) : ι → ZMod 2) ≠ 0 :=
      Pi.single_ne_zero_iff.2 one_ne_zero
    apply le_iSup (fun p : ℙ (ZMod 2) (ι → ZMod 2) => lineStab p.submodule)
      (Projectivization.mk (ZMod 2) (Pi.single i 1) hv)
    simpa only [Projectivization.submodule_mk] using
      SL2Gen.transvection_mem_lineStab hij c
  · intro A B hA hB
    exact Subgroup.mul_mem _ hA hB

lemma psl_f2_iSup_iwasawaT [Nontrivial ι] :
    iSup (PSL.iwasawaT (F := ZMod 2) (ι := ι)) = ⊤ := by
  rw [show iSup (PSL.iwasawaT (F := ZMod 2) (ι := ι)) =
    Subgroup.map (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup ι (ZMod 2))))
      (⨆ p : ℙ (ZMod 2) (ι → ZMod 2), lineStab p.submodule) by
        rw [Subgroup.map_iSup]]
  rw [sl_f2_iSup_lineStab]
  exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

noncomputable def psl_f2_iwasawa [Nontrivial ι] :
    MulAction.IwasawaStructure (ProjectiveSpecialLinearGroup ι (ZMod 2))
      (ℙ (ZMod 2) (ι → ZMod 2)) where
  T := PSL.iwasawaT
  is_comm p := by
    have hSL : IsMulCommutative (lineStab (F := ZMod 2) (ι := ι) p.submodule) := by
      rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
      exact lineStab_isMulCommutative_of_span p.rep
    exact Subgroup.map_isMulCommutative _ _
  is_conj g p := by
    obtain ⟨gSL, rfl⟩ := QuotientGroup.mk_surjective g
    rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
    change Subgroup.map _ _ = _
    rw [PSL.smul_submodule, lineStab_smul, PSL.iwasawaT_map_conj]
  is_generator := psl_f2_iSup_iwasawaT

theorem psl_f2_simple [Nontrivial ι] (hcard : 3 ≤ Fintype.card ι) :
    IsSimpleGroup (ProjectiveSpecialLinearGroup ι (ZMod 2)) := by
  letI : Group.IsPerfect (SpecialLinearGroup ι (ZMod 2)) :=
    ⟨sl_f2_commutator_eq_top hcard⟩
  have hperfect : Group.IsPerfect (ProjectiveSpecialLinearGroup ι (ZMod 2)) := inferInstance
  exact MulAction.IwasawaStructure.isSimpleGroup hperfect.commutator_eq_top
    psl_f2_iwasawa inferInstance

lemma sl_f2_center_eq_bot [Nontrivial ι] :
    Subgroup.center (SpecialLinearGroup ι (ZMod 2)) = ⊥ := by
  apply (Subgroup.center (SpecialLinearGroup ι (ZMod 2))).eq_bot_iff_forall.mpr
  intro a ha
  obtain ⟨r, hr, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp ha
  have hrne : r ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (Fintype.card_pos.ne')] at hr
    exact zero_ne_one hr
  apply Subtype.ext
  rw [← hscalar, f2_nonzero_eq_one hrne]
  simp

noncomputable def sl_f2_psl_equiv [Nontrivial ι] :
    SpecialLinearGroup ι (ZMod 2) ≃* ProjectiveSpecialLinearGroup ι (ZMod 2) :=
  MulEquiv.ofBijective (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup ι (ZMod 2))))
    ⟨by
      rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', sl_f2_center_eq_bot],
      QuotientGroup.mk'_surjective _⟩

theorem sl_f2_simple [Nontrivial ι] (hcard : 3 ≤ Fintype.card ι) :
    IsSimpleGroup (SpecialLinearGroup ι (ZMod 2)) := by
  letI := psl_f2_simple hcard
  exact sl_f2_psl_equiv.isSimpleGroup

noncomputable def sl_f2_gl_equiv :
    SpecialLinearGroup ι (ZMod 2) ≃* GeneralLinearGroup ι (ZMod 2) :=
  MulEquiv.ofBijective Matrix.SpecialLinearGroup.toGL
    ⟨Matrix.SpecialLinearGroup.toGL_injective, by
      intro g
      have hdet : (g : Matrix ι ι (ZMod 2)).det = 1 :=
        f2_nonzero_eq_one (Matrix.GeneralLinearGroup.det_ne_zero g)
      exact ⟨⟨g, hdet⟩, by apply Units.ext; rfl⟩⟩

theorem gl_f2_simple [Nontrivial ι] (hcard : 3 ≤ Fintype.card ι) :
    IsSimpleGroup (GeneralLinearGroup ι (ZMod 2)) := by
  letI := sl_f2_simple hcard
  exact sl_f2_gl_equiv.symm.isSimpleGroup

theorem gl_f2_perfect [Nontrivial ι] (hcard : 3 ≤ Fintype.card ι) :
    Group.IsPerfect (GeneralLinearGroup ι (ZMod 2)) := by
  letI : Group.IsPerfect (SpecialLinearGroup ι (ZMod 2)) := ⟨sl_f2_commutator_eq_top hcard⟩
  exact Group.IsPerfect.ofSurjective sl_f2_gl_equiv.surjective


end SelectionLeinster
