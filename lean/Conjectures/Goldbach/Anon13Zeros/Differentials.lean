import Mathlib
import Conjectures.Erdos.SkolemVandermondeCocharacterNondegeneracy
import Conjectures.Erdos.Ms19VojtaProductCount.Charts

noncomputable section

namespace Anon13Zeros

open OAI.NumberTheory.Transcendence.Fields OAI.NumberTheory.Vojta.Geometry
open Module KaehlerDifferential IntermediateField

variable {field : Type} [Field field] [CharZero field] {arity : ℕ}

def Minimal (values : Fin arity → field) : Prop :=
  2 ≤ arity ∧ (∃ idx, values idx = 1) ∧ (∀ idx, values idx ≠ 0) ∧
  (∑ idx, values idx) = 0 ∧
  ∀ part : Finset (Fin arity), part.Nonempty → part ≠ Finset.univ → (∑ idx ∈ part, values idx) ≠ 0

theorem eigen_zero {values : Fin arity → field} (hmin : Minimal values)
    (constants : IntermediateField ℚ field) (der : Derivation ℚ field field)
    (hker : ∀ val ∈ constants, der val = 0) (rates : Fin arity → field)
    (hrates : ∀ idx, rates idx ∈ constants)
    (heigen : ∀ idx, der (values idx) = rates idx * values idx) : ∀ idx, rates idx = 0 := by
  obtain ⟨hm,⟨idx,hidx⟩,hnz,hsum,hproper⟩ := hmin
  have hmoment (power : ℕ) : ∑ pos, rates pos ^ power * values pos = 0 := by
    induction power with
    | zero => simpa using hsum
    | succ power ih =>
      have hd := congrArg der ih
      rw [map_sum, map_zero] at hd
      refine Eq.trans (Finset.sum_congr rfl ?_) hd
      intro pos _
      rw [der.leibniz, hker _ (pow_mem (hrates pos) power), heigen, pow_succ]
      simp only [smul_eq_mul]
      ring
  obtain ⟨rate,heq⟩ := (Conjectures.Erdos.SkolemVandermondeCocharacterNondegeneracy.1
    field arity values hm hsum hnz hproper).1 rates (fun power _ => hmoment power)
  have hz := heigen idx
  rw [hidx, der.map_one_eq_zero, mul_one, heq] at hz
  exact fun pos => (heq pos).trans hz.symm

theorem coord_det {indices : Type} [Fintype indices] [DecidableEq indices]
    (basis : Basis indices field Ω[field⁄ℚ]) (idx : indices) (vec : Ω[field⁄ℚ]) :
    basis.det (Function.update (⇑basis) idx vec) = basis.coord idx vec := by
  have he : basis.det.toMultilinearMap.toLinearMap basis idx = basis.coord idx := by
    apply basis.ext
    intro pos
    rw [MultilinearMap.toLinearMap_apply]
    change basis.det (Function.update (⇑basis) idx (basis pos)) = _
    by_cases hp : pos = idx
    · subst pos
      simp [Basis.coord_apply, Basis.det_self]
    · rw [basis.det.map_eq_zero_of_eq _ (by simp [hp]) hp]
      simp [Basis.coord_apply, hp]
  exact DFunLike.congr_fun he vec

theorem dlog_span {values : Fin arity → field}
    (hgen : IntermediateField.adjoin ℚ (Set.range values) = ⊤) :
    Submodule.span field (Set.range (dlog ℚ ∘ values)) = ⊤ := by
  have htop : dSpan ℚ (Set.range values) = ⊤ := by
    rw [dSpan_eq_top, hgen]
    exact top_unique (le_acl _)
  apply top_unique
  rw [← htop, dSpan_le]
  rintro _ ⟨idx,rfl⟩
  rw [← self_smul_dlog]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self idx))

set_option maxHeartbeats 1200000 in
theorem differential_rigidity [Algebra.EssFiniteType ℚ field]
    {values : Fin arity → field} (hmin : Minimal values)
    (hgen : IntermediateField.adjoin ℚ (Set.range values) = ⊤)
    (constants : IntermediateField ℚ field) (good : field → Prop)
    (hconst : ∀ val ∈ constants, good val) (hgood : ∀ pos, good (values pos))
    (hjac : ∀ {indices : Type} [Fintype indices] [DecidableEq indices]
      (basis : Basis indices field Ω[field⁄ℚ]) (terms : indices → field),
      (∀ idx, terms idx ≠ 0 ∧ good (terms idx) ∧ dlog ℚ (terms idx) = basis idx) →
      ∀ idx pos, basis.coord idx (dlog ℚ (values pos)) ∈ constants) :
    ∀ pos, IsAlgebraic constants (values pos) := by
  classical
  let small := dlog ℚ '' (constants : Set field)
  let pool := small ∪ Set.range (dlog ℚ ∘ values)
  obtain ⟨initial,hinit,hspan,hli⟩ := exists_linearIndependent field small
  obtain ⟨full,hfull,hsub,hpool,hlin⟩ := exists_linearIndepOn_id_extension
    (show LinearIndepOn field id initial from hli)
    (show initial ⊆ pool from hinit.trans Set.subset_union_left)
  have htop : ⊤ ≤ Submodule.span field full := by
    rw [← dlog_span hgen]
    exact Submodule.span_le.mpr (Set.subset_union_right.trans hpool)
  let basis : Basis full field Ω[field⁄ℚ] := Basis.mk
    (show LinearIndependent field (fun idx : full => idx.val) from hlin)
    (by simpa only [Subtype.range_val] using htop)
  have hb (idx : full) : basis idx = idx.val := Basis.mk_apply ..
  let : Fintype full := FiniteDimensional.fintypeBasisIndex basis
  have reps (idx : full) : ∃ val, val ≠ 0 ∧ good val ∧ dlog ℚ val = basis idx := by
    have rep : ∃ val, good val ∧ dlog ℚ val = idx.val := by
      rcases hfull idx.property with ⟨val,hv,he⟩ | ⟨pos,he⟩
      · exact ⟨val,hconst _ hv,he⟩
      · exact ⟨values pos,hgood pos,he⟩
    obtain ⟨val,hv,he⟩ := rep
    rw [← hb] at he
    refine ⟨val,?_,hv,he⟩
    rintro rfl
    exact basis.ne_zero idx (he.symm.trans (dlog_zero _))
  choose terms hterms using reps
  have heq : full ⊆ initial := by
    intro vec hvec
    let idx : full := ⟨vec,hvec⟩
    by_contra hnot
    let coord := basis.coord idx
    have hker : Submodule.span field small ≤ LinearMap.ker coord := by
      rw [← hspan, Submodule.span_le]
      intro elem helem
      let pos : full := ⟨elem,hsub helem⟩
      have hne : pos ≠ idx := by
        intro he
        have hev : elem = vec := congrArg Subtype.val he
        exact hnot (hev ▸ helem)
      change basis.coord idx pos.val = 0
      rw [← hb]
      simp [Basis.coord_apply,hne]
    have hsmall (val : field) (hv : val ∈ constants) : coord (dlog ℚ val) = 0 :=
      hker (Submodule.subset_span (Set.mem_image_of_mem _ hv))
    let der := coord.compDer (D ℚ field)
    have hder (val : field) : der val = coord (dlog ℚ val) * val := by
      change coord (D ℚ field val) = _
      rw [← self_smul_dlog, map_smul, smul_eq_mul, mul_comm]
    have hzero := eigen_zero hmin constants der
      (fun val hv => by rw [hder, hsmall val hv, zero_mul])
      (fun pos => coord (dlog ℚ (values pos))) (hjac basis terms hterms idx)
      (fun pos => hder _)
    have hv : coord vec = 0 := by
      rcases hfull hvec with ⟨val,hm,rfl⟩ | ⟨pos,rfl⟩
      · exact hsmall val hm
      · exact hzero pos
    have hone : coord vec = 1 := by
      change basis.coord idx idx.val = 1
      rw [← hb]
      simp [Basis.coord_apply]
    exact zero_ne_one (hv.symm.trans hone)
  have hle : Submodule.span field full ≤ dSpan ℚ (constants : Set field) := by
    apply Submodule.span_le.mpr
    intro vec hv
    obtain ⟨val,hval,rfl⟩ := hinit (heq hv)
    exact Submodule.smul_mem _ _ (D_mem_dSpan hval)
  intro pos
  exact mem_acl.mp (mem_dSpan_field.mp (hle (htop (Submodule.mem_top))))

end Anon13Zeros
