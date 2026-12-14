import Conjectures.Goldbach.Anon13Zeros.Rigidity

noncomputable section
namespace APos

open OAI.NumberTheory.Transcendence.Fields OAI.NumberTheory.Vojta.Geometry
open Module KaehlerDifferential IntermediateField Anon13Zeros

variable {field : Type} [Field field] [CharZero field] {m : ℕ}

set_option maxHeartbeats 1200000 in
theorem drop_terms (x : Fin m → field) (first : Fin m) (hone : x first = 1)
    (C : IntermediateField ℚ field) (tiny : field → Prop)
    (hunit : ¬ tiny 1)
    (hsub : ∀ a b, tiny a → tiny b → tiny (a - b))
    (hmul : ∀ a ∈ C, ∀ b, tiny b → tiny (a * b))
    (hder : ∀ i, i ≠ first → ∃ (d : Derivation ℚ field field) (r : Fin m → field),
      (∀ a ∈ C, d a = 0) ∧ (∀ a, tiny a → tiny (d a)) ∧
      (∀ j, r j ∈ C) ∧ (∀ j, d (x j) = r j * x j) ∧ r first = 0 ∧ r i ≠ 0) :
    ¬ tiny (∑ i, x i) := by
  classical
  have elim (s : Finset (Fin m)) (hs : first ∈ s)
      (c : Fin m → field) (hc : ∀ i, c i ∈ C) (hfirst : c first = 1) :
      ¬ tiny (∑ i ∈ s, c i * x i) := by
    induction s using Finset.strongInductionOn generalizing c with
    | _ s ih =>
      intro he
      by_cases ht : ∃ i ∈ s, i ≠ first
      · obtain ⟨i,hi,hne⟩ := ht
        obtain ⟨d,r,hker,htiny,hr,hx,hz,hrnz⟩ := hder i hne
        let coeff := fun j => c j - (r i)⁻¹ * (c j * r j)
        have hz' : coeff i = 0 := by
          unfold coeff
          rw [mul_comm (c i) (r i), ← mul_assoc, inv_mul_cancel₀ hrnz, one_mul, sub_self]
        apply ih (s.erase i) (Finset.erase_ssubset hi) (Finset.mem_erase.mpr ⟨hne.symm, hs⟩) coeff
          (fun j => C.sub_mem (hc j) (C.mul_mem (C.inv_mem (hr i)) (C.mul_mem (hc j) (hr j))))
          (by simp [coeff,hz,hfirst])
        have h := hsub _ _ he (hmul _ (C.inv_mem (hr i)) _ (htiny _ he))
        rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] at h
        have heq := Finset.sum_erase_add s (fun j => coeff j * x j) hi
        rw [hz',zero_mul,add_zero] at heq
        rw [heq]
        convert h using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [d.leibniz,hker _ (hc j),hx]
        simp only [coeff,smul_eq_mul]
        ring
      · have hs' : s = {first} := by
          ext j
          rw [Finset.mem_singleton]
          exact ⟨fun hj => Classical.byContradiction fun h => ht ⟨j,hj,h⟩,fun e => e.symm ▸ hs⟩
        exact hunit (by simpa [hs',hfirst,hone] using he)
  simpa using elim Finset.univ (Finset.mem_univ _) (fun _ => 1) (fun _ => C.one_mem) rfl

/- Construct a logarithmic basis extending a basis of the small subspace.
Adapted from Anon13Zeros.Rigidity. -/
set_option maxHeartbeats 1800000 in
theorem differential_drop [Algebra.EssFiniteType ℚ field]
    (values : Fin m → field) (first : Fin m) (hone : values first = 1)
    (hgen : IntermediateField.adjoin ℚ (Set.range values) = ⊤)
    (constants : IntermediateField ℚ field) (good tiny : field → Prop)
    (hconst : ∀ val ∈ constants, good val) (hgood : ∀ pos, good (values pos))
    (hnalg : ∀ i, i ≠ first → ¬ IsAlgebraic constants (values i))
    (hunit : ¬ tiny 1)
    (hsub : ∀ a b, tiny a → tiny b → tiny (a - b))
    (hmul : ∀ a ∈ constants, ∀ b, tiny b → tiny (a * b))
    (hjac : ∀ {indices : Type} [Fintype indices] [DecidableEq indices]
      (basis : Basis indices field Ω[field⁄ℚ]) (terms : indices → field),
      (∀ idx, terms idx ≠ 0 ∧ good (terms idx) ∧ dlog ℚ (terms idx) = basis idx) →
      ∀ idx, (∀ pos, basis.coord idx (dlog ℚ (values pos)) ∈ constants) ∧
        ∀ a, tiny a → tiny (basis.coord idx (dlog ℚ a) * a)) :
    ¬ tiny (∑ i, values i) := by
  classical
  let small := dlog ℚ '' (constants : Set field)
  let pool := small ∪ Set.range (dlog ℚ ∘ values)
  obtain ⟨initial,hinit,hspan,hli⟩ := exists_linearIndependent field small
  obtain ⟨full,hfull,hsubset,hpool,hlin⟩ := exists_linearIndepOn_id_extension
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
  refine drop_terms values first hone constants tiny hunit hsub hmul ?_
  intro i hi
  have hex : ∃ idx : full, idx.val ∉ initial ∧ basis.coord idx (dlog ℚ (values i)) ≠ 0 := by
    by_contra! hn
    apply hnalg i hi
    apply mem_acl.mp
    apply mem_dSpan_field.mp
    rw [← self_smul_dlog]
    apply Submodule.smul_mem
    rw [← basis.sum_repr (dlog ℚ (values i))]
    refine Submodule.sum_mem _ fun idx _ => ?_
    by_cases he : idx.val ∈ initial
    · obtain ⟨val,hv,he⟩ := hinit he
      rw [hb, ← he]
      apply Submodule.smul_mem
      exact Submodule.smul_mem _ _ (D_mem_dSpan hv)
    · have hz : basis.repr (dlog ℚ (values i)) idx = 0 := hn idx he
      rw [hz,zero_smul]
      exact Submodule.zero_mem _
  obtain ⟨idx,hnot,hnz⟩ := hex
  let coord := basis.coord idx
  have hker : Submodule.span field small ≤ LinearMap.ker coord := by
    rw [← hspan, Submodule.span_le]
    intro elem helem
    let pos : full := ⟨elem,hsubset helem⟩
    have hne : pos ≠ idx := by
      intro he
      have hev : elem = idx.val := congrArg Subtype.val he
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
  obtain ⟨hconst',hd⟩ := hjac basis terms hterms idx
  refine ⟨der,fun j => coord (dlog ℚ (values j)),?_,?_,hconst',fun j => hder _,?_,hnz⟩
  · intro val hv
    rw [hder,hsmall _ hv,zero_mul]
  · intro val hv
    rw [hder]
    exact hd _ hv
  · change coord (dlog ℚ (values first)) = 0
    rw [hone]
    exact hsmall _ constants.one_mem

end APos
