import Conjectures.PlanarJacobian.DegreeWindowReduction.RightCornerBox
import Conjectures.PlanarJacobian.DegreeWindowReduction.Upper8

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] {P Q : Plane k} {u v w z : ℕ}

theorem support_embed_eq (P : Plane k) :
    (embed P).coeff.support = P.support.image includeExp := by
  let g : Exp ↪ Index := ⟨includeExp, includeExp_inj⟩
  have h := Finsupp.support_mapDomain_embedding g (AddMonoidAlgebra.coeff P)
  rw [Finset.map_eq_image] at h
  exact h

theorem box_iff_embed :
    Box P u v ↔
      (∀ i j, (i,j) ∈ (embed P).coeff.support → i ≤ (u:ℤ) ∧ j ≤ v) ∧
        (embed P).coeff ((u:ℤ),v) ≠ 0 := by
  rw [← Finsupp.mem_support_iff, support_embed_eq]
  constructor
  · intro p
    constructor
    · intro i j he
      obtain ⟨e, he, eq⟩ := Finset.mem_image.mp he
      have hx := p.bound e he
      change ((e 0:ℤ),e 1) = (i,j) at eq
      rw [Prod.mk.injEq] at eq
      omega
    · obtain ⟨e,he,hx,hy⟩ := p.corner
      exact Finset.mem_image.mpr ⟨e,he,by simp [includeExp,hx,hy]⟩
  · rintro ⟨h,ht⟩
    constructor
    · intro e he
      have mem : ((e 0:ℤ),e 1) ∈ P.support.image includeExp :=
        Finset.mem_image_of_mem includeExp he
      have le := h _ _ mem
      omega
    · obtain ⟨e, he, eq⟩ := Finset.mem_image.mp ht
      change ((e 0:ℤ),e 1) = ((u:ℤ),v) at eq
      rw [Prod.mk.injEq, Nat.cast_inj] at eq
      exact ⟨e, he, eq⟩

theorem jac_embed_unit (hj : IsUnit (bracket P Q)) :
    ∃ c : k, c ≠ 0 ∧ jac (embed P) (embed Q) = single (0,0) c := by
  obtain ⟨c,hc,e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hj
  refine ⟨c,hc.ne_zero,?_⟩
  rw [← embed_bracket, e, MvPolynomial.C_apply, embed_monomial]
  simp [includeExp]

theorem column_coeff (F : L k) (i : ℤ) (j : ℕ) :
    (topRow 1 0 i F).coeff j = F.coeff (i,j) :=
  topRow_coeff (by decide) (by simp [wt]) F

theorem Box.column (p : Box P u v) :
    ∃ f : k[X], RowAt 1 0 (embed P) u f ∧ f.natDegree = v := by
  obtain ⟨h,ht⟩ := box_iff_embed.mp p
  let f := topRow 1 0 u (embed P)
  have nv : f.coeff v ≠ 0 := by unfold f; rw [column_coeff]; exact ht
  have nf : f ≠ 0 := by intro hz; simp [hz] at nv
  refine ⟨f, ⟨?_, rfl, nf⟩, le_antisymm ?_ (le_natDegree_of_ne_zero nv)⟩
  · rintro ⟨i,j⟩ he
    simpa only [wt, one_mul, zero_mul, add_zero] using (h i j he).1
  · refine (h (u:ℤ) f.natDegree ?_).2
    apply Finsupp.mem_support_iff.mpr
    rw [← column_coeff]
    exact leadingCoeff_ne_zero.mpr nf

/-- The top two columns commute in their leading weight. -/
theorem Box.parallel [CharZero k] (p : Box P u v) (q : Box Q w z)
    (hu : 0 < u) (hw : 0 < w) (hj : IsUnit (bracket P Q)) : u*z = v*w := by
  obtain ⟨f,hf,df⟩ := p.column
  obtain ⟨g,hg,dg⟩ := q.column
  obtain ⟨_,_,eq⟩ := jac_embed_unit hj
  have h := homogeneous_degree hf.nz hg.nz (parallel_above (by omega) hf hg eq)
  rwa [df,dg] at h

end DegreeWindow
