import Conjectures.PlanarJacobian.DegreeWindowReduction.RightCornerRow

namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] {P Q : Plane k}

/-- A supporting line through (18,48) identifies the bottom of the
    vertical column of P. The bracket fixes the corresponding point of Q. -/
theorem Standard.partner_corner9 [CharZero k] (s : Standard P Q 9 27)
    (up : ∀ e ∈ P.support, 3 * e 0 ≤ e 1 + 6)
    (hit : (rotated P).coeff (48,18) ≠ 0) : (rotated Q).coeff (72,27) ≠ 0 := by
  have p : Box P 18 54 := ⟨s.left,s.leftTop⟩
  have q : Box Q 27 81 := ⟨s.right,s.rightTop⟩
  obtain ⟨f,hf,_⟩ := p.column
  obtain ⟨g,hg,_⟩ := q.column
  obtain ⟨_,_,jac⟩ := jac_embed_unit (P := P) (Q := Q) s.jacobian
  have par := parallel_above (by decide) hf hg jac
  have bottom : f.rootMultiplicity 0 = 48 := by
    have nz : f.coeff 48 ≠ 0 := by
      rw [← hf.row, column_coeff, ← rotated_coeff_nat]
      exact hit
    have le := natTrailingDegree_le_of_mem_supp _ (mem_support_iff.mpr nz)
    rw [← rootMultiplicity_eq_natTrailingDegree'] at le
    have mem : (((18:ℕ):ℤ),f.rootMultiplicity 0) ∈ (embed P).coeff.support := by
      apply Finsupp.mem_support_iff.mpr
      rw [← column_coeff, hf.row]
      exact mem_support_iff.mp (row_ord_mem hf.nz)
    rw [support_embed_eq] at mem
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp mem
    change ((e 0:ℤ),e 1) = (((18:ℕ):ℤ), f.rootMultiplicity 0) at eq
    rw [Prod.mk.injEq] at eq
    have := up e he
    omega
  have h := par.multiplicity (by decide) hf.nz hg.nz 0
  have ord : g.rootMultiplicity 0 = 72 := by omega
  have key := mem_support_iff.mp (row_ord_mem hg.nz)
  rw [ord, ← hg.row, column_coeff, ← rotated_coeff_nat] at key
  exact key

theorem rotated_height9 {n : ℕ} (le : ∀ e ∈ P.support, e 0 ≤ n) :
    ∀ e ∈ (rotated P).coeff.support, e.2 ≤ n := by
  intro e he
  rw [rotated_support] at he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
  exact le u hu

end DegreeWindow
