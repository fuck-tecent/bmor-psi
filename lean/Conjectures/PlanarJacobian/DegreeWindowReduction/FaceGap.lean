import Conjectures.PlanarJacobian.DegreeWindowReduction.PositiveEdge
import Mathlib.Algebra.Polynomial.Expand

namespace DegreeWindow
open Polynomial
variable {k : Type*} [Field k] {ρ σ d b : ℕ} {f w R : k[X]}

/-- Extract the initial power of X. After division, every exponent is a
    multiple of ρ, so the remainder is an expansion of a polynomial in X^ρ. -/
theorem face_gap (hr : 0 < ρ) (cop : Nat.Coprime ρ σ) (hf : f ≠ 0)
    (grid : ∀ j ∈ f.support, ∃ x : ℤ, (ρ:ℤ)*x + σ*j = d) :
    ∃ R : k[X], R.eval 0 ≠ 0 ∧ f = X^(f.rootMultiplicity 0) * R.comp (X^ρ) := by
  obtain ⟨g,hg,h0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf 0
  rw [map_zero, sub_zero] at hg
  rw [dvd_iff_isRoot] at h0
  have g0 : g.eval 0 ≠ 0 := h0
  have step (n : ℕ) (hn : g.coeff n ≠ 0) : ρ ∣ n := by
    have lo : f.rootMultiplicity 0 ∈ f.support := by
      rw [rootMultiplicity_eq_natTrailingDegree']
      exact natTrailingDegree_mem_support_of_ne_zero hf
    have hi : n + f.rootMultiplicity 0 ∈ f.support := by
      apply mem_support_iff.mpr
      rw [congrArg (fun p : k[X] => p.coeff (n + f.rootMultiplicity 0)) hg]
      rw [coeff_X_pow_mul]
      exact hn
    obtain ⟨x,hx⟩ := grid _ lo
    obtain ⟨y,hy⟩ := grid _ hi
    simpa using ordinate_gap cop (Nat.le_add_left _ n) hx hy
  have eq : expand k ρ (contract ρ g) = g := by
    ext n
    rw [coeff_expand hr, coeff_contract hr.ne']
    split_ifs with h
    · rw [Nat.div_mul_cancel h]
    · exact (not_ne_iff.mp (mt (step n) h)).symm
  refine ⟨contract ρ g, ?_, ?_⟩
  · rw [← coeff_zero_eq_eval_zero, coeff_contract hr.ne', Nat.zero_mul, coeff_zero_eq_eval_zero]
    exact g0
  · rw [← expand_eq_comp_X_pow, eq]
    exact hg

theorem face_gap_degree {j : ℕ} (hf : f ≠ 0) (deg : f.natDegree = b)
    (shape : f = X^j * R.comp (X^ρ)) :
    j + ρ*R.natDegree = b := by
  have nz : R.comp (X^ρ) ≠ 0 := by intro z; rw [z, mul_zero] at shape; exact hf shape
  rw [shape, natDegree_mul (pow_ne_zero _ X_ne_zero) nz, natDegree_X_pow,
    natDegree_comp, natDegree_X_pow, Nat.mul_comm] at deg
  exact deg

variable [CharZero k] [IsAlgClosed k]

private theorem orbit_card {a : k} (hr : 0 < ρ) (ha : a ≠ 0) :
    (nthRootsFinset ρ a).card = ρ := by
  classical
  have sep := separable_X_pow_sub_C a (Nat.cast_ne_zero.mpr hr.ne') ha
  rw [nthRootsFinset_def, nthRoots, Multiset.toFinset_card_of_nodup (nodup_roots sep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]

/-- Each nonzero root of R accounts for an entire orbit of ρ distinct
    roots of the companion. Its degree cannot accommodate two such orbits. -/
theorem gap_unique_root {a t : k} {j : ℕ}
    (hr : 1 < ρ) (h0 : R.eval 0 ≠ 0) (hw : w ≠ 0)
    (small : w.natDegree ≤ ρ+1) (shape : f = X^j * R.comp (X^ρ))
    (roots : ∀ z, f.IsRoot z → w.IsRoot z)
    (ha : R.IsRoot a) (ht : R.IsRoot t) : a = t := by
  classical
  have pos : 0 < ρ := by omega
  have na : a ≠ 0 := by intro h; subst a; exact h0 ha
  have nt : t ≠ 0 := by intro h; subst t; exact h0 ht
  by_contra ne
  have dis : Disjoint (nthRootsFinset ρ a) (nthRootsFinset ρ t) := by
    apply Finset.disjoint_left.mpr
    intro z ha' ht'
    exact ne (((mem_nthRootsFinset pos a).mp ha').symm.trans ((mem_nthRootsFinset pos t).mp ht'))
  have sub : (nthRootsFinset ρ a ∪ nthRootsFinset ρ t).val ⊆ w.roots := by
    intro z hz
    apply (mem_roots hw).mpr
    apply roots
    rw [shape, IsRoot, eval_mul, eval_comp]
    simp only [eval_pow, eval_X]
    apply mul_eq_zero.mpr
    right
    rcases Finset.mem_union.mp (Finset.mem_val.mp hz) with h | h
    · rw [(mem_nthRootsFinset pos a).mp h]
      exact ha
    · rw [(mem_nthRootsFinset pos t).mp h]
      exact ht
  have card := card_le_degree_of_subset_roots sub
  rw [Finset.card_union_of_disjoint dis, orbit_card pos na, orbit_card pos nt] at card
  omega

end DegreeWindow
