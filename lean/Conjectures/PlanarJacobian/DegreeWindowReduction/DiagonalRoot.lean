import Conjectures.PlanarJacobian.DegreeWindowReduction.NegativePole
import Mathlib.Algebra.Polynomial.FieldDivision

namespace DegreeWindow
open Polynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {f g z : k[X]} {n d : ℕ} {c : k}

private theorem diagonal_divides (hd : 0 < d) (hf : f ≠ 0) (hg : g ≠ 0)
    (hz : z ≠ 0) (par : parallelRow d f n z)
    (eqn : C (d:k) * f * g.derivative - C (n:k) * f.derivative * g =
      C c * X * f.derivative * z) : z ∣ g := by
  classical
  rw [IsAlgClosed.dvd_iff_roots_le_roots hz hg, Multiset.le_iff_count]
  intro x
  rw [count_roots,count_roots]
  by_contra! small
  have bal := par.multiplicity hd hf hz x
  have pos : 0 < f.rootMultiplicity x := by
    by_contra! bad
    rw [show f.rootMultiplicity x = 0 by omega, Nat.mul_zero] at bal
    exact (Nat.mul_pos hd (show 0 < z.rootMultiplicity x by omega)).ne' bal
  have dx : f.derivative ≠ 0 := by
    rw [derivative_ne_zero]
    have le : f.rootMultiplicity x ≤ f.natDegree := by
      rw [← count_roots]
      exact (Multiset.count_le_card _ _).trans (card_roots' f)
    omega
  have nz := mul_ne_zero (mul_ne_zero X_ne_zero dx) hz
  have ord : f.rootMultiplicity x + g.rootMultiplicity x ≤
      (X*f.derivative*z).rootMultiplicity x := by
    rw [rootMultiplicity_mul nz, rootMultiplicity_mul (mul_ne_zero X_ne_zero dx),
      derivative_rootMultiplicity_of_root ((rootMultiplicity_pos hf).mp pos)]
    omega
  have h := residue_balance (d := d) (n := n) (c := c) hf hg nz
    (by linear_combination eqn) ord
  exact (Nat.mul_lt_mul_of_pos_left small hd).ne (h.trans bal.symm)

/-- A rational derivative cannot have a simple pole. Divisibility first
removes its denominator, after which every root must annul cX. -/
theorem residue_linear (hd : 0 < d) (hf : f ≠ 0) (hc : c ≠ 0)
    (hg : g ≠ 0) (hz : z ≠ 0) (par : parallelRow d f n z)
    (eqn : C (d:k) * f * g.derivative - C (n:k) * f.derivative * g =
      C c * X * f.derivative * z) : f.rootMultiplicity 0 = f.natDegree := by
  classical
  obtain ⟨U,rfl⟩ := diagonal_divides hd hf hg hz par eqn
  unfold parallelRow at par
  rw [derivative_mul] at eqn
  have div : f ∣ f.derivative * (C c * X) := by
    refine ⟨C (d:k)*U.derivative,?_⟩
    apply mul_left_cancel₀ hz
    linear_combination U*par - eqn
  have all : f.roots = Multiset.replicate f.roots.card 0 := by
    apply Multiset.eq_replicate_card.mpr
    intro x hx
    have h := isRoot_of_isRoot_of_dvd_derivative_mul hf div ((mem_roots hf).mp hx)
    have eq : x = 0 := by simpa [IsRoot,hc] using h
    exact eq
  rw [← count_roots,all]
  simpa using (IsAlgClosed.splits f).natDegree_eq_card_roots.symm

end DegreeWindow
