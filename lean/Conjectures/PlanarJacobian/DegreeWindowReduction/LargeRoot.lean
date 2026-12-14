import Conjectures.PlanarJacobian.DegreeWindowReduction.EdgeSteps

namespace DegreeWindow
open Polynomial
variable {k : Type*} [Field k] [CharZero k] {d D : ℕ} {x y c : k} {f w : k[X]}

theorem companion_root (hf : f ≠ 0) (hD : 0 < D) (hx : f.IsRoot x)
    (eqn : C (d : k) * f * w.derivative - C (D : k) * f.derivative * w = C c * f) :
    w.IsRoot x := by
  have hd : (D : k) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have dvd : f ∣ f.derivative * w := by
    refine ⟨C (D : k)⁻¹ * (C (d : k) * w.derivative - C c), ?_⟩
    have inv : C (D : k) * C (D : k)⁻¹ = (1 : k[X]) := by
      rw [← map_mul, mul_inv_cancel₀ hd, map_one]
    linear_combination -C (D : k)⁻¹ * eqn - (f.derivative * w) * inv
  exact isRoot_of_isRoot_of_dvd_derivative_mul hf dvd hx

/-- A resonant multiplicity would cancel the lowest coefficient on
    the left hand side of the inhomogeneous equation. -/
theorem companion_nonresonance (hf : f ≠ 0) (hD : 0 < D) (hc : c ≠ 0)
    (hx : f.IsRoot x)
    (eqn : C (d : k) * f * w.derivative - C (D : k) * f.derivative * w = C c * f) :
    d ≠ D * f.rootMultiplicity x := by
  obtain ⟨T, ht⟩ := dvd_iff_isRoot.mpr (companion_root hf hD hx eqn)
  obtain ⟨S, hs, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf x
  rw [dvd_iff_isRoot] at hn
  have pos := (rootMultiplicity_pos hf).mpr hx
  generalize f.rootMultiplicity x = e at hs pos ⊢
  cases e with
  | zero => omega
  | succ n =>
    intro he
    have low : C (d : k) * S * ((X-C x)*T.derivative) -
        C (D : k) * S.derivative * ((X-C x)*T) = C c * S := by
      apply mul_left_cancel₀ (pow_ne_zero (n+1) (X_sub_C_ne_zero x))
      rw [hs, ht, derivative_mul, derivative_mul, derivative_pow_succ,
        map_sub, derivative_X, derivative_C] at eqn
      rw [he, pow_succ] at eqn ⊢
      simp only [Nat.cast_mul, Nat.cast_succ, map_mul] at eqn ⊢
      linear_combination eqn
    have h := congrArg (Polynomial.eval x) low
    have nz : S.eval x ≠ 0 := hn
    simp [hc, nz] at h

/-- A companion implies a root strictly above the threshold d/D.
    Otherwise every distinct root contributes strictly less than d,
    contradicting the leading degree balance. -/
theorem companion_large_root [IsAlgClosed k]
    (hf : f ≠ 0) (hD : 0 < D) (hc : c ≠ 0)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y)
    (eqn : C (d : k) * f * w.derivative - C (D : k) * f.derivative * w = C c * f) :
    ∃ u : k, f.IsRoot u ∧ d < D * f.rootMultiplicity u := by
  classical
  have hw : w ≠ 0 := by intro z; simp [z, hf, hc] at eqn
  have bal := companion_balance hf hD hc hx hy hxy eqn
  have sub : f.roots.toFinset.val ⊆ w.roots := by
    intro u hu
    have hu' : u ∈ f.roots := Multiset.mem_toFinset.mp (Finset.mem_val.mp hu)
    exact (mem_roots hw).mpr (companion_root hf hD ((mem_roots hf).mp hu') eqn)
  have card := card_le_degree_of_subset_roots sub
  have nonempty : f.roots.toFinset.Nonempty :=
    ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hx)⟩
  by_contra bad
  have bound (u : k) (hu : u ∈ f.roots.toFinset) : D * f.roots.count u < d := by
    have root := (mem_roots hf).mp (Multiset.mem_toFinset.mp hu)
    rw [count_roots]
    exact lt_of_le_of_ne (le_of_not_gt fun gt => bad ⟨u, root, gt⟩)
      (companion_nonresonance hf hD hc root eqn).symm
  have total := Finset.sum_lt_sum_of_nonempty nonempty bound
  rw [← Finset.mul_sum, Multiset.toFinset_sum_count_eq,
    ← (IsAlgClosed.splits f).natDegree_eq_card_roots, Finset.sum_const,
    smul_eq_mul, Nat.mul_comm D, ← bal, Nat.mul_comm d] at total
  exact total.not_ge (Nat.mul_le_mul_right d card)

theorem translation_root [IsAlgClosed k] {R : k[X]} {gap j : ℕ}
    (hf : f ≠ 0) (hD : 0 < D) (hc : c ≠ 0)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y)
    (eqn : C (d : k) * f * w.derivative - C (D : k) * f.derivative * w = C c * f)
    (low : D * f.rootMultiplicity 0 ≤ d) (hg : 0 < gap)
    (shape : f = X^j * R.comp (X^gap)) :
    ∃ u : k, u ≠ 0 ∧ d < D * f.rootMultiplicity u ∧
      f.rootMultiplicity u ≤ R.natDegree ∧ f.rootMultiplicity u < f.natDegree := by
  classical
  obtain ⟨u, _, big⟩ := companion_large_root hf hD hc hx hy hxy eqn
  have nz : u ≠ 0 := by intro z; rw [z] at big; omega
  refine ⟨u, nz, big, ?_, ?_⟩
  · have hr : R ≠ 0 := by intro h; simp [h, hf] at shape
    have nn : X^j * R.comp (X^gap) ≠ 0 := by rw [← shape]; exact hf
    have off : ¬ ((X : k[X])^j).IsRoot u := by simp [IsRoot, nz]
    rw [shape, rootMultiplicity_mul nn, rootMultiplicity_eq_zero off, zero_add,
      pullback_order hr nz hg, ← count_roots]
    exact (Multiset.count_le_card _ _).trans (card_roots' R)
  · rw [← count_roots]
    apply lt_of_lt_of_le _ (card_roots' f)
    refine lt_of_le_of_ne (Multiset.count_le_card _ _) ?_
    intro h
    have all := Multiset.count_eq_card.mp h
    exact hxy ((all x ((mem_roots hf).mpr hx)).symm.trans (all y ((mem_roots hf).mpr hy)))

end DegreeWindow
