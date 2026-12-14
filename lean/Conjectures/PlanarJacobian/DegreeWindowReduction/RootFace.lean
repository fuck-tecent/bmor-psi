import Conjectures.PlanarJacobian.DegreeWindowReduction.FaceDirection

namespace DegreeWindow
open Polynomial
variable {k : Type*} [Field k] {P Q f : k[X]} {ρ σ : ℤ} {h : ℕ}

/-- If Q=P f, a largest off-grid coefficient of f could not be
    canceled in the product by any term of P of lower degree. -/
theorem quotient_grid_at {u : ℤ} {v : ℕ} (hv : 0 < v) (dP : P.natDegree = (2*v)) (ht : ρ * u + σ * v = h)
    (gp : ∀ j ∈ P.support, ∃ i : ℤ, ρ * i + σ * j = 2 * (h : ℤ))
    (gq : ∀ j ∈ Q.support, ∃ i : ℤ, ρ * i + σ * j = 3 * (h : ℤ))
    (fac : Q = P * f) :
    ∀ j ∈ f.support, ∃ i : ℤ, ρ * i + σ * j = h := by
  classical
  intro j hj
  by_contra bad
  let gaps := f.support.filter (fun t : ℕ => ¬ ∃ i : ℤ, ρ * i + σ * t = h)
  have nonempty : gaps.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, bad⟩⟩
  let n := gaps.max' nonempty
  obtain ⟨hn, off⟩ := Finset.mem_filter.mp (show n ∈ gaps from Finset.max'_mem _ _)
  have zero : Q.coeff ((2*v) + n) = 0 := by
    by_contra ne
    obtain ⟨x, hx⟩ := gq _ (mem_support_iff.mpr ne)
    apply off
    refine ⟨x - 2*u, ?_⟩
    push_cast at hx
    linear_combination hx - 2 * ht
  have sole : (P * f).coeff ((2*v) + n) = P.coeff (2*v) * f.coeff n := by
    rw [coeff_mul]
    refine Finset.sum_eq_single_of_mem ((2*v), n) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) ?_
    rintro ⟨s, t⟩ hst ne
    have eq : s + t = (2*v) + n := Finset.HasAntidiagonal.mem_antidiagonal.mp hst
    change P.coeff s * f.coeff t = 0
    by_contra nz
    obtain ⟨ps, ft⟩ := mul_ne_zero_iff.mp nz
    have st := le_natDegree_of_ne_zero ps
    have lt : n < t := by
      by_contra hle
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    have valid : ∃ i : ℤ, ρ * i + σ * t = h := by
      by_contra invalid
      have mem : t ∈ gaps := Finset.mem_filter.mpr ⟨mem_support_iff.mpr ft, invalid⟩
      exact lt.not_ge (Finset.le_max' gaps t mem)
    obtain ⟨u', hu⟩ := gp s (mem_support_iff.mpr ps)
    obtain ⟨v', hv'⟩ := valid
    have sum : (s : ℤ) + t = 2*(v:ℤ) + n := by exact_mod_cast eq
    apply off
    refine ⟨u' + v' - 2*u, ?_⟩
    linear_combination hu + hv' - 2 * ht - σ * sum
  have nzP : P ≠ 0 := by intro z; simp [z] at dP; omega
  have top : P.coeff (2*v) ≠ 0 := by rw [← dP]; exact leadingCoeff_ne_zero.mpr nzP
  rw [fac, sole] at zero
  exact mul_ne_zero top (mem_support_iff.mp hn) zero

/-- The zero right-hand side in the no-pole lemma gives P ∣ Q.
    The quotient itself, with no choice of scalar roots, supplies
    the common degree-d face. -/
theorem face_root_at [CharZero k] [IsAlgClosed k] (d : ℕ) (hd : 0 < d)
    (dP : P.natDegree = 2*d) (dQ : Q.natDegree = 3*d)
    (comm : 2 * P * Q.derivative = 3 * P.derivative * Q) :
    ∃ (f : k[X]) (a : k), f.natDegree = d ∧ a ≠ 0 ∧
      P = C a * f ^ 2 ∧ Q = C a * f ^ 3 ∧ Q = P * f := by
  have np : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have nq : Q ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have div : P ∣ Q := by
    apply face_denominator (h := 2) (D := 1) (c := (0 : k)) (by decide) np
    simp only [map_zero, zero_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, map_add, map_one, C_ofNat]
    linear_combination comm
  obtain ⟨f, fac⟩ := div
  have nf : f ≠ 0 := by intro z; apply nq; rw [fac, z, mul_zero]
  have deg : f.natDegree = d := by
    rw [fac, natDegree_mul np nf, dP] at dQ
    omega
  have eqn : C ((1 : ℕ) : k) * f * P.derivative -
      C ((2 : ℕ) : k) * f.derivative * P = 0 := by
    apply mul_left_cancel₀ np
    rw [fac, derivative_mul] at comm
    simp only [Nat.cast_one, Nat.cast_ofNat, map_one, C_ofNat]
    linear_combination -comm
  obtain ⟨a, ha, hp⟩ := proportional_solution (h := 1) (n := 2)
    (by decide) nf np (by decide) eqn
  change P = C a * f ^ 2 at hp
  refine ⟨f, a, deg, ha, hp, ?_, fac⟩
  rw [fac, hp, pow_succ f 2, mul_assoc]

theorem face_root [CharZero k] [IsAlgClosed k] (dP : P.natDegree = 14)
    (dQ : Q.natDegree = 21) (comm : 2 * P * Q.derivative = 3 * P.derivative * Q) :
    ∃ (f : k[X]) (a : k), f.natDegree = 7 ∧ a ≠ 0 ∧
      P = C a * f ^ 2 ∧ Q = C a * f ^ 3 ∧ Q = P * f :=
  face_root_at 7 (by decide) dP dQ comm

theorem root_low_at {v : ℕ} {a : k} (ha : a ≠ 0) (nf : f ≠ 0)
    (hp : P = C a * f ^ 2) (fac : Q = P * f)
    (other : (∃ j ∈ P.support, j < 2*v) ∨ (∃ j ∈ Q.support, j < 3*v)) :
    f.rootMultiplicity 0 < v := by
  have np : P ≠ 0 := hp.symm ▸ mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 nf)
  have ord : P.rootMultiplicity 0 = f.rootMultiplicity 0 + f.rootMultiplicity 0 := by
    rw [hp, rootMultiplicity_C_mul ha, pow_two, rootMultiplicity_mul (mul_ne_zero nf nf)]
  rcases other with ⟨j, hj, lt⟩ | ⟨j, hj, lt⟩
  · have bound := natTrailingDegree_le_of_mem_supp j hj
    rw [← rootMultiplicity_eq_natTrailingDegree'] at bound
    omega
  · have bound := natTrailingDegree_le_of_mem_supp j hj
    rw [← rootMultiplicity_eq_natTrailingDegree', fac, rootMultiplicity_mul (mul_ne_zero np nf)] at bound
    omega

theorem common_face_grid_at {u : ℤ} {v : ℕ} (hv : 0 < v) [CharZero k] [IsAlgClosed k] (dP : P.natDegree = 2*v)
    (dQ : Q.natDegree = 3*v) (comm : 2 * P * Q.derivative = 3 * P.derivative * Q)
    (ht : ρ * u + σ * v = h)
    (gp : ∀ j ∈ P.support, ∃ i : ℤ, ρ * i + σ * j = 2 * (h : ℤ))
    (gq : ∀ j ∈ Q.support, ∃ i : ℤ, ρ * i + σ * j = 3 * (h : ℤ))
    (other : (∃ j ∈ P.support, j < 2*v) ∨ (∃ j ∈ Q.support, j < 3*v)) :
    ∃ (f : k[X]) (a : k), f.natDegree = v ∧ a ≠ 0 ∧
      P = C a * f ^ 2 ∧ Q = C a * f ^ 3 ∧ f.rootMultiplicity 0 < v ∧
      ∀ j ∈ f.support, ∃ i : ℤ, ρ * i + σ * j = h := by
  obtain ⟨f, a, deg, ha, hp, hq, fac⟩ := face_root_at v hv dP dQ comm
  have nf : f ≠ 0 := by intro z; simp [z] at deg; omega
  exact ⟨f, a, deg, ha, hp, hq, root_low_at ha nf hp fac other, quotient_grid_at hv dP ht gp gq fac⟩

theorem common_face_grid [CharZero k] [IsAlgClosed k] (dP : P.natDegree = 14)
    (dQ : Q.natDegree = 21) (comm : 2 * P * Q.derivative = 3 * P.derivative * Q)
    (ht : ρ * 24 + σ * 7 = h)
    (gp : ∀ j ∈ P.support, ∃ i : ℤ, ρ * i + σ * j = 2 * (h : ℤ))
    (gq : ∀ j ∈ Q.support, ∃ i : ℤ, ρ * i + σ * j = 3 * (h : ℤ))
    (other : (∃ j ∈ P.support, j < 14) ∨ (∃ j ∈ Q.support, j < 21)) :
    ∃ (f : k[X]) (a : k), f.natDegree = 7 ∧ a ≠ 0 ∧
      P = C a * f ^ 2 ∧ Q = C a * f ^ 3 ∧ f.rootMultiplicity 0 < 7 ∧
      ∀ j ∈ f.support, ∃ i : ℤ, ρ * i + σ * j = h := by
  exact common_face_grid_at (v := 7) (u := 24) (by decide) dP dQ comm ht gp gq other

end DegreeWindow
