import Conjectures.PlanarJacobian.DegreeWindowReduction.EdgeSteps

namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] [CharZero k]
variable {f w : k[X]} {d D a b l : ℕ} {ρ σ i : ℤ} {c x y : k}

/-- When a face has two distinct roots the inhomogeneous equation
    rules out an integral weight ratio. Subtracting a multiple of a
    homogeneous solution would otherwise lower the required degree. -/
theorem companion_nonintegral (hd : 0 < d) (hD : 0 < D) (hc : c ≠ 0)
    (hf : f ≠ 0) (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y)
    (eqn : C (d : k) * f * w.derivative - C (D : k) * f.derivative * w = C c * f) :
    ¬ d ∣ D := by
  intro hdiv
  obtain ⟨m, rfl⟩ := hdiv
  have hw : w ≠ 0 := by intro hw; simp [hw, hf, hc] at eqn
  have bal := companion_balance hf hD hc hx hy hxy eqn
  have par : parallelRow d f d f := by unfold parallelRow; ring
  have pow := par.pow m
  rw [Nat.mul_comm m d] at pow
  let u := f^m
  have hu : u ≠ 0 := pow_ne_zero _ hf
  have same : w.natDegree = u.natDegree :=
    Nat.eq_of_mul_eq_mul_left hd (bal.trans (homogeneous_degree hf hu pow).symm)
  let z := w.leadingCoeff / u.leadingCoeff
  have hz : z ≠ 0 :=
    div_ne_zero (leadingCoeff_ne_zero.mpr hw) (leadingCoeff_ne_zero.mpr hu)
  have nz := mul_ne_zero (C_ne_zero.mpr hz) hu
  have deg : w.degree = (C z * u).degree := by
    rw [degree_eq_natDegree hw, degree_eq_natDegree nz, natDegree_C_mul hz, same]
  have lead : w.leadingCoeff = (C z * u).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hu)).symm
  have lower := degree_sub_lt_left deg hw lead
  have scaled : parallelRow d f (d*m) (C z * u) := pow.scale z
  unfold parallelRow at scaled
  have eq' : C (d : k) * f * (w-C z*u).derivative -
      C ((d*m : ℕ) : k) * f.derivative * (w-C z*u) = C c * f := by
    rw [map_sub]
    linear_combination eqn - scaled
  have ne : w-C z*u ≠ 0 := by intro h; simp [h, hc, hf] at eq'
  have same' := Nat.eq_of_mul_eq_mul_left hd
    ((companion_balance hf hD hc hx hy hxy eq').trans bal.symm)
  rw [degree_eq_natDegree ne, degree_eq_natDegree hw, same'] at lower
  exact lt_irrefl _ lower

omit [CharZero k] in
theorem weight_ratio (hd : 0 < d) (hr : ρ ≠ 0)
    (ht : ρ * ((a : ℤ) + (1-(l : ℤ))*b) + σ*b = (d : ℤ))
    (hw : ρ*i + σ*w.natDegree = (D : ℤ))
    (hb : d*w.natDegree = b*D) (hne : ¬ d ∣ D) :
    let q := d / Nat.gcd d D
    1 < q ∧ q ∣ a ∧ q ∣ b := by
  have bal : (d : ℤ)*w.natDegree = (b : ℤ)*D := by exact_mod_cast hb
  have ha : (D : ℤ)*a = d*(i+((l : ℤ)-1)*w.natDegree) := by
    apply mul_left_cancel₀ hr
    linear_combination (D : ℤ)*ht - (d : ℤ)*hw + (σ + ρ*(1-(l : ℤ)))*bal
  have ad : (d : ℤ) ∣ (D : ℤ)*a := ⟨_, ha⟩
  refine ⟨?_, reduced_denominator hd (by exact_mod_cast ad), reduced_denominator hd ?_⟩
  · have pos := Nat.div_gcd_pos_of_pos_left D hd
    by_contra! small
    have eq := Nat.mul_div_cancel' (Nat.gcd_dvd_left d D)
    rw [show d / Nat.gcd d D = 1 by omega, Nat.mul_one] at eq
    exact hne (eq ▸ (Nat.gcd_dvd_right d D))
  · exact ⟨w.natDegree, by rw [hb, Nat.mul_comm D b]⟩

/-- The first two arithmetic restrictions in the chain follow from a
    square leading form with two distinct roots. The integer l records
    the cumulative substitution x=t^l, y=t^(1-l)Y. -/
theorem corner_denominator [IsAlgClosed k] {P Q : L k} {scale : k}
    (hr : ρ ≠ 0) (hs : ρ+σ = (D : ℤ)) (hd : 0 < d) (hD : 0 < D)
    (ht : ρ * ((a : ℤ) + (1-(l : ℤ))*b) + σ*b = (d : ℤ))
    (hp : RowAt ρ σ P (2*d) (C scale * f^2)) (deg : f.natDegree = b)
    (hc : c ≠ 0) (hj : jac P Q = AddMonoidAlgebra.single (0,0) c)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y) :
    let q := d / Nat.gcd d D
    1 < q ∧ q ∣ a ∧ q ∣ b := by
  have hrk : (ρ : k) ≠ 0 := Int.cast_ne_zero.mpr hr
  have nz : topRow ρ σ ((2*d : ℕ) : ℤ) P ≠ 0 := by rw [hp.row]; exact hp.nz
  obtain ⟨W, eqn, i, grid⟩ := exists_companion hr hs (by omega : 0 < 2*d)
    hp.cap nz c hc hj
  rw [hp.row] at eqn
  have pair := mul_ne_zero_iff.mp hp.nz
  have nf : f ≠ 0 := by intro h; simpa [h] using pair.2
  have small : C (d : k) * f * (C (2 : k)*W).derivative -
      C (D : k) * f.derivative * (C (2 : k)*W) = C (ρ : k) * f := by
    apply mul_left_cancel₀ (mul_ne_zero pair.1 nf)
    simp only [derivative_mul, derivative_C, derivative_sq, Nat.cast_mul, Nat.cast_ofNat,
      map_mul, C_ofNat, derivative_ofNat] at eqn ⊢
    linear_combination eqn
  have hne := companion_nonintegral hd hD hrk nf hx hy hxy small
  have bal := companion_balance nf hD hrk hx hy hxy small
  rw [deg, natDegree_C_mul (by norm_num : (2:k) ≠ 0)] at bal
  exact weight_ratio hd hr ht grid bal hne

end DegreeWindow
