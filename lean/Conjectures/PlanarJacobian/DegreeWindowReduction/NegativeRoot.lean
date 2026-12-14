import Conjectures.PlanarJacobian.DegreeWindowReduction.NegativePair
import Conjectures.PlanarJacobian.DegreeWindowReduction.NegativePole

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] {x y c : k} {f w : k[X]} {d E : ℕ}

private theorem neg_power (p : k[X]) (i : ℕ) :
    p * (p^i).derivative = C (i:k) * p^i * p.derivative := by
  cases i with
  | zero => simp
  | succ i =>
    rw [derivative_pow_succ, pow_succ, Nat.cast_succ]
    ring

variable [CharZero k]

/-- A polynomial companion would be linear, by the logarithmic derivative
    of f^E w^d. It must also vanish at every root of f. -/
theorem negative_linear (hf : f ≠ 0) (hc : c ≠ 0)
    (ode : C (d:k)*f*w.derivative + C (E:k)*f.derivative*w = C c*f) :
    w ≠ 0 ∧ w.natDegree ≤ 1 := by
  have hw : w ≠ 0 := by intro h; simp [h,hc,hf] at ode
  let z := f^E*w^d
  have nz : z ≠ 0 := mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hw)
  have eq : w * z.derivative = C c * z := by
    apply mul_left_cancel₀ hf
    unfold z
    rw [derivative_mul]
    linear_combination (f^E*w^d)*ode + (w*w^d)*neg_power f E + (f*f^E)*neg_power w d
  have nd : z.derivative ≠ 0 := by
    intro h
    apply mul_ne_zero (C_ne_zero.mpr hc) nz
    rw [← eq, h, mul_zero]
  have deg := congrArg natDegree eq
  rw [natDegree_mul hw nd, natDegree_derivative, natDegree_C_mul hc] at deg
  exact ⟨hw, by omega⟩

theorem negative_unique (hf : f ≠ 0) (hc : c ≠ 0) (hE : 0 < E)
    (ode : C (d:k)*f*w.derivative + C (E:k)*f.derivative*w = C c*f)
    (hx : f.IsRoot x) (hy : f.IsRoot y) : x = y := by
  classical
  obtain ⟨hw,de⟩ := negative_linear hf hc ode
  have ne : (E:k) ≠ 0 := Nat.cast_ne_zero.mpr hE.ne'
  have dvd : f ∣ f.derivative * w := by
    refine ⟨C (E:k)⁻¹ * (C c - C (d:k)*w.derivative), ?_⟩
    have inv : C (E:k)*C (E:k)⁻¹ = (1:k[X]) := by
      rw [← map_mul, mul_inv_cancel₀ ne, map_one]
    linear_combination C (E:k)⁻¹ * ode - (f.derivative*w) * inv
  have sub : ({x,y} : Finset k).val ⊆ w.roots := by
    intro t ht
    apply (mem_roots hw).mpr
    apply isRoot_of_isRoot_of_dvd_derivative_mul hf dvd
    simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  by_contra h
  have hi : 2 ≤ w.natDegree := by simpa [h] using card_le_degree_of_subset_roots sub
  omega

theorem negative_resonance [IsAlgClosed k] {P Q : L k} {ρ σ : ℤ}
    (hr : ρ ≠ 0) (hs : ρ+σ = -(E:ℤ)) (hd : 0 < d) (hE : 0 < E)
    (hp : RowAt ρ σ P d f) (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (ne : x ≠ y) :
    ∃ u : k, f.IsRoot u ∧ d ∣ E * f.rootMultiplicity u := by
  obtain ⟨n,e,g,z,eq,hg,hz,par,ode⟩ := below_critical hr hs hd hp hc hj
  apply negative_pole hd hp.nz hg hz eq par ode
  rintro ⟨w,hw⟩
  have h := negative_quotient hz eq par ode hw
  exact ne (negative_unique hp.nz (Int.cast_ne_zero.mpr hr) hE h hx hy)

end DegreeWindow
