import Conjectures.PlanarJacobian.DegreeWindowReduction.AdjacentWeights

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k]
variable {ρ σ r s : ℤ} {d e n D p v m T : ℕ} {f g z b h w : k[X]} {P A : L k}

/-- A single numerator, with the bracket controlled on both faces. -/
def pairedRows (ρ σ r s : ℤ) (P : L k) (d p : ℕ) (f b : k[X]) (n e : ℕ) : Prop :=
  d ≤ e ∧ ∃ (A : L k) (g z : k[X]) (v : ℕ) (w : k[X]),
    RowAt ρ σ A n g ∧ RowAt ρ σ (jac P A) e z ∧ parallelRow d f e z ∧
    RowAt r s (jac P A) v w ∧ parallelRow p b v w ∧ p ≤ v ∧ v*d = e*p

theorem Adjacent.bound (adj : Adjacent ρ σ r s P d p D T f b)
    (h : pairedRows ρ σ r s P d p f b n e) : e+D ≤ n+d := by
  obtain ⟨de, A, g, z, _, _, ha, hz, par, _⟩ := h
  exact pair_bound adj.total adj.main ⟨de, A, g, z, ha, hz, par⟩

theorem updatedJac (hd : 0 < d) (P A : L k) (n : ℕ) (c : k)
    (ha : RowAt r s A m h) (hz : RowAt r s (jac P A) v w) :
    RowAt r s (jac P (A^d - single (0,0) c * P^n)) ((d-1)*m+v)
      (C (d : k) * h^(d-1) * w) := by
  have cut := companion_step_jac P A (d-1) n c
  rw [Nat.sub_add_cancel hd] at cut
  rw [cut]
  exact ((ha.pow (d-1)).scale (Nat.cast_ne_zero.mpr hd.ne')).mul hz

theorem Adjacent.lower (adj : Adjacent ρ σ r s P d p D T f b)
    (pair : pairedRows ρ σ r s P d p f b n e) (strict : e+D < n+d) :
    ∃ u < d*n, pairedRows ρ σ r s P d p f b u ((d-1)*n+e) := by
  obtain ⟨de, A, g, z, v, w, ha, hz, par, hz', par', pv, scale⟩ := pair
  have aligned := parallel_of_strict adj.total adj.main ha hz strict
  obtain ⟨m, h, ha'⟩ := numerator_exists adj.prior_positive.ne' adj.prior_total adj.prior pv hz'
  have bal := homogeneous_degree adj.main.nz ha.nz aligned
  obtain ⟨aligned', same⟩ := adj.transfer ha hz ha' hz' scale bal
  obtain ⟨c, cap⟩ := cancel_row adj.positive.ne' adj.left adj.main ha aligned
  have dz := updatedJac adj.left P A n c ha hz
  have dz' := updatedJac adj.left P A n c ha' hz'
  have de' : d ≤ (d-1)*n+e := by omega
  obtain ⟨u, F, hu⟩ := numerator_exists adj.positive.ne' adj.total adj.main de' dz
  have small := hu.le cap
  refine ⟨u, ?_, de', _, F, _, _, _, hu, dz, ((aligned.pow (d-1)).scale (d : k)).mul par,
    dz', ((aligned'.pow (d-1)).scale (d : k)).mul par', ?_, ?_⟩
  · omega
  · omega
  · rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, same, scale, Nat.mul_assoc]

theorem Adjacent.critical {Q : L k} (adj : Adjacent ρ σ r s P d p D T f b)
    (c : k) (hc : c ≠ 0) (hj : jac P Q = single (0,0) c) :
    ∃ n e, pairedRows ρ σ r s P d p f b n e ∧ n+d = e+D := by
  have par : parallelRow d f d f := by unfold parallelRow; ring
  have par' : parallelRow p b p b := by unfold parallelRow; ring
  have hz : RowAt ρ σ (jac P (P*Q)) d (C c * f) := by
    rw [companion_initial_jac, hj, mul_comm P]
    exact adj.main.scale hc
  have hz' : RowAt r s (jac P (P*Q)) p (C c * b) := by
    rw [companion_initial_jac, hj, mul_comm P]
    exact adj.prior.scale hc
  obtain ⟨n, g, ha⟩ := numerator_exists adj.positive.ne' adj.total adj.main (le_refl d) hz
  have initial : pairedRows ρ σ r s P d p f b n d :=
    ⟨le_refl d, P*Q, g, C c*f, p, C c*b, ha, hz, par.scale c, hz', par'.scale c,
      le_refl p, Nat.mul_comm p d⟩
  exact companion_minimum adj.left initial adj.bound adj.lower

/-- The two-root hypothesis forces a genuine degree comparison in the
    polynomial companion equation. -/
theorem companion_balance {c x y : k}
    (hf : f ≠ 0) (hD : 0 < D) (hc : c ≠ 0)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y)
    (eqn : C (d : k) * f * w.derivative - C (D : k) * f.derivative * w = C c * f) :
    d * w.natDegree = f.natDegree * D := by
  classical
  have hw : w ≠ 0 := by rintro rfl; simp [hf, hc] at eqn
  have hd : (D : k) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have dvd : f ∣ f.derivative * w := by
    refine ⟨C (D : k)⁻¹ * (C (d : k) * w.derivative - C c), ?_⟩
    have inv : C (D : k) * C (D : k)⁻¹ = (1 : k[X]) := by
      rw [← map_mul, mul_inv_cancel₀ hd, map_one]
    linear_combination -C (D : k)⁻¹ * eqn - (f.derivative * w) * inv
  have sub : ({x, y} : Finset k).val ⊆ w.roots := by
    intro u hu
    apply (mem_roots hw).mpr
    apply isRoot_of_isRoot_of_dvd_derivative_mul hf dvd
    simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have large : 2 ≤ w.natDegree := by
    simpa [hxy] using card_le_degree_of_subset_roots sub
  have degree_pos : 0 < f.natDegree := by
    apply Nat.pos_of_ne_zero
    intro h0
    have he := eq_C_of_natDegree_eq_zero h0
    have val : f.eval x = 0 := hx
    rw [he, eval_C] at val
    exact hf (he.trans (by rw [val, map_zero]))
  let j := f.natDegree + w.derivative.natDegree
  have shifted : f.derivative.natDegree + w.natDegree = j := by
    simp only [j, natDegree_derivative]
    omega
  have vanish : f.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by
    simp only [j, natDegree_derivative]
    omega)
  have term₁ : (f * w.derivative).coeff j = f.leadingCoeff * w.derivative.leadingCoeff :=
    coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl
  have term₂ : (f.derivative * w).coeff j = f.derivative.leadingCoeff * w.leadingCoeff := by
    rw [← shifted, coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl]
    rfl
  have top := congrArg (fun u : k[X] => u.coeff j) eqn
  simp only [mul_assoc, Polynomial.coeff_sub, coeff_C_mul, term₁, term₂, vanish, mul_zero,
    leadingCoeff_derivative] at top
  have balance : (d : k) * w.natDegree = (f.natDegree : k) * D := by
    apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (leadingCoeff_ne_zero.mpr hw))
    linear_combination top
  exact_mod_cast balance

theorem critical_balance [IsAlgClosed k] {x y : k}
    (hr : ρ ≠ 0) (hs : ρ+σ = (D : ℤ)) (hd : 0 < d) (hD : 0 < D)
    (hp : RowAt ρ σ P d f) (ha : RowAt ρ σ A n g) (hz : RowAt ρ σ (jac P A) e z)
    (par : parallelRow d f e z) (he : n+d = e+D)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y) :
    d * g.natDegree = f.natDegree * n := by
  have eq := topRow_jac hp.cap ha.cap
  rw [show (d : ℤ) + n - (ρ+σ) = e by omega, hz.row, hp.row, ha.row,
    Int.cast_natCast, Int.cast_natCast] at eq
  obtain ⟨W, hw, ode⟩ := companion_quotient hd hp.nz hz.nz he par eq.symm
  have nw : W ≠ 0 := by
    intro zero
    apply mul_ne_zero hp.nz ha.nz
    rw [hw, zero, mul_zero]
  have bal := companion_balance hp.nz hD (Int.cast_ne_zero.mpr hr) hx hy hxy ode
  have deg := congrArg natDegree hw
  rw [natDegree_mul hp.nz ha.nz, natDegree_mul hz.nz nw] at deg
  have dd := congrArg (fun j => d*j) deg
  simp only [Nat.mul_add, homogeneous_degree hp.nz hz.nz par, bal] at dd
  have t := congrArg (fun j => f.natDegree * j) he
  simp only [Nat.mul_add] at t
  rw [Nat.mul_comm d f.natDegree] at dd
  omega

theorem transfer_order {i j : ℕ} (hp : 0 < p) (scale : m*d = n*p)
    (ord : p*i = m*j) : d*i = n*j := by
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    p * (d*i) = d * (p*i) := by ring
    _ = (m*d) * j := by rw [ord]; ring
    _ = p * (n*j) := by rw [scale]; ring

/-- The reduced denominator of the current weight ratio divides every
    root multiplicity of the preceding face. -/
theorem Adjacent.root_divisor [IsAlgClosed k] {Q : L k} {x y : k}
    (adj : Adjacent ρ σ r s P d p D T f b)
    (c : k) (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y) (u : k) :
    d ∣ D * b.rootMultiplicity u := by
  obtain ⟨n, e, ⟨_, A, g, z, v, w, ha, hz, par, hz', par', pv, scale⟩, he⟩ :=
    adj.critical c hc hj
  have hD : 0 < D := by
    have := adj.slope
    by_contra! h
    rw [show D = 0 by omega, Nat.mul_zero] at this
    omega
  have bal := critical_balance adj.positive.ne' adj.total adj.left hD adj.main ha hz par he hx hy hxy
  obtain ⟨m, h, ha'⟩ := numerator_exists adj.prior_positive.ne' adj.prior_total adj.prior pv hz'
  obtain ⟨pal, sc⟩ := adj.transfer ha hz ha' hz' scale bal
  have top := transfer_order adj.right sc (pal.multiplicity adj.right adj.prior.nz ha'.nz u)
  have bot := transfer_order adj.right scale (par'.multiplicity adj.right adj.prior.nz hz'.nz u)
  have div : d ∣ d*w.rootMultiplicity u + D*b.rootMultiplicity u := by
    refine ⟨h.rootMultiplicity u + b.rootMultiplicity u, ?_⟩
    rw [Nat.mul_add, top, bot, ← Nat.add_mul, ← Nat.add_mul, he]
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right d (w.rootMultiplicity u))).mpr div

end DegreeWindow
