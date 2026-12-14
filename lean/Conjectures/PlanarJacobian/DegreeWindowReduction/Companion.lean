import Conjectures.PlanarJacobian.DegreeWindowReduction.CompanionCore
import Conjectures.PlanarJacobian.DegreeWindowReduction.CompanionJac
import Conjectures.PlanarJacobian.DegreeWindowReduction.LeadingRow

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra

variable {k : Type*} [Field k] [CharZero k]
variable {ρ σ : ℤ} {d e n D : ℕ} {f g z : k[X]} {P A B : L k}

/-- A nonzero extremal row, with its (nonnegative) weight recorded. -/
structure RowAt (ρ σ : ℤ) (A : L k) (n : ℕ) (g : k[X]) : Prop where
  cap : capped ρ σ n A
  row : topRow ρ σ n A = g
  nz : g ≠ 0

theorem RowAt.le (h : RowAt ρ σ A n g) {m : ℤ} (hc : capped ρ σ m A) :
    (n : ℤ) ≤ m := by
  by_contra! lt
  exact h.nz (h.row.symm.trans (topRow_eq_zero_of_lt hc lt))

theorem RowAt.grid (h : RowAt ρ σ A n g) :
    ∃ i : ℤ, ρ * i + σ * g.natDegree = (n : ℤ) := by
  apply topRow_grid ρ σ n A
  rw [h.row]
  exact natDegree_mem_support_of_ne_zero h.nz

theorem RowAt.mul (ha : RowAt ρ σ A n g) (hb : RowAt ρ σ B e z) :
    RowAt ρ σ (A*B) (n+e) (g*z) := by
  refine ⟨?_, ?_, mul_ne_zero ha.nz hb.nz⟩
  · rw [Nat.cast_add]
    exact ha.cap.mul hb.cap
  · rw [Nat.cast_add, topRow_mul ha.cap hb.cap, ha.row, hb.row]

theorem RowAt.scalar (ρ σ : ℤ) {c : k} (hc : c ≠ 0) :
    RowAt ρ σ (single (0,0) c) 0 (C c) := by
  refine ⟨capped.single _ (by simp [wt]), ?_, C_ne_zero.mpr hc⟩
  simp [topRow_single, wt]

theorem RowAt.pow (ha : RowAt ρ σ A n g) (i : ℕ) :
    RowAt ρ σ (A^i) (i*n) (g^i) := by
  induction i with
  | zero =>
    rw [pow_zero, zero_mul, pow_zero]
    have ho := RowAt.scalar ρ σ (one_ne_zero (α := k))
    rw [map_one] at ho
    exact ho
  | succ i ih =>
    rw [pow_succ, Nat.succ_mul, pow_succ]
    exact ih.mul ha

theorem RowAt.scale (ha : RowAt ρ σ A n g) {c : k} (hc : c ≠ 0) :
    RowAt ρ σ (single (0,0) c * A) n (C c * g) := by
  simpa only [zero_add] using (RowAt.scalar ρ σ hc).mul ha

theorem cancel_row (hr : ρ ≠ 0) (hd : 0 < d)
    (hp : RowAt ρ σ P d f) (ha : RowAt ρ σ A n g) (par : parallelRow d f n g) :
    ∃ c : k, capped ρ σ ((↑(d*n) : ℤ)-1) (A^d - single (0,0) c * P^n) := by
  obtain ⟨c, hc, he⟩ := par.power_balance hd hp.nz ha.nz
  have h₁ := ha.pow d
  have h₂ := (hp.pow n).scale (neg_ne_zero.mpr hc)
  rw [Nat.mul_comm n d] at h₂
  refine ⟨c, ?_⟩
  rw [sub_eq_add_neg (A^d), ← neg_mul, ← single_neg]
  apply (h₁.cap.add h₂.cap).lower hr
  rw [topRow_add, h₁.row, h₂.row, he, map_neg, neg_mul, add_neg_cancel]

/-- A running pair A, [P,A] whose second row is parallel to that of P. -/
def descentPair (ρ σ : ℤ) (P : L k) (d : ℕ) (f : k[X]) (n e : ℕ) : Prop :=
  d ≤ e ∧ ∃ (A : L k) (g z : k[X]),
    RowAt ρ σ A n g ∧ RowAt ρ σ (jac P A) e z ∧ parallelRow d f e z

theorem numerator_exists (hr : ρ ≠ 0) (hs : ρ+σ = (D : ℤ))
    (hp : RowAt ρ σ P d f) (hde : d ≤ e) (hz : RowAt ρ σ (jac P A) e z) :
    ∃ n : ℕ, ∃ g : k[X], RowAt ρ σ A n g := by
  have ne : A ≠ 0 := by
    rintro rfl
    have zero : jac P 0 = 0 := by simp [jac, dx, dy]
    exact hz.nz (hz.row.symm.trans (by rw [zero, topRow_zero]))
  obtain ⟨i, cap, nz⟩ := exists_topRow σ hr ne
  have order := hz.le (hp.cap.jac cap)
  have nn : 0 ≤ i := by omega
  refine ⟨i.toNat, topRow ρ σ i A, ?_, ?_, nz⟩
  · rwa [Int.toNat_of_nonneg nn]
  · rw [Int.toNat_of_nonneg nn]

theorem pair_bound (hs : ρ+σ = (D : ℤ)) (hp : RowAt ρ σ P d f)
    (h : descentPair ρ σ P d f n e) : e+D ≤ n+d := by
  obtain ⟨_, _, _, _, ha, hz, _⟩ := h
  have := hz.le (hp.cap.jac ha.cap)
  omega

private theorem pair_lower (hr : ρ ≠ 0) (hs : ρ+σ = (D : ℤ))
    (hd : 0 < d) (hp : RowAt ρ σ P d f) (h : descentPair ρ σ P d f n e)
    (strict : e+D < n+d) :
    ∃ w < d*n, descentPair ρ σ P d f w ((d-1)*n+e) := by
  obtain ⟨de, A, g, z, ha, hz, par⟩ := h
  have aligned : parallelRow d f n g := by
    have high := topRow_jac hp.cap ha.cap
    rw [topRow_eq_zero_of_lt hz.cap (show (e : ℤ) < d+(n : ℤ)-(ρ+σ) by omega),
      mul_zero, hp.row, ha.row, Int.cast_natCast, Int.cast_natCast] at high
    exact high.symm
  obtain ⟨c, cap⟩ := cancel_row hr hd hp ha aligned
  let B := A^d - single (0,0) c * P^n
  have pos : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have dz : RowAt ρ σ (jac P B) ((d-1)*n+e) (C (d : k) * g^(d-1) * z) := by
    have eq : jac P B = single (0,0) (d : k) * A^(d-1) * jac P A := by
      have cut := companion_step_jac P A (d-1) n c
      rw [Nat.sub_add_cancel hd] at cut
      exact cut
    rw [eq]
    exact ((ha.pow (d-1)).scale pos).mul hz
  have de' : d ≤ (d-1)*n+e := by omega
  obtain ⟨w, b, hb⟩ := numerator_exists hr hs hp de' dz
  have small := hb.le cap
  refine ⟨w, ?_, de', B, b, _, hb, dz, ((aligned.pow (d-1)).scale (d : k)).mul par⟩
  omega

/-- Exact critical rows, before taking the quotient. -/
theorem critical_pair {Q : L k} (hr : ρ ≠ 0) (hs : ρ+σ = (D : ℤ))
    (hd : 0 < d) (hp : RowAt ρ σ P d f)
    (c : k) (hc : c ≠ 0) (hj : jac P Q = single (0,0) c) :
    ∃ n e, descentPair ρ σ P d f n e ∧ n+d = e+D := by
  have par : parallelRow d f d f := by unfold parallelRow; ring
  have hz : RowAt ρ σ (jac P (P*Q)) d (C c * f) := by
    rw [companion_initial_jac, hj, mul_comm P]
    exact hp.scale hc
  obtain ⟨n, g, ha⟩ := numerator_exists hr hs hp (le_refl d) hz
  have initial : descentPair ρ σ P d f n d :=
    ⟨le_refl d, P*Q, g, C c * f, ha, hz, par.scale c⟩
  exact companion_minimum hd initial (pair_bound hs hp) (pair_lower hr hs hd hp)

theorem exists_companion [IsAlgClosed k] {Q : L k}
    (hr : ρ ≠ 0) (hs : ρ+σ = (D : ℤ)) (hd : 0 < d)
    (capP : capped ρ σ d P) (nz : topRow ρ σ d P ≠ 0)
    (c : k) (hc : c ≠ 0) (hj : jac P Q = single (0,0) c) :
    let r := topRow ρ σ d P
    ∃ W : k[X], (C (d : k) * r * W.derivative - C (D : k) * r.derivative * W =
      C (ρ : k) * r) ∧ ∃ i : ℤ, ρ*i + σ*W.natDegree = (D : ℤ) := by
  let r := topRow ρ σ d P
  have hp : RowAt ρ σ P d r := ⟨capP, rfl, nz⟩
  obtain ⟨u, v, ⟨_, A, g, z, ha, hz, par⟩, he⟩ := critical_pair hr hs hd hp c hc hj
  have eq := topRow_jac hp.cap ha.cap
  rw [show (d : ℤ) + u - (ρ+σ) = v by omega, hz.row, hp.row, ha.row,
    Int.cast_natCast, Int.cast_natCast] at eq
  obtain ⟨W, hw, ode⟩ := companion_quotient hd hp.nz hz.nz he par eq.symm
  refine ⟨W, ode, ?_⟩
  have nw : W ≠ 0 := by
    intro zero
    apply mul_ne_zero hp.nz ha.nz
    rw [hw, zero, mul_zero]
  obtain ⟨i, hi⟩ := hp.grid
  obtain ⟨j, hj'⟩ := ha.grid
  obtain ⟨l, hl⟩ := hz.grid
  have deg := congrArg natDegree hw
  rw [natDegree_mul hp.nz ha.nz, natDegree_mul hz.nz nw] at deg
  have hcast : (r.natDegree : ℤ) + g.natDegree = z.natDegree + (W.natDegree : ℤ) := by
    exact_mod_cast deg
  refine ⟨i+j-l, ?_⟩
  have hm : (u : ℤ) + d = v + (D : ℤ) := by exact_mod_cast he
  linear_combination hi + hj' - hl + hm - σ * hcast

end DegreeWindow
