import Conjectures.PlanarJacobian.DegreeWindowReduction.Ramification
import Conjectures.PlanarJacobian.DegreeWindowReduction.EdgeSteps

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k]
variable {ρ σ τ : ℤ} {d gap u m j n : ℕ} {F G : L k} {f R : k[X]} {a α c : k}

/-- The part of the prior row needed by the next descent. The powers
in the premise refer to the square row of the first polynomial. -/
def StepOrder (b : k[X]) (n : ℕ) : Prop :=
  ∀ d D : ℕ, 0 < d → (∀ x : k, 2*d ∣ D*b.rootMultiplicity x) → d / Nat.gcd d D ∣ n

theorem StepOrder.center [CharZero k] [IsAlgClosed k]
    (ha : a ≠ 0) (hg : 0 < gap) (h0 : R.eval 0 ≠ 0)
    (shape : f = X^j * R.comp (X^gap)) (len : R.natDegree = n) (α : k) :
    StepOrder (C a * (f.comp (X+C α))^2) n := by
  have nz : R.comp (X^gap) ≠ 0 := by
    intro he
    have h := congrArg (Polynomial.eval 0) he
    simp [eval_comp, zero_pow hg.ne', h0] at h
  have nf : f ≠ 0 := by rw [shape]; exact mul_ne_zero (pow_ne_zero j X_ne_zero) nz
  intro d D hd hu
  rw [← len]
  apply gap_divisor (j := j) hd hg h0
  rw [← shape]
  exact unshift_divisor (α := α) ha nf rfl hu

theorem StepOrder.direct [CharZero k] [IsAlgClosed k]
    (ha : a ≠ 0) (hg : 0 < gap) (h0 : R.eval 0 ≠ 0)
    (shape : f = X^j * R.comp (X^gap)) (len : R.natDegree = n) :
    StepOrder (C a * f^2) n := by
  simpa using StepOrder.center ha hg h0 shape len 0

theorem Adjacent.steps_of_order [CharZero k] [IsAlgClosed k] {P Q : L k}
    {r s : ℤ} {p D T : ℕ} {b : k[X]} {x y : k}
    (adj : Adjacent ρ σ r s P (2*d) p D T f b) (hc : c ≠ 0)
    (hj : jac P Q = single (0,0) c)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y) (ord : StepOrder b n) :
    d / Nat.gcd d D ∣ n :=
  ord d D (by have := adj.left; omega) (adj.root_divisor c hc hj hx hy hxy)

/-- Ramify by the reduced denominator, then move the chosen nonzero root
to the origin in the integral row coordinate. -/
def centerRow (gap : ℕ) (τ : ℤ) (α : k) (F : L k) : L k :=
  shiftMap (-τ) α (ramify gap F)

theorem centerRow_jac [CharZero k] (hg : 0 < gap) (hc : c ≠ 0)
    (hj : jac F G = single (0,0) c) (τ : ℤ) (α : k) :
    jac (centerRow gap τ α F) (centerRow gap τ α G) = single (0,0) ((gap:k)*c) ∧
      (gap:k)*c ≠ 0 := by
  obtain ⟨eq,nz⟩ := ramify_unit hg hc hj
  exact ⟨by rw [centerRow, centerRow, shiftMap_jac, eq, shiftMap_constant], nz⟩

private theorem centerLine (F : L k) (τ v : ℤ) :
    Line (-τ) F (-v) (topRow 1 τ v F) := by
  intro j
  exact (topRow_coeff (i := -τ*(j:ℤ)- -v) (j := j) (σ := τ) (d := v)
    (by decide : (1:ℤ) ≠ 0) (by unfold wt; ring) F).symm

theorem RowAt.center (h : RowAt ρ σ F d f) (hg : 0 < gap) (hr : 0 < ρ)
    (hs : ρ*τ = (gap:ℤ)*σ+(gap-1:ℤ)*ρ) (hw : ρ*u = (gap:ℤ)*d) (α : k) :
    RowAt 1 τ (centerRow gap τ α F) u (f.comp (X+C α)) := by
  obtain ⟨cap,eq⟩ := ramify_integer_row hg hr hs hw h.cap
  rw [h.row] at eq
  have shift : Shift (-τ) α (ramify gap F) (centerRow gap τ α F) := shiftMap_spec α _
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y⟩ hm
    obtain ⟨i,_,hi⟩ := shift.source hm
    have hh := cap _ hi
    dsimp only [wt] at hh ⊢
    linear_combination hh
  · have row := centerLine (ramify gap F) τ u
    rw [eq] at row
    exact (centerLine _ τ u).unique (shift.row row)
  · rw [Ne, comp_X_add_C_eq_zero_iff]
    exact h.nz

theorem RowAt.low_endpoint {i : ℤ} (h : RowAt ρ σ F d f) (hr : ρ ≠ 0)
    (ord : f.rootMultiplicity 0 = j) (hw : ρ*i + σ*j = d) :
    F.coeff (i,j) ≠ 0 ∧ ∀ e ∈ F.coeff.support, wt ρ σ e = d → j ≤ e.2 := by
  constructor
  · rw [← topRow_coeff hr (show wt ρ σ (i,j) = d from hw), h.row]
    have mem : f.rootMultiplicity 0 ∈ f.support := by
      rw [rootMultiplicity_eq_natTrailingDegree']
      exact natTrailingDegree_mem_support_of_ne_zero h.nz
    rw [ord] at mem
    exact mem_support_iff.mp mem
  · rintro ⟨x,y⟩ hm hx
    have mem : y ∈ f.support := by
      apply mem_support_iff.mpr
      rw [← h.row, topRow_coeff hr hx]
      exact Finsupp.mem_support_iff.mp hm
    rw [← ord, rootMultiplicity_eq_natTrailingDegree']
    exact natTrailingDegree_le_of_mem_supp y mem

theorem RowAt.center_power (h : RowAt ρ σ F d (C a * f^m)) (hg : 0 < gap) (hr : 0 < ρ)
    (hs : ρ*τ = (gap:ℤ)*σ+(gap-1:ℤ)*ρ) (hw : ρ*u = (gap:ℤ)*d) (α : k) :
    RowAt 1 τ (centerRow gap τ α F) u (C a * (f.comp (X+C α))^m) := by
  simpa only [mul_comp, C_comp, pow_comp] using h.center hg hr hs hw α

theorem centered_order (ha : a ≠ 0) (nf : f ≠ 0) (ord : f.rootMultiplicity α = j) (m : ℕ) :
    (C a * (f.comp (X+C α))^m).rootMultiplicity 0 = m*j := by
  have nz : f.comp (X+C α) ≠ 0 := by rwa [Ne, comp_X_add_C_eq_zero_iff]
  have eq : (f.comp (X+C α)).rootMultiplicity 0 = j := by
    simpa [ord] using rootMultiplicity_comp_C_mul_X_add_C f 1 α 0 isUnit_one
  rw [rootMultiplicity_C_mul ha]
  induction m with
  | zero => simp [rootMultiplicity_eq_zero, IsRoot]
  | succ m ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ nz) nz), ih, eq, Nat.succ_mul]

theorem direct_order (ha : a ≠ 0) (nf : f ≠ 0) (ord : f.rootMultiplicity 0 = j) (m : ℕ) :
    (C a * f^m).rootMultiplicity 0 = m*j := by
  simpa using centered_order ha nf ord m

end DegreeWindow
