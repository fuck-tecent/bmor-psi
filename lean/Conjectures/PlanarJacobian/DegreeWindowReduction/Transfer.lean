import Conjectures.PlanarJacobian.DegreeWindowReduction.Hulls

noncomputable section
namespace DegreeWindow
open LaurentAudit MvPolynomial
variable {k : Type*} [Field k] [CharZero k]

def pLong : List Index := [(0,0),(-1,0),(48,14),(56,16),(32,8)]
def qLong : List Index := [(0,0),(2,1),(72,21),(84,24),(48,12)]
def pShort : List Index := [(0,0),(-1,0),(48,14),(56,16)]
def qShort : List Index := [(0,0),(2,1),(72,21),(84,24)]

def ChartPair (k : Type*) [Field k] : Prop :=
  ∃ (F G : L k) (c : k), c ≠ 0 ∧ jac F G = AddMonoidAlgebra.single (0,0) c ∧
    ((Chart F pLong ∧ Chart G qLong) ∨ (Chart F pShort ∧ Chart G qShort))

def Output (k : Type*) [Field k] : Prop :=
  ∃ P Q : Plane k, bracket P Q = X 0 ^ 2 ∧
    ((newton P = hull [(0,0),(1,0),(8,14),(8,16),(0,8)] ∧
      newton Q = hull [(0,0),(2,1),(12,21),(12,24),(0,12)]) ∨
     (newton P = hull [(0,0),(1,0),(8,14),(8,16)] ∧
      newton Q = hull [(0,0),(2,1),(12,21),(12,24)]))

theorem transfer_jacobian {F G : L k} {P Q : Plane k} {c : k}
    (hf : embed P = phi F) (hg : embed Q = phi G)
    (hj : jac F G = AddMonoidAlgebra.single (0,0) c) :
    bracket P Q = C (-c) * X 0 ^ 2 := by
  apply embed_inj
  rw [embed_bracket, hf, hg]
  have rule : jac (phi F) (phi G) =
      -AddMonoidAlgebra.single (2,0) (1 : k) * phi (jac F G) :=
    (Conjectures.PlanarJacobian.LaurentWindowSubstitution k).2.2 F G
  rw [rule, hj, phi_single, map_mul, embed_X_sq, C_apply, embed_monomial]
  simp [includeExp, AddMonoidAlgebra.single_mul_single, neg_mul,
    ← AddMonoidAlgebra.single_neg]

theorem normalize_bracket (P Q : Plane k) {b : k} (hb : b ≠ 0)
    (hj : bracket P Q = C b * X 0 ^ 2) :
    bracket (C b⁻¹ * P) Q = X 0 ^ 2 ∧ newton (C b⁻¹ * P) = newton P := by
  constructor
  · have sc : bracket (C b⁻¹ * P) Q = C b⁻¹ * bracket P Q := by
      simp only [bracket, pderiv_C_mul, mul_sub, mul_assoc]
    rw [sc, hj, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul]
  · have supp : (C b⁻¹ * P).support = P.support := by
      ext u
      simp [MvPolynomial.mem_support_iff, coeff_C_mul, hb]
    unfold newton
    rw [supp]

theorem transfer_pair {F G : L k} {c : k} {v w : List Index}
    (hc : c ≠ 0) (hj : jac F G = AddMonoidAlgebra.single (0,0) c)
    (hf : Chart F v) (hg : Chart G w)
    (hv : ∀ e ∈ v.map flipExp, 0 ≤ e.1) (hw : ∀ e ∈ w.map flipExp, 0 ≤ e.1) :
    ∃ P Q : Plane k, bracket P Q = X 0 ^ 2 ∧
      newton P = hull (v.map flipExp) ∧ newton Q = hull (w.map flipExp) := by
  obtain ⟨P, hp, ep⟩ := hf.realize hv
  obtain ⟨Q, hq, eq⟩ := hg.realize hw
  obtain ⟨h, e⟩ := normalize_bracket P Q (neg_ne_zero.mpr hc) (transfer_jacobian hp hq hj)
  exact ⟨_, Q, h, e.trans ep, eq⟩

theorem from_chart_pair (h : ChartPair k) : Output k := by
  obtain ⟨F, G, c, hc, hj, h⟩ := h
  rcases h with ⟨p, q⟩ | ⟨p, q⟩
  · obtain ⟨P, Q, hdet, hp, hq⟩ := transfer_pair hc hj p q (by decide) (by decide)
    exact ⟨P, Q, hdet, Or.inl ⟨hp, hq⟩⟩
  · obtain ⟨P, Q, hdet, hp, hq⟩ := transfer_pair hc hj p q (by decide) (by decide)
    exact ⟨P, Q, hdet, Or.inr ⟨hp, hq⟩⟩

end DegreeWindow
