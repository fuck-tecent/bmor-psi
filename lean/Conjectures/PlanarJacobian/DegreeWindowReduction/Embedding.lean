import Conjectures.PlanarJacobian.LaurentWindowSubstitution

noncomputable section
namespace DegreeWindow
open LaurentAudit MvPolynomial

abbrev Plane (k : Type*) [Field k] := MvPolynomial (Fin 2) k
abbrev Exp := Fin 2 →₀ ℕ
abbrev Index := ℤ × ℕ
variable {k : Type*} [Field k]

def bracket (F G : Plane k) : Plane k :=
  pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G

def includeExp : Exp →+ Index where
  toFun u := ((u 0 : ℤ), u 1)
  map_zero' := by simp
  map_add' := by intro u v; simp

theorem includeExp_inj : Function.Injective includeExp := by
  intro u v h
  change ((u 0 : ℤ), u 1) = ((v 0 : ℤ), v 1) at h
  simp only [Prod.mk.injEq, Nat.cast_inj] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

def embed : Plane k →+* L k := AddMonoidAlgebra.mapDomainRingHom k includeExp

theorem embed_inj : Function.Injective (embed (k := k)) :=
  AddMonoidAlgebra.mapDomain_injective includeExp_inj

theorem embed_monomial (u : Exp) (c : k) :
    embed (monomial u c) = AddMonoidAlgebra.single (includeExp u) c :=
  AddMonoidAlgebra.mapDomain_single

def toExp (p : Index) : Exp := Finsupp.single 0 p.1.toNat + Finsupp.single 1 p.2

theorem includeExp_toExp (p : Index) (hp : 0 ≤ p.1) : includeExp (toExp p) = p := by
  change (((toExp p) 0 : ℤ), (toExp p) 1) = p
  simp [toExp, Finsupp.single_apply, Int.toNat_of_nonneg hp]

theorem exists_plane (F : L k) (h : ∀ p ∈ F.coeff.support, 0 ≤ p.1) :
    ∃ P : Plane k, embed P = F := by
  refine ⟨AddMonoidAlgebra.mapDomain toExp F, ?_⟩
  apply AddMonoidAlgebra.coeff_injective
  change Finsupp.mapDomain includeExp (Finsupp.mapDomain toExp F.coeff) = F.coeff
  rw [← Finsupp.mapDomain_comp]
  exact (Finsupp.mapDomain_congr (g := id) (fun p hp =>
    includeExp_toExp p (h p hp))).trans Finsupp.mapDomain_id

theorem embed_dx (P : Plane k) : embed (pderiv 0 P) = dx (embed P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add, map_add, map_add, dx_add, hp, hq]
  | monomial u c =>
    rw [pderiv_monomial, embed_monomial, embed_monomial, dx_single]
    by_cases h : u 0 = 0
    · simp [includeExp, h]
    have e : includeExp (u - Finsupp.single 0 1) = ((includeExp u).1 - 1, (includeExp u).2) := by
      simp [includeExp, Finsupp.single_apply, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
    rw [e]
    simp [includeExp, mul_comm]

theorem embed_dy (P : Plane k) : embed (pderiv 1 P) = dy (embed P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add, map_add, map_add, dy_add, hp, hq]
  | monomial u c =>
    rw [pderiv_monomial, embed_monomial, embed_monomial, dy_single]
    simp [includeExp, Finsupp.single_apply, mul_comm]

theorem embed_bracket (P Q : Plane k) :
    embed (bracket P Q) = jac (embed P) (embed Q) := by
  simp only [bracket, map_sub, map_mul, embed_dx, embed_dy, jac]

theorem embed_X_sq : embed ((X 0 : Plane k) ^ 2) = AddMonoidAlgebra.single (2, 0) 1 := by
  rw [X_pow_eq_monomial, embed_monomial]
  simp [includeExp, Finsupp.single_apply]

end DegreeWindow
