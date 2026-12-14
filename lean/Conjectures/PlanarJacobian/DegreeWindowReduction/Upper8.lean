import Conjectures.PlanarJacobian.DegreeWindowReduction.Swap
import Conjectures.PlanarJacobian.DegreeWindowReduction.RightSide
import Mathlib.Algebra.Polynomial.Expand

namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k]

theorem embed_coeff_at (P : Plane k) (u : Exp) :
    (embed P).coeff (includeExp u) = P.coeff u :=
  Finsupp.mapDomain_apply_of_injective includeExp_inj (AddMonoidAlgebra.coeff P) u

theorem rotated_coeff_nat (P : Plane k) (i j : ℕ) :
    (rotated P).coeff ((j:ℤ),i) = (embed P).coeff ((i:ℤ),j) := by
  let u := toExp ((i:ℤ),j)
  have hv : includeExp (u.mapDomain switchVar) = ((j:ℤ),i) := by
    change (((u.mapDomain switchVar) 0 : ℤ), (u.mapDomain switchVar) 1) = _
    have h1 := Finsupp.mapDomain_apply_of_injective switchVar.injective u 1
    have h0 := Finsupp.mapDomain_apply_of_injective switchVar.injective u 0
    rw [show switchVar 1 = 0 by decide] at h1
    rw [show switchVar 0 = 1 by decide] at h0
    rw [h1,h0]
    simp [u, toExp]
  have hu : includeExp u = ((i:ℤ),j) := includeExp_toExp _ (by simp)
  rw [rotated, ← hv, ← hu, embed_coeff_at, embed_coeff_at,
      MvPolynomial.coeff_rename_mapDomain switchVar switchVar.injective]

private theorem rotated_nonneg {P : Plane k} {i : ℤ} {j : ℕ}
    (h : (i,j) ∈ (rotated P).coeff.support) : 0 ≤ i := by
  rw [rotated_support] at h
  obtain ⟨u, _, eq⟩ := Finset.mem_image.mp h
  have hi : (u 1 : ℤ) = i := congrArg Prod.fst eq
  rw [← hi]
  exact Int.natCast_nonneg _

/-- Rotation changes the spacing on the (4,-1) face from four to one.
    The translated index starts at two because the old y-exponent is nonnegative. -/
theorem upper_from_row {P : Plane k} {a α : k} (ha : a ≠ 0)
    (h : capped 4 (-1) 8 (embed P))
    (e : topRow 4 (-1) 8 (embed P) = C a * (X^4 - C α)^14) :
    UpperFour (rotated P) 2 α := by
  refine ⟨?_, a, ha, ?_⟩
  · rintro ⟨i,j⟩ he
    have hi := rotated_nonneg he
    have mem : ((j:ℤ),i.toNat) ∈ (embed P).coeff.support := by
      rw [Finsupp.mem_support_iff, ← rotated_coeff_nat, Int.toNat_of_nonneg hi]
      exact Finsupp.mem_support_iff.mp he
    have le := h _ mem
    dsimp only [wt] at le ⊢
    omega
  · intro j
    change (rotated P).coeff (4*(j:ℤ)-8,j) = (C a * X^2 * (X-C α)^14).coeff j
    rw [mul_assoc, mul_left_comm]
    by_cases low : j < 2
    · have div : X^2 ∣ X^2 * (C a * (X-C α)^14) := dvd_mul_right _ _
      rw [X_pow_dvd_iff.mp div j low]
      by_contra nz
      have := rotated_nonneg (Finsupp.mem_support_iff.mpr nz)
      omega
    obtain ⟨m,rfl⟩ : ∃ m, j = m+2 := ⟨j-2, by omega⟩
    rw [coeff_X_pow_mul, show 4*((m+2:ℕ):ℤ)-8 = ((4*m:ℕ):ℤ) by omega, rotated_coeff_nat]
    have hw : wt 4 (-1) (((m+2:ℕ):ℤ), 4*m) = 8 := by dsimp only [wt]; omega
    rw [← topRow_coeff (by decide) hw, e]
    have eq := coeff_expand_mul' (by decide : 0 < 4) (C a * (X-C α)^14) m
    rw [map_mul (expand k 4), map_pow (expand k 4), map_sub (expand k 4),
      expand_X, expand_C, expand_C] at eq
    exact eq

end DegreeWindow
