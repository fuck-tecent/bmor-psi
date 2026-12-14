import Mathlib
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.DetGlue
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.Reduction

namespace HeegnerForm

private theorem principal_reduced {d : ℕ} (hmod : d % 4 = 3) :
    Reduced d (1, 1, (ELEM.cq d : ℤ)) := by
  have hc : 4 * ELEM.cq d = d + 1 := by unfold ELEM.cq; omega
  norm_num [Reduced]
  omega

private theorem represented_of_not_inert {d p : ℕ}
    (hs : Squarefree d) (hmod : d % 4 = 3) (hu : ∃! t, Reduced d t)
    (hp : p.Prime) (hni : ¬ ELEM.IsInert (ELEM.cq d) p) :
    ∃ a b : ℤ, a^2 + a*b + (ELEM.cq d : ℤ)*b^2 = p := by
  obtain ⟨z, k, hk⟩ := ELEM.exists_dvd_of_not_isInert hp hni
  have hc : 4 * ELEM.cq d = d + 1 := by unfold ELEM.cq; omega
  have hcz : 4 * (ELEM.cq d : ℤ) = d + 1 := by exact_mod_cast hc
  have hdisc : (2*z-1)^2 - 4*(p:ℤ)*k = -(d:ℤ) := by
    linear_combination 4 * hk - hcz
  obtain ⟨t, ht, x, y, hxy⟩ := HeegnerReduction.exists_reduced_rep_leading
    (a := (p:ℤ)) (by exact_mod_cast hp.pos) (by omega) hs hdisc
  rw [hu.unique ht (principal_reduced hmod)] at hxy
  exact ⟨x, y, by simpa using hxy⟩

private theorem prime_not_square_int {p : ℕ} (hp : p.Prime) (x : ℤ) :
    x^2 ≠ (p:ℤ) := by
  intro h
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare ⟨x, by simpa [pow_two] using h.symm⟩

private theorem small_prime_inert {d p : ℕ}
    (hs : Squarefree d) (hmod : d % 4 = 3) (hu : ∃! t, Reduced d t)
    (hp : p.Prime) (hsmall : 4*p < d) : ELEM.IsInert (ELEM.cq d) p := by
  by_contra hni
  obtain ⟨x, y, hxy⟩ := represented_of_not_inert hs hmod hu hp hni
  by_cases hy : y = 0
  · exact prime_not_square_int hp x (by simpa [hy] using hxy)
  have hc : 4 * ELEM.cq d = d + 1 := by unfold ELEM.cq; omega
  have hcz : 4 * (ELEM.cq d : ℤ) = d + 1 := by exact_mod_cast hc
  have he : (2*x+y)^2 + (d:ℤ)*y^2 = 4*(p:ℤ) := by
    linear_combination 4 * hxy - y^2 * hcz
  have hy2 : (1:ℤ) ≤ y^2 := by
    have := sq_pos_of_ne_zero hy
    omega
  have hbound := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (d:ℤ) by positivity)
  have hsmall' : 4 * (p:ℤ) < (d:ℤ) := by exact_mod_cast hsmall
  linarith [sq_nonneg (2*x+y)]

/-- The unique reduced form supplies the inertness and norm-representation
conditions of the determinant argument. The least-factor argument follows
Peter W. Murphy's tenth-discriminant formalization, version 1.3.0
(Zenodo 23665245, Apache-2.0). -/
theorem analytic_setting {d : ℕ} (hd : 32768 ≤ d) (hs : Squarefree d)
    (h8 : d % 8 = 3) (hu : ∃! t, Reduced d t) : ELEM.AnalyticSetting d := by
  have h4 : d % 4 = 3 := by omega
  have hinert := fun p (hp : p.Prime) (hsmall : 4*p < d) =>
    small_prime_inert hs h4 hu hp hsmall
  refine ⟨hd, ?_, h8, hinert, fun _ => represented_of_not_inert hs h4 hu⟩
  by_contra hnp
  have hpp := Nat.minFac_prime (show d ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < d by omega) hnp
  have hp2 : d.minFac % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h | h
    · have : 2 ∣ d := h ▸ Nat.minFac_dvd d
      omega
    · exact h
  have hp4 : 4 * d.minFac < d := by
    have := hpp.two_le
    nlinarith
  exact ELEM.not_isInert_of_dvd_q hpp hp2 h4 (Nat.minFac_dvd d) (hinert _ hpp hp4)

end HeegnerForm
