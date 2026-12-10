import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27TwoPartials

open Matrix
namespace ParshinThickness

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem signed_relation_outside (J : Matrix (Fin (n+1)) (Fin (n+1+1)) R)
    (a : Fin (n+1+1)) (j l : Fin (n+1)) (h : deletingMinor J a = 0) :
    ∑ k : Fin (n+1), ((-1 : R) ^ (k : ℕ) * (J.submatrix k.succAbove (a.succAbove ∘ j.succAbove)).det)
      * J k (a.succAbove l) = 0 := by
  let M := J.submatrix id a.succAbove
  have hh := congrArg (fun C : Matrix (Fin (n+1)) (Fin (n+1)) R => C j l) (adjugate_mul M)
  change (∑ k, M.adjugate j k * J k (a.succAbove l)) = M.det * (1 : Matrix _ _ R) j l at hh
  change M.det = 0 at h
  rw [h, zero_mul] at hh
  apply (isUnit_neg_one (α := R) |>.pow (j : ℕ)).mul_right_inj.mp
  rw [mul_zero, Finset.mul_sum, ← hh]
  apply Finset.sum_congr rfl
  intro k _
  rw [adjugate_fin_succ_eq_det_submatrix, pow_add]
  change _ = ((-1 : R) ^ (k : ℕ) * (-1 : R) ^ (j : ℕ) *
    (J.submatrix k.succAbove (a.succAbove ∘ j.succAbove)).det) * J k (a.succAbove l)
  ring

/-- At a point of the critical locus, the remaining row is already
a linear combination of the independent rows on tangent vectors. -/
theorem missing_row_kills_vector (J : Matrix (Fin (n+1)) (Fin (n+1+1)) R)
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))
    (hu : IsUnit (J.submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    (ha : deletingMinor J a = 0) (hc : deletingMinor J (a.succAbove j) = 0)
    (v : Fin (n+1+1) → R) (h : ∀ l, (J *ᵥ v) (i.succAbove l) = 0) :
    (J *ᵥ v) i = 0 := by
  classical
  let E := fun k : Fin (n+1) => (-1 : R) ^ (k : ℕ) *
    (J.submatrix k.succAbove (a.succAbove ∘ j.succAbove)).det
  let c := a.succAbove j
  let t := j.predAbove a
  have ht : c.succAbove t = a := Fin.succAbove_succAbove_predAbove _ _
  have hcol : (c.succAbove ∘ t.succAbove) = (a.succAbove ∘ j.succAbove) := by
    funext l
    exact Fin.succAbove_succAbove_succAbove_predAbove a j l
  have hE : E ᵥ* J = 0 := by
    funext x
    refine Fin.succAboveCases a ?_ (fun l => signed_relation_outside J a j l ha) x
    have he := signed_relation_outside J c t t hc
    rwa [ht, hcol] at he
  have hz : E ⬝ᵥ (J *ᵥ v) = 0 := by rw [dotProduct_mulVec, hE, zero_dotProduct]
  change (∑ k, E k * (J *ᵥ v) k) = 0 at hz
  rw [Fin.sum_univ_succAbove _ i] at hz
  simp only [h, mul_zero, Finset.sum_const_zero, add_zero] at hz
  have hunit : IsUnit (E i) := (isUnit_neg_one.pow _).mul hu
  exact hunit.mul_right_inj.mp (by simpa using hz)

end ParshinThickness
