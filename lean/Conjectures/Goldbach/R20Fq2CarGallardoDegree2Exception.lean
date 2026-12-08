import Mathlib

namespace fq2NS

open Polynomial

theorem shape (P : Polynomial (ZMod 2)) (hm : P.Monic) (hd : P.natDegree = 2) :
    P = X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp [coeff_C]
  · have h := hm.leadingCoeff
    rw [Polynomial.leadingCoeff, hd] at h
    simp [h]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [coeff_X_pow]

theorem noroot (P : Polynomial (ZMod 2)) (hi : Irreducible P) (hd : P.natDegree = 2)
    (x : ZMod 2) : P.eval x ≠ 0 := by
  intro h
  have h2 := Polynomial.degree_eq_one_of_irreducible_of_root hi h
  rw [degree_eq_natDegree hi.ne_zero, hd] at h2
  exact absurd h2 (by decide)

theorem cases2 : ∀ a b : ZMod 2, b ≠ 0 → 1 + a + b ≠ 0 → a = 1 ∧ b = 1 := by decide

end fq2NS

theorem Conjectures.Goldbach.R20Fq2CarGallardoDegree2Exception : (by
    classical
    exact ¬ ∃ P Q : Polynomial (ZMod 2), P.Monic ∧ Irreducible P ∧ P.natDegree = 2 ∧
      Squarefree Q ∧ Q.natDegree ≤ 2 ∧
      (Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1 = P + Q) := by
  rintro ⟨P, Q, hm, hi, hd, hsq, hqd, heq⟩
  have hs := fq2NS.shape P hm hd
  have h0 := fq2NS.noroot P hi hd 0
  have h1 := fq2NS.noroot P hi hd 1
  rw [hs] at h0 h1 heq
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X] at h0 h1
  have h0' : P.coeff 0 ≠ 0 := by simpa using h0
  have h1' : 1 + P.coeff 1 + P.coeff 0 ≠ 0 := by simpa using h1
  obtain ⟨ha, hb⟩ := fq2NS.cases2 _ _ h0' h1'
  rw [ha, hb] at heq
  simp only [map_one, one_mul] at heq
  have hQ : Q = 0 := by linear_combination -heq
  rw [hQ] at hsq
  exact not_squarefree_zero hsq
