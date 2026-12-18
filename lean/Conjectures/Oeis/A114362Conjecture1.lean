import Mathlib
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 The Formal Conjectures Authors (statement).
-- Adapted from FormalConjectures/OEIS/114362.lean, OeisA114362.conjecture1.
-- Thomas Ordowski's conjecture, https://oeis.org/A114362.
-- The independence theorem is the OpenAI/math port by aeterrno-amora,
-- goldbach-proofs commit 566d9dd83b31809fc5bf5d53a812020395298f08.

private theorem bee_even_mem (n : ℕ) (hn : 1 < n) :
    riemannZeta (2*n : ℂ) ∈ Algebra.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ) := by
  let S := Algebra.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ)
  have hπ : (Real.pi : ℂ) ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hq (q : ℚ) : (q : ℂ) ∈ S := by simpa using S.algebraMap_mem q
  have ht : (2 : ℂ) ∈ S := by simp
  have hf : ((Nat.factorial (2*n) : ℂ)⁻¹) ∈ S := by
    simpa using hq ((Nat.factorial (2*n) : ℚ)⁻¹)
  rw [riemannZeta_two_mul_nat (by omega : n ≠ 0), div_eq_mul_inv]
  exact S.mul_mem (S.mul_mem (S.mul_mem
    (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (S.pow_mem ht _))
    (S.pow_mem hπ _)) (hq _)) hf

private theorem bee_even_ratio (n : ℕ) (hn : 1 < n)
    (ht : Transcendental (Algebra.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ))
      (riemannZeta (n : ℂ))) :
    Irrational ((riemannZeta (2*n : ℂ) / riemannZeta (n : ℂ)^2).re) := by
  have hnr : (1 : ℝ) < n := by exact_mod_cast hn
  have h2r : (1 : ℝ) < 2*n := by linarith
  have hzi : (riemannZeta (n : ℂ)).im = 0 := by
    simpa using riemannZeta_im_eq_zero_of_one_lt hnr
  have hwi : (riemannZeta (2*n : ℂ)).im = 0 := by
    simpa using riemannZeta_im_eq_zero_of_one_lt h2r
  have hz : riemannZeta (n : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simpa using hnr)
  have hw : riemannZeta (2*n : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simpa using h2r)
  rintro ⟨q, hq⟩
  have hqc : (q : ℂ) = riemannZeta (2*n : ℂ) / riemannZeta (n : ℂ)^2 := by
    apply Complex.ext
    · exact hq
    · simp [Complex.div_im, pow_two, Complex.mul_im, hzi, hwi]
  have hqn : (q : ℂ) ≠ 0 := hqc.symm ▸ div_ne_zero hw (pow_ne_zero _ hz)
  have hm := (eq_div_iff (pow_ne_zero 2 hz)).mp hqc
  let S := Algebra.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ)
  have hqinv : (q : ℂ)⁻¹ ∈ S := by simpa using S.algebraMap_mem q⁻¹
  have hmem : riemannZeta (n : ℂ)^2 ∈ S := by
    have h := S.mul_mem hqinv (bee_even_mem n hn)
    rw [← hm, inv_mul_cancel_left₀ hqn] at h
    exact h
  exact (ht.pow (by decide : 0 < (2 : ℕ))) (isAlgebraic_algebraMap (⟨_, hmem⟩ : S))

private theorem bee_ratio_finish (h : (by
  classical
  exact
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
          | (none : Option ℕ) => (Real.pi : ℂ)
          | some n => riemannZeta (2 * n + 3)))) : (by
  classical
  exact
    ∀ (n : ℕ) (hn_gt_one : 1 < n) (hn_odd : Odd n), Irrational ((riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).re)) := by
  intro n hn hodd
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2*k+3 := by
    obtain ⟨m,hm⟩ := hodd
    exact ⟨m-1, by omega⟩
  let f : Option ℕ → ℂ := fun
    | none => (Real.pi : ℂ)
    | some j => riemannZeta (2*j+3)
  have hi : AlgebraicIndependent ℚ f :=
    h.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have ht := hi.transcendental_adjoin (i := some k) (s := {none}) (by simp)
  rw [Set.image_singleton] at ht
  apply bee_even_ratio n hn
  have he : (n : ℂ) = 2*(k : ℂ)+3 := by rw [hk]; push_cast; ring
  rw [he]
  exact ht

theorem Conjectures.Oeis.A114362Conjecture1 : (by
  classical
  exact
    ∀ (n : ℕ) (hn_gt_one : 1 < n) (hn_odd : Odd n), Irrational ((riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).re)) := by
  exact bee_ratio_finish Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta
