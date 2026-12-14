import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Int.Interval
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.MvHasseDeriv

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.PolynomialGrid
section

open Finset

noncomputable section

namespace Polynomial

theorem exists_eval_hasseDeriv_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {F : R[X]} (hF : F ≠ 0) {e B : ℕ} (hB : 0 < B) (hdeg : F.natDegree ≤ e) :
    ∃ z : ℤ, z.natAbs ≤ B ∧ ∃ i : ℕ, B * i ≤ e ∧ (hasseDeriv i F).eval (z : R) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hMB : B * (e / B) ≤ e := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self e B
  have hdvd : ∀ z : ℤ, z.natAbs ≤ B → (X - C ((z : R))) ^ (e / B + 1) ∣ F := by
    intro z hz
    have h0 : (X : R[X]) ^ (e / B + 1) ∣ taylor (z : R) F := by
      rw [X_pow_dvd_iff]
      intro d hd
      rw [taylor_coeff]
      exact hcon z hz d (le_trans (Nat.mul_le_mul_left B (by omega)) hMB)
    obtain ⟨q, hq⟩ := h0
    refine ⟨taylor (-(z : R)) q, ?_⟩
    have hinv : taylor (-(z : R)) (taylor (z : R) F) = F := by
      rw [taylor_taylor, neg_add_cancel, taylor_zero]
    calc F = taylor (-(z : R)) (taylor (z : R) F) := hinv.symm
      _ = taylorAlgHom (-(z : R)) ((X : R[X]) ^ (e / B + 1) * q) := by rw [hq]; rfl
      _ = (X - C (z : R)) ^ (e / B + 1) * taylor (-(z : R)) q := by
          rw [map_mul, map_pow]
          have hx : (taylorAlgHom (-(z : R))) X = X - C (z : R) := by
            rw [show (taylorAlgHom (-(z : R))) X = taylor (-(z : R)) X from rfl, taylor_X, map_neg,
              ← sub_eq_add_neg]
          rw [hx]
          rfl
  have hmul : ∀ z : ℤ, z.natAbs ≤ B → e / B + 1 ≤ rootMultiplicity ((z : R)) F :=
    fun z hz ↦ (le_rootMultiplicity_iff hF).mpr (hdvd z hz)
  set Z : Finset R := (Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun z : ℤ ↦ (z : R)) with hZ
  have hcard : #Z = 2 * B + 1 := by
    rw [hZ, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  have hcount : ∀ z ∈ Z, e / B + 1 ≤ F.roots.count z := by
    intro z hzZ
    rw [hZ, Finset.mem_image] at hzZ
    obtain ⟨w, hw, rfl⟩ := hzZ
    rw [Finset.mem_Icc] at hw
    rw [count_roots]
    exact hmul w (by omega)
  have hsub : Z ⊆ F.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, ← Multiset.count_pos]
    exact lt_of_lt_of_le (Nat.succ_pos _) (hcount z hz)
  have h1 : ∑ z ∈ Z, F.roots.count z ≤ Multiset.card F.roots := by
    rw [← Multiset.toFinset_sum_count_eq F.roots]
    exact Finset.sum_le_sum_of_subset hsub
  have h2 : #Z * (e / B + 1) ≤ ∑ z ∈ Z, F.roots.count z := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_le_sum fun z hz ↦ by simpa using hcount z hz
  have h3 : Multiset.card F.roots ≤ e := le_trans (card_roots' F) hdeg
  have h4 : e < B * (e / B + 1) := by
    have h5 := Nat.div_add_mod e B
    have h6 := Nat.mod_lt e hB
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h7 : B * (e / B + 1) ≤ #Z * (e / B + 1) := by
    rw [hcard]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

end Polynomial

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [DecidableEq σ]

theorem prod_update_eq (n : σ →₀ ℕ) (g : σ → R) (a : σ) (t : R) :
    (n.prod fun j k ↦ (Function.update g a t) j ^ k)
      = t ^ n a * ∏ j ∈ n.support.erase a, g j ^ n j := by
  classical
  rw [Finsupp.prod]
  by_cases ha : a ∈ n.support
  · rw [← Finset.mul_prod_erase _ _ ha, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  · rw [Finset.erase_eq_of_notMem ha, Finsupp.notMem_support_iff.mp ha, pow_zero, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (by rintro rfl; exact ha hj)]

theorem erase_support_sub_single (m : σ →₀ ℕ) (a : σ) (i : ℕ) :
    (m - Finsupp.single a i).support.erase a = m.support.erase a := by
  ext j
  simp only [Finset.mem_erase, Finsupp.mem_support_iff, Finsupp.tsub_apply, ne_eq,
    and_congr_right_iff]
  intro hj
  rw [Finsupp.single_eq_of_ne hj, Nat.sub_zero]

noncomputable def toPolynomial (a : σ) (u : σ → R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval (Function.update (fun j ↦ Polynomial.C (u j)) a Polynomial.X)

theorem toPolynomial_monomial (a : σ) (u : σ → R) (m : σ →₀ ℕ) (b : R) :
    toPolynomial a u (monomial m b)
      = Polynomial.C (b * ∏ j ∈ m.support.erase a, u j ^ m j) * Polynomial.X ^ m a := by
  rw [toPolynomial, aeval_monomial, prod_update_eq]
  simp only [map_mul, map_prod, map_pow, Polynomial.algebraMap_eq]
  ring

theorem natDegree_toPolynomial_le (a : σ) (u : σ → R) (P : MvPolynomial σ R) :
    (toPolynomial a u P).natDegree ≤ P.degreeOf a := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [toPolynomial_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  exact le_trans (Polynomial.natDegree_monomial_le _) (degreeOf_le_iff.mp (le_refl _) m hm)

theorem eval_hasseDeriv_toPolynomial (a : σ) (u : σ → R) (t : R) (i : ℕ)
    (P : MvPolynomial σ R) :
    (Polynomial.hasseDeriv i (toPolynomial a u P)).eval t
      = eval (Function.update u a t) (hasseDeriv (Finsupp.single a i) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m b =>
      rw [toPolynomial_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, hasseDeriv_monomial,
        Finsupp.prod_single_index (by simp), eval_monomial, prod_update_eq,
        Finsupp.tsub_apply, Finsupp.single_eq_same, erase_support_sub_single]
      have hj : ∀ j ∈ m.support.erase a, u j ^ (m - Finsupp.single a i) j = u j ^ m j := by
        intro j hj
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), Nat.sub_zero]
      rw [Finset.prod_congr rfl hj]
      ring
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, Polynomial.eval_add, hp, hq]

theorem exists_eval_hasseDeriv_ne_zero {k : Type*} [Field k] [CharZero k] {σ : Type*}
    [Finite σ] {f : MvPolynomial σ k} (hf : f ≠ 0) {e : σ → ℕ}
    (he : ∀ j, f.degreeOf j ≤ e j) {B : ℕ} (hB : 0 < B) :
    ∃ z : σ → ℤ, (∀ j, (z j).natAbs ≤ B) ∧ ∃ i : σ →₀ ℕ, (∀ j, B * i j ≤ e j) ∧
      eval (fun j ↦ ((z j : k))) (hasseDeriv i f) ≠ 0 := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have : Infinite k := CharZero.infinite k
  obtain ⟨w, hw⟩ : ∃ w : σ → k, eval w f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (MvPolynomial.funext fun x ↦ by rw [hcon x, map_zero])
  have key : ∀ s : Finset σ, ∃ z : σ → ℤ, (∀ j, (z j).natAbs ≤ B) ∧ ∃ i : σ →₀ ℕ,
      (∀ j, B * i j ≤ e j) ∧ (∀ j, j ∉ s → i j = 0) ∧
      eval (fun j ↦ if j ∈ s then ((z j : k)) else w j) (hasseDeriv i f) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨fun _ ↦ 0, fun j ↦ by simp, 0, fun j ↦ by simp, fun j _ ↦ rfl, ?_⟩
        simpa [hasseDeriv_zero_apply] using hw
    | insert a s ha ih =>
        obtain ⟨z, hz, i, hi, hisupp, hne⟩ := ih
        set u : σ → k := fun j ↦ if j ∈ s then ((z j : k)) else w j with hu
        set g : MvPolynomial σ k := hasseDeriv i f with hg
        have hF0 : toPolynomial a u g ≠ 0 := by
          intro hc
          refine hne ?_
          have := eval_hasseDeriv_toPolynomial a u (u a) 0 g
          rw [hc] at this
          simp only [map_zero, Polynomial.eval_zero, Finsupp.single_zero,
            hasseDeriv_zero_apply] at this
          rw [Function.update_eq_self] at this
          exact this.symm
        have hdeg : (toPolynomial a u g).natDegree ≤ e a :=
          le_trans (natDegree_toPolynomial_le a u g)
            (le_trans (le_trans (degreeOf_hasseDeriv_le i f a) (Nat.sub_le _ _)) (he a))
        obtain ⟨za, hza, ia, hia, hval⟩ :=
          Polynomial.exists_eval_hasseDeriv_ne_zero hF0 hB hdeg
        rw [eval_hasseDeriv_toPolynomial] at hval
        refine ⟨Function.update z a za, ?_, Finsupp.single a ia + i, ?_, ?_, ?_⟩
        · intro j
          rcases eq_or_ne j a with rfl | hj
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hj]; exact hz j
        · intro j
          rcases eq_or_ne j a with rfl | hj
          · rw [Finsupp.add_apply, Finsupp.single_eq_same, hisupp j ha, Nat.add_zero]
            exact hia
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, Nat.zero_add]
            exact hi j
        · intro j hj
          rw [Finset.mem_insert] at hj
          push Not at hj
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj.1, Nat.zero_add]
          exact hisupp j hj.2
        · have hdisj : Disjoint (Finsupp.single a ia).support i.support := by
            refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
            have hja : j = a := by simpa using Finsupp.support_single_subset hj1
            subst hja
            exact Finsupp.mem_support_iff.mp hj2 (hisupp j ha)
          rw [← hasseDeriv_comp_of_disjoint hdisj]
          have hpt : (fun j ↦ if j ∈ insert a s then ((Function.update z a za j : k)) else w j)
              = Function.update u a ((za : k)) := by
            funext j
            rcases eq_or_ne j a with rfl | hj
            · rw [Function.update_self, Function.update_self,
                ite_eq_left (Finset.mem_insert_self _ _)]
            · rw [Function.update_of_ne hj, Function.update_of_ne hj, hu]
              simp only [Finset.mem_insert, hj, false_or]
          rw [hpt]
          exact hval
  obtain ⟨z, hz, i, hi, _, hne⟩ := key Finset.univ
  exact ⟨z, hz, i, hi, by simpa using hne⟩

end MvPolynomial

section Acceptance

open Polynomial in

example : (∀ z : ℤ, z.natAbs ≤ 1 → ((X : ℚ[X]) ^ 3 - X).eval ((z : ℚ)) = 0) ∧
    (hasseDeriv 1 ((X : ℚ[X]) ^ 3 - X)).eval 0 ≠ 0 := by
  constructor
  · intro z hz
    have h : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases h with rfl | rfl | rfl <;> norm_num
  · rw [hasseDeriv_one, derivative_sub, derivative_X_pow, derivative_X]
    norm_num

example {k : Type*} [Field k] [CharZero k] {σ : Type*} [Finite σ]
    {f : MvPolynomial σ k} (hf : f ≠ 0) {e : σ → ℕ} (he : ∀ j, f.degreeOf j ≤ e j)
    {B : ℕ} (hB : 0 < B) :
    ∃ z : σ → ℤ, (∀ j, (z j).natAbs ≤ B) ∧ ∃ i : σ →₀ ℕ, (∀ j, B * i j ≤ e j) ∧
      MvPolynomial.eval (fun j ↦ ((z j : k))) (MvPolynomial.hasseDeriv i f) ≠ 0 :=
  MvPolynomial.exists_eval_hasseDeriv_ne_zero hf he hB

end Acceptance
