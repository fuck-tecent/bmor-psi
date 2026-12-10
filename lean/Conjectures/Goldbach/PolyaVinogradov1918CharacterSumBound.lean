import Mathlib
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

/-
L-goldbach-polya-vinogradov-1918-character-sum-bound.

The Polya-Vinogradov inequality for nonprincipal Dirichlet characters is the first
conjunct of the verified theorem Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
(with log (2 q) in place of log q).  This file turns a completely multiplicative
q-periodic function supported on the residues coprime to q into a Dirichlet character,
checks that the vanishing complete sum makes it nonprincipal, and absorbs
log (2 q) <= 2 log q for q >= 2 into the constant.
-/

namespace Conjectures.Goldbach.PolyaVinogradov1918CharacterSumBoundAux

theorem periodic_mul (q : ℕ) (χ : ℕ → ℂ) (hper : ∀ n : ℕ, χ (n + q) = χ n) (r k : ℕ) :
    χ (r + q * k) = χ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : r + q * (k + 1) = (r + q * k) + q := by ring
    rw [h, hper, ih]

theorem periodic_mod (q : ℕ) (χ : ℕ → ℂ) (hper : ∀ n : ℕ, χ (n + q) = χ n) (n : ℕ) :
    χ (n % q) = χ n := by
  have h := periodic_mul q χ hper (n % q) (n / q)
  rw [Nat.mod_add_div] at h
  exact h.symm

noncomputable def toChar (q : ℕ) [NeZero q] (χ : ℕ → ℂ) (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n) (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) : DirichletCharacter ℂ q where
  toFun a := χ a.val
  map_one' := by
    show χ (ZMod.val (1 : ZMod q)) = 1
    have e : (1 : ZMod q) = ((1 : ℕ) : ZMod q) := by simp
    rw [e, ZMod.val_natCast, periodic_mod q χ hper 1, h1]
  map_mul' a b := by
    show χ (ZMod.val (a * b)) = χ (ZMod.val a) * χ (ZMod.val b)
    rw [ZMod.val_mul, periodic_mod q χ hper, hmul]
  map_nonunit' a ha := by
    show χ (ZMod.val a) = 0
    apply hzero
    intro hc
    apply ha
    have h := (ZMod.isUnit_iff_coprime a.val q).mpr hc
    rwa [ZMod.natCast_zmod_val] at h

theorem toChar_apply (q : ℕ) [NeZero q] (χ : ℕ → ℂ) (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n) (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) (n : ℕ) :
    toChar q χ h1 hmul hper hzero (n : ZMod q) = χ n := by
  show χ (ZMod.val (n : ZMod q)) = χ n
  rw [ZMod.val_natCast, periodic_mod q χ hper]

theorem main : ∃ C : ℝ, 0 < C ∧
    ∀ q : ℕ, 2 ≤ q →
      ∀ χ : ℕ → ℂ,
        χ 1 = 1 →
        (∀ m n : ℕ, χ (m * n) = χ m * χ n) →
        (∀ n : ℕ, χ (n + q) = χ n) →
        (∀ n : ℕ, Nat.Coprime n q → ‖χ n‖ = 1) →
        (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
        Finset.sum (Finset.Icc 1 q) χ = 0 →
        ∀ M N : ℕ,
          ‖Finset.sum (Finset.Icc (M + 1) (M + N)) χ‖ ≤
            C * Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
  obtain ⟨C, hC, hPV⟩ := (Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars).1
  refine ⟨2 * C, by linarith, ?_⟩
  intro q hq χ h1 hmul hper _ hzero hsum M N
  haveI : NeZero q := ⟨by omega⟩
  have happ : ∀ n : ℕ, toChar q χ h1 hmul hper hzero (n : ZMod q) = χ n :=
    fun n => toChar_apply q χ h1 hmul hper hzero n
  have hne : toChar q χ h1 hmul hper hzero ≠ 1 := by
    intro h
    have hre : ∀ n : ℕ, 0 ≤ (χ n).re := by
      intro n
      rw [← happ n, h]
      by_cases hu : IsUnit (n : ZMod q)
      · rw [MulChar.one_apply hu]
        simp
      · rw [MulChar.map_nonunit _ hu]
        simp
    have h1mem : 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle : (χ 1).re ≤ ∑ n ∈ Finset.Icc 1 q, (χ n).re :=
      Finset.single_le_sum (f := fun n => (χ n).re) (fun n _ => hre n) h1mem
    have hs : ∑ n ∈ Finset.Icc 1 q, (χ n).re = 0 := by
      rw [← Complex.re_sum, hsum, Complex.zero_re]
    rw [hs, h1, Complex.one_re] at hle
    linarith
  have hb := hPV q (toChar q χ h1 hmul hper hzero) hne M N
  have hcongr : Finset.sum (Finset.Icc (M + 1) (M + N)) χ =
      Finset.sum (Finset.Icc (M + 1) (M + N))
        (fun n => toChar q χ h1 hmul hper hzero (n : ZMod q)) :=
    Finset.sum_congr rfl (fun n _ => (happ n).symm)
  rw [hcongr]
  refine hb.trans ?_
  have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog : Real.log (2 * (q : ℝ)) ≤ 2 * Real.log (q : ℝ) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 := Real.log_le_log (by norm_num) hq'
    linarith
  have hsq := Real.sqrt_nonneg (q : ℝ)
  calc C * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ))
      ≤ C * Real.sqrt (q : ℝ) * (2 * Real.log (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hC.le hsq)
    _ = 2 * C * Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by ring

end Conjectures.Goldbach.PolyaVinogradov1918CharacterSumBoundAux

theorem Conjectures.Goldbach.PolyaVinogradov1918CharacterSumBound : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ q : ℕ, 2 ≤ q →
    ∀ χ : ℕ → ℂ,
      χ 1 = 1 →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) →
      (∀ n : ℕ, χ (n + q) = χ n) →
      (∀ n : ℕ, Nat.Coprime n q → ‖χ n‖ = 1) →
      (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
      Finset.sum (Finset.Icc 1 q) χ = 0 →
      ∀ M N : ℕ,
        ‖Finset.sum (Finset.Icc (M + 1) (M + N)) χ‖ ≤
          C * Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by
  exact Conjectures.Goldbach.PolyaVinogradov1918CharacterSumBoundAux.main
