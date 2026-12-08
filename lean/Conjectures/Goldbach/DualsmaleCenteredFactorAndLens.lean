import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.OrderClosed

namespace Conjectures.Goldbach.DualsmaleCenteredFactorAndLens_aux

open MeasureTheory

section Conjunct1

private noncomputable def elemSymmR (n : ℕ) (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S => Finset.prod S (fun j => x j))

private noncomputable def E_fn (n : ℕ) (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  elemSymmR n x k / (Nat.choose n k : ℝ)

private lemma elemSymmR_perm (n : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    elemSymmR n (x ∘ σ) k = elemSymmR n x k := by
  unfold elemSymmR
  refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
    · ext i
      simp
  · intro S _
    rw [Finset.prod_map]
    rfl

private lemma E_fn_perm (n : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    E_fn n (x ∘ σ) k = E_fn n x k := by
  simp [E_fn, elemSymmR_perm]

private def HasNegStrictRoots (m : ℕ) (P : Polynomial ℝ) : Prop :=
  ∃ u : Fin m → ℝ, StrictMono u ∧ (∀ i, u i < 0) ∧ ∀ i, P.eval (u i) = 0

private lemma rolle_step (m : ℕ) (hm : 2 ≤ m) (P : Polynomial ℝ)
    (hP : HasNegStrictRoots m P) :
    HasNegStrictRoots (m - 1) (Polynomial.derivative P) := by
  rcases hP with ⟨u, hu_mono, hu_neg, hu_root⟩
  have hrolle : ∀ i : Fin (m - 1),
      ∃ c ∈ Set.Ioo (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩),
        (Polynomial.derivative P).eval c = 0 := by
    intro i
    have hlt : (⟨i.1, by omega⟩ : Fin m) < ⟨i.1 + 1, by omega⟩ := by
      simp [Fin.lt_def]
    have hab : u ⟨i.1, by omega⟩ < u ⟨i.1 + 1, by omega⟩ := hu_mono hlt
    have hcont : ContinuousOn (fun t : ℝ => P.eval t)
        (Set.Icc (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) :=
      P.continuous.continuousOn
    have heq : P.eval (u ⟨i.1, by omega⟩) = P.eval (u ⟨i.1 + 1, by omega⟩) := by
      rw [hu_root, hu_root]
    exact exists_hasDerivAt_eq_zero hab hcont heq (fun t _ => P.hasDerivAt t)
  choose v hv_mem hv_root using hrolle
  refine ⟨v, ?_, ?_, hv_root⟩
  · intro i j hij
    have h1 : v i < u ⟨i.1 + 1, by omega⟩ := (hv_mem i).2
    have h2 : u ⟨i.1 + 1, by omega⟩ ≤ u ⟨j.1, by omega⟩ := by
      apply hu_mono.monotone
      change i.1 + 1 ≤ j.1
      exact Fin.lt_def.mp hij
    have h3 : u ⟨j.1, by omega⟩ < v j := (hv_mem j).1
    linarith
  · intro i
    have h1 : v i < u ⟨i.1 + 1, by omega⟩ := (hv_mem i).2
    have h2 : u ⟨i.1 + 1, by omega⟩ < 0 := hu_neg _
    linarith

private lemma rolle_iter (m r : ℕ) (hrm : r + 2 ≤ m) (P : Polynomial ℝ)
    (hP : HasNegStrictRoots m P) :
    HasNegStrictRoots (m - r) (Polynomial.derivative^[r] P) := by
  induction r generalizing m P with
  | zero => simpa using hP
  | succ r ih =>
    have h1 : HasNegStrictRoots (m - 1) (Polynomial.derivative P) :=
      rolle_step m (by omega) P hP
    have h2 := ih (m - 1) (by omega) (Polynomial.derivative P) h1
    rw [show m - 1 - r = m - (r + 1) by omega, ← Function.iterate_succ_apply] at h2
    exact h2

private noncomputable def polyRev (d : ℕ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  Finset.sum (Finset.range (d + 1)) (fun j => Polynomial.C (Q.coeff (d - j)) * Polynomial.X ^ j)

private lemma polyRev_natDegree_le (d : ℕ) (Q : Polynomial ℝ) :
    (polyRev d Q).natDegree ≤ d := by
  unfold polyRev
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le (fun j hj => ?_)
  have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hjle

private lemma polyRev_coeff (d : ℕ) (Q : Polynomial ℝ) (j : ℕ) (hj : j ≤ d) :
    (polyRev d Q).coeff j = Q.coeff (d - j) := by
  unfold polyRev
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro hjmem
    exfalso
    exact hjmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private lemma polyRev_eval (d : ℕ) (Q : Polynomial ℝ) (hdeg : Q.natDegree ≤ d)
    {t : ℝ} (ht : t ≠ 0) :
    (polyRev d Q).eval (t⁻¹) = (t⁻¹) ^ d * Q.eval t := by
  have hQsum : Q = Finset.sum (Finset.range (d + 1)) (fun i => Polynomial.C (Q.coeff i) * Polynomial.X ^ i) :=
    Polynomial.as_sum_range_C_mul_X_pow' Q (Nat.lt_succ_of_le hdeg)
  unfold polyRev
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  conv_rhs => rw [hQsum]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
  · intro j hj
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 : j₁ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have h2 : j₂ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    omega
  · intro i hi
    have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact ⟨d - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (t⁻¹) ^ j = (t⁻¹) ^ d * t ^ (d - j) := by
      have hsplit : (t⁻¹) ^ d = (t⁻¹) ^ j * (t⁻¹) ^ (d - j) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit, mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, mul_one]
    rw [hpow]
    ring

private lemma polyRev_roots (d : ℕ) (Q : Polynomial ℝ) (hdeg : Q.natDegree ≤ d)
    (hQ : HasNegStrictRoots d Q) :
    HasNegStrictRoots d (polyRev d Q) := by
  rcases hQ with ⟨u, hu_mono, hu_neg, hu_root⟩
  let w : Fin d → ℝ := fun i => (u ⟨d - 1 - i.1, by omega⟩)⁻¹
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i j hij
    have hi : d - 1 - j.1 < d - 1 - i.1 := by
      have h : i.1 < j.1 := Fin.lt_def.mp hij
      omega
    have hlt : u ⟨d - 1 - j.1, by omega⟩ < u ⟨d - 1 - i.1, by omega⟩ :=
      hu_mono (Fin.lt_def.mpr hi)
    have hneg1 : 0 < -u ⟨d - 1 - i.1, by omega⟩ := neg_pos.mpr (hu_neg _)
    have hneg2 : -u ⟨d - 1 - i.1, by omega⟩ < -u ⟨d - 1 - j.1, by omega⟩ := by linarith
    have hinv : (-u ⟨d - 1 - j.1, by omega⟩)⁻¹ < (-u ⟨d - 1 - i.1, by omega⟩)⁻¹ :=
      inv_lt_inv₀ (by linarith) hneg1 |>.mpr hneg2
    change (u ⟨d - 1 - i.1, by omega⟩)⁻¹ < (u ⟨d - 1 - j.1, by omega⟩)⁻¹
    rw [← neg_inv] at hinv
    rw [← neg_inv] at hinv
    linarith
  · intro i
    exact inv_lt_zero.mpr (hu_neg _)
  · intro i
    have hne : u ⟨d - 1 - i.1, by omega⟩ ≠ 0 := (hu_neg _).ne
    change (polyRev d Q).eval (u ⟨d - 1 - i.1, by omega⟩)⁻¹ = 0
    rw [polyRev_eval d Q hdeg hne, hu_root, mul_zero]

private noncomputable def rootPoly (n : ℕ) (y : Fin n → ℝ) : Polynomial ℝ :=
  Finset.prod Finset.univ (fun i : Fin n => Polynomial.C (y i) * Polynomial.X + 1)

private lemma rootPoly_natDegree_le (n : ℕ) (y : Fin n → ℝ) :
    (rootPoly n y).natDegree ≤ n := by
  unfold rootPoly
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc Finset.sum Finset.univ (fun i : Fin n =>
        (Polynomial.C (y i) * Polynomial.X + 1).natDegree)
      ≤ Finset.sum Finset.univ (fun _ : Fin n => 1) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        have h1 : (Polynomial.C (y i) * Polynomial.X).natDegree ≤ 1 := by
          simpa using Polynomial.natDegree_C_mul_X_pow_le (y i) 1
        simp only [Polynomial.natDegree_one]
        exact max_le h1 (Nat.zero_le 1)
    _ = n := by simp

private lemma rootPoly_roots (n : ℕ) (y : Fin n → ℝ)
    (hy_pos : ∀ i, 0 < y i) (hy_mono : StrictMono y) :
    HasNegStrictRoots n (rootPoly n y) := by
  let u : Fin n → ℝ := fun i => -(y i)⁻¹
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i j hij
    have hlt : y i < y j := hy_mono hij
    have hinv : (y j)⁻¹ < (y i)⁻¹ := inv_lt_inv₀ (hy_pos j) (hy_pos i) |>.mpr hlt
    change -(y i)⁻¹ < -(y j)⁻¹
    linarith
  · intro i
    exact neg_lt_zero.mpr (inv_pos.mpr (hy_pos i))
  · intro i
    unfold rootPoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, u]
    rw [mul_neg, mul_inv_cancel₀ (hy_pos i).ne']
    ring

private lemma rootPoly_coeff (n : ℕ) (y : Fin n → ℝ) (j : ℕ) :
    (rootPoly n y).coeff j = elemSymmR n y j := by
  unfold rootPoly elemSymmR
  have h1 : Finset.prod Finset.univ (fun i : Fin n => Polynomial.C (y i) * Polynomial.X + 1) =
      Finset.prod Finset.univ (fun i : Fin n => 1 + Polynomial.C (y i) * Polynomial.X) := by
    refine Finset.prod_congr rfl (fun i _ => add_comm _ _)
  rw [h1, Finset.prod_one_add, Polynomial.finsetSum_coeff]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      (Finset.prod S (fun i => Polynomial.C (y i) * Polynomial.X)).coeff j =
        if S.card = j then Finset.prod S (fun i => y i) else 0 := by
    intro S _
    have hp : Finset.prod S (fun i => Polynomial.C (y i) * Polynomial.X) =
        Polynomial.C (Finset.prod S (fun i => y i)) * Polynomial.X ^ S.card := by
      rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_const]
    rw [hp, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.powersetCard_eq_filter]

private lemma quadratic_roots_discriminant (Q : Polynomial ℝ) (hdeg : Q.natDegree ≤ 2)
    (hQ : HasNegStrictRoots 2 Q) :
    4 * Q.coeff 2 * Q.coeff 0 ≤ Q.coeff 1 ^ 2 := by
  rcases hQ with ⟨w, hw_mono, _, hw_root⟩
  have hQsum : Q = Finset.sum (Finset.range 3) (fun j => Polynomial.C (Q.coeff j) * Polynomial.X ^ j) :=
    Polynomial.as_sum_range_C_mul_X_pow' Q (Nat.lt_succ_of_le hdeg)
  have heval : ∀ t : ℝ, Q.eval t = Q.coeff 0 + Q.coeff 1 * t + Q.coeff 2 * t ^ 2 := by
    intro t
    conv_lhs => rw [hQsum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, pow_zero, pow_one, mul_one, add_assoc]
  set A := Q.coeff 2
  set B := Q.coeff 1
  set C := Q.coeff 0
  have hw0 : C + B * w 0 + A * w 0 ^ 2 = 0 := by
    simpa [heval, A, B, C] using hw_root 0
  have hw1 : C + B * w 1 + A * w 1 ^ 2 = 0 := by
    simpa [heval, A, B, C] using hw_root 1
  have hne : w 1 - w 0 ≠ 0 := sub_ne_zero.mpr (hw_mono (by simp : (0 : Fin 2) < 1)).ne'
  have hdiff : (B + A * (w 0 + w 1)) * (w 1 - w 0) = 0 := by
    linear_combination hw1 - hw0
  have hB : B = -A * (w 0 + w 1) := by
    have h0 : B + A * (w 0 + w 1) = 0 := (mul_eq_zero.mp hdiff).resolve_right hne
    linarith
  have hC : C = A * w 0 * w 1 := by
    linear_combination hw0 - w 0 * hB
  have hdisc : B ^ 2 - 4 * A * C = (A * (w 1 - w 0)) ^ 2 := by
    rw [hB, hC]
    ring
  have hsq : 0 ≤ (A * (w 1 - w 0)) ^ 2 := sq_nonneg _
  linarith

private lemma newton_pos (n k : ℕ) (_hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n)
    (y : Fin n → ℝ) (hy_pos : ∀ i, 0 < y i) (hy_mono : StrictMono y) :
    E_fn n y (k - 1) * E_fn n y (k + 1) ≤ (E_fn n y k) ^ 2 := by
  let Q₀ := rootPoly n y
  let r := k - 1
  let d := n - k + 1
  let s := n - k - 1
  let Q₁ := Polynomial.derivative^[r] Q₀
  let Q₂ := polyRev d Q₁
  let Q₃ := Polynomial.derivative^[s] Q₂
  have hR₀ : HasNegStrictRoots n Q₀ := rootPoly_roots n y hy_pos hy_mono
  have hR₁ : HasNegStrictRoots d Q₁ := by
    have h := rolle_iter n r (by omega) Q₀ hR₀
    rwa [show n - r = d by omega] at h
  have hdeg₁ : Q₁.natDegree ≤ d := by
    dsimp only [Q₁, Q₀]
    refine (Polynomial.natDegree_iterate_derivative (rootPoly n y) r).trans ?_
    have h0 := rootPoly_natDegree_le n y
    omega
  have hR₂ : HasNegStrictRoots d Q₂ := polyRev_roots d Q₁ hdeg₁ hR₁
  have hR₃ : HasNegStrictRoots 2 Q₃ := by
    have h := rolle_iter d s (by omega) Q₂ hR₂
    rwa [show d - s = 2 by omega] at h
  have hdeg₃ : Q₃.natDegree ≤ 2 := by
    dsimp only [Q₃, Q₂]
    refine (Polynomial.natDegree_iterate_derivative (polyRev d Q₁) s).trans ?_
    have h2 := polyRev_natDegree_le d Q₁
    omega
  have hdisc := quadratic_roots_discriminant Q₃ hdeg₃ hR₃
  have hcoeff_formula : ∀ j : ℕ, j ≤ 2 →
      Q₃.coeff j = ((j + s).descFactorial s : ℝ) *
        ((d - (j + s) + r).descFactorial r : ℝ) * elemSymmR n y (d - (j + s) + r) := by
    intro j hj
    dsimp only [Q₃, Q₂, Q₁, Q₀]
    rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
    rw [polyRev_coeff d _ (j + s) (by omega)]
    rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, rootPoly_coeff]
    ring
  have hc0 : 2 * Q₃.coeff 0 = (Nat.factorial n : ℝ) * E_fn n y (k + 1) := by
    have h := hcoeff_formula 0 (by omega)
    rw [zero_add, show d - s + r = k + 1 by omega] at h
    have hE : elemSymmR n y (k + 1) = (Nat.choose n (k + 1) : ℝ) * E_fn n y (k + 1) := by
      have hpos : (Nat.choose n (k + 1) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : k + 1 ≤ n)).ne'
      simp only [E_fn]; rw [mul_div_cancel₀ _ hpos]
    rw [h, hE]
    have hnat : 2 * (s.descFactorial s * (k + 1).descFactorial r * Nat.choose n (k + 1)) = Nat.factorial n := by
      have hs : s.descFactorial s = Nat.factorial s := Nat.descFactorial_self s
      have hr : 2 * (k + 1).descFactorial r = Nat.factorial (k + 1) := by
        have h1 := Nat.factorial_mul_descFactorial (show r ≤ k + 1 by omega)
        rw [show k + 1 - r = 2 by omega, Nat.factorial_two] at h1
        exact h1
      have hch : Nat.choose n (k + 1) * Nat.factorial (k + 1) * Nat.factorial s = Nat.factorial n := by
        simpa [show n - (k + 1) = s by omega] using
          Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n by omega)
      calc 2 * (s.descFactorial s * (k + 1).descFactorial r * Nat.choose n (k + 1))
          = Nat.choose n (k + 1) * (2 * (k + 1).descFactorial r) * s.descFactorial s := by ring
        _ = Nat.choose n (k + 1) * Nat.factorial (k + 1) * Nat.factorial s := by rw [hr, hs]
        _ = Nat.factorial n := hch
    have hreal : (2 : ℝ) * ((s.descFactorial s : ℝ) * ((k + 1).descFactorial r : ℝ) *
        (Nat.choose n (k + 1) : ℝ)) = (Nat.factorial n : ℝ) := by
      exact_mod_cast hnat
    linear_combination E_fn n y (k + 1) * hreal
  have hc1 : Q₃.coeff 1 = (Nat.factorial n : ℝ) * E_fn n y k := by
    have h := hcoeff_formula 1 (by omega)
    rw [show d - (1 + s) + r = k by omega] at h
    have hE : elemSymmR n y k = (Nat.choose n k : ℝ) * E_fn n y k := by
      have hpos : (Nat.choose n k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : k ≤ n)).ne'
      simp only [E_fn]; rw [mul_div_cancel₀ _ hpos]
    rw [h, hE]
    have hnat : (1 + s).descFactorial s * k.descFactorial r * Nat.choose n k = Nat.factorial n := by
      have hs : (1 + s).descFactorial s = Nat.factorial (s + 1) := by
        have h1 := Nat.factorial_mul_descFactorial (show s ≤ 1 + s by omega)
        rw [show 1 + s - s = 1 by omega, Nat.factorial_one, one_mul] at h1
        rw [h1, add_comm]
      have hr : k.descFactorial r = Nat.factorial k := by
        have h1 := Nat.factorial_mul_descFactorial (show r ≤ k by omega)
        rw [show k - r = 1 by omega, Nat.factorial_one, one_mul] at h1
        exact h1
      have hch : Nat.choose n k * Nat.factorial k * Nat.factorial (s + 1) = Nat.factorial n := by
        simpa [show n - k = s + 1 by omega] using
          Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
      calc (1 + s).descFactorial s * k.descFactorial r * Nat.choose n k
          = Nat.choose n k * k.descFactorial r * (1 + s).descFactorial s := by ring
        _ = Nat.choose n k * Nat.factorial k * Nat.factorial (s + 1) := by rw [hr, hs]
        _ = Nat.factorial n := hch
    have hreal : ((1 + s).descFactorial s : ℝ) * (k.descFactorial r : ℝ) *
        (Nat.choose n k : ℝ) = (Nat.factorial n : ℝ) := by
      exact_mod_cast hnat
    linear_combination E_fn n y k * hreal
  have hc2 : 2 * Q₃.coeff 2 = (Nat.factorial n : ℝ) * E_fn n y (k - 1) := by
    have h := hcoeff_formula 2 (by omega)
    rw [show d - (2 + s) + r = k - 1 by omega] at h
    have hE : elemSymmR n y (k - 1) = (Nat.choose n (k - 1) : ℝ) * E_fn n y (k - 1) := by
      have hpos : (Nat.choose n (k - 1) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : k - 1 ≤ n)).ne'
      simp only [E_fn]; rw [mul_div_cancel₀ _ hpos]
    rw [h, hE]
    have hnat : 2 * ((2 + s).descFactorial s * (k - 1).descFactorial r * Nat.choose n (k - 1)) = Nat.factorial n := by
      have hs : 2 * (2 + s).descFactorial s = Nat.factorial (s + 2) := by
        have h1 := Nat.factorial_mul_descFactorial (show s ≤ 2 + s by omega)
        rw [show 2 + s - s = 2 by omega, Nat.factorial_two] at h1
        rw [h1, add_comm]
      have hr : (k - 1).descFactorial r = Nat.factorial (k - 1) := Nat.descFactorial_self r
      have hch : Nat.choose n (k - 1) * Nat.factorial (k - 1) * Nat.factorial (s + 2) = Nat.factorial n := by
        simpa [show n - (k - 1) = s + 2 by omega] using
          Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n by omega)
      calc 2 * ((2 + s).descFactorial s * (k - 1).descFactorial r * Nat.choose n (k - 1))
          = Nat.choose n (k - 1) * (k - 1).descFactorial r * (2 * (2 + s).descFactorial s) := by ring
        _ = Nat.choose n (k - 1) * Nat.factorial (k - 1) * Nat.factorial (s + 2) := by rw [hr, hs]
        _ = Nat.factorial n := hch
    have hreal : (2 : ℝ) * (((2 + s).descFactorial s : ℝ) * ((k - 1).descFactorial r : ℝ) *
        (Nat.choose n (k - 1) : ℝ)) = (Nat.factorial n : ℝ) := by
      exact_mod_cast hnat
    linear_combination E_fn n y (k - 1) * hreal
  have hmul : (Nat.factorial n : ℝ) ^ 2 * (E_fn n y (k - 1) * E_fn n y (k + 1)) ≤
      (Nat.factorial n : ℝ) ^ 2 * (E_fn n y k) ^ 2 := by
    have h1 : (Nat.factorial n : ℝ) ^ 2 * (E_fn n y (k - 1) * E_fn n y (k + 1)) =
        (2 * Q₃.coeff 2) * (2 * Q₃.coeff 0) := by
      rw [hc2, hc0]; ring
    have h2 : (Nat.factorial n : ℝ) ^ 2 * (E_fn n y k) ^ 2 = Q₃.coeff 1 ^ 2 := by
      rw [hc1]; ring
    linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) ^ 2 := by
    have : 0 < Nat.factorial n := Nat.factorial_pos n
    positivity
  exact le_of_mul_le_mul_left hmul hfac_pos

private lemma E_fn_zero (n : ℕ) (y : Fin n → ℝ) : E_fn n y 0 = 1 := by
  simp [E_fn, elemSymmR, Finset.powersetCard_zero]

private lemma E_fn_pos (n m : ℕ) (hm : m ≤ n) (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) :
    0 < E_fn n y m := by
  unfold E_fn elemSymmR
  have hch : (0 : ℝ) < (Nat.choose n m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  refine div_pos ?_ hch
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard m).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hm
  exact Finset.sum_pos (fun S _ => Finset.prod_pos (fun j _ => hy j)) hne

private lemma maclaurin_step (n m : ℕ) (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (y : Fin n → ℝ) (hy_pos : ∀ i, 0 < y i) (hy_mono : StrictMono y) :
    E_fn n y m ≤ E_fn n y (m - 1) * E_fn n y 1 := by
  induction m, hm1 using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, E_fn_zero, one_mul]
  | succ m hm ih =>
    have hmn' : m < n := by omega
    have hih := ih (by omega)
    have hnew := newton_pos n m hn hm hmn' y hy_pos hy_mono
    have hEm_pos : 0 < E_fn n y m := E_fn_pos n m (by omega) y hy_pos
    have hEm1_pos : 0 < E_fn n y (m - 1) := E_fn_pos n (m - 1) (by omega) y hy_pos
    have h1 : (E_fn n y m) ^ 2 ≤ E_fn n y (m - 1) * (E_fn n y m * E_fn n y 1) := by
      calc (E_fn n y m) ^ 2 = E_fn n y m * E_fn n y m := by ring
        _ ≤ E_fn n y m * (E_fn n y (m - 1) * E_fn n y 1) :=
          mul_le_mul_of_nonneg_left hih hEm_pos.le
        _ = E_fn n y (m - 1) * (E_fn n y m * E_fn n y 1) := by ring
    have h2 : E_fn n y (m - 1) * E_fn n y (m + 1) ≤ E_fn n y (m - 1) * (E_fn n y m * E_fn n y 1) :=
      hnew.trans h1
    rw [Nat.add_sub_cancel]
    exact le_of_mul_le_mul_left h2 hEm1_pos

private lemma maclaurin_pos (n k : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (y : Fin n → ℝ) (hy_pos : ∀ i, 0 < y i) (hy_mono : StrictMono y) :
    E_fn n y k ≤ (E_fn n y 1) ^ k := by
  induction k, hk1 using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep := maclaurin_step n (k + 1) hn (by omega) hkn y hy_pos hy_mono
    rw [Nat.add_sub_cancel] at hstep
    have hE1_nonneg : 0 ≤ E_fn n y 1 := (E_fn_pos n 1 (by omega) y hy_pos).le
    calc E_fn n y (k + 1) ≤ E_fn n y k * E_fn n y 1 := hstep
      _ ≤ (E_fn n y 1) ^ k * E_fn n y 1 := mul_le_mul_of_nonneg_right (ih (by omega)) hE1_nonneg
      _ = (E_fn n y 1) ^ (k + 1) := by ring

private lemma conjunct1 :
    ∀ (n : ℕ) (x : Fin n → ℝ), 2 ≤ n → (∀ j : Fin n, 0 ≤ x j) →
      let E : ℕ → ℝ := fun k => (Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k) (fun S => Finset.prod S (fun j => x j))) / (Nat.choose n k : ℝ);
      (∀ k : ℕ, 1 ≤ k → k < n → E (k - 1) * E (k + 1) ≤ E k ^ 2) ∧ (∀ k : ℕ, 1 ≤ k → k ≤ n → E k ≤ E 1 ^ k) := by
  intro n x hn hx
  dsimp only
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  let y : ℕ → Fin n → ℝ := fun m i => x (σ i) + ((1 : ℝ) / ((m : ℝ) + 1)) * ((i.1 : ℝ) + 1)
  have hy_pos : ∀ m i, 0 < y m i := by
    intro m i
    have h1 : 0 ≤ x (σ i) := hx (σ i)
    have h2 : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    have h3 : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
    dsimp only [y]
    positivity
  have hy_mono : ∀ m, StrictMono (y m) := by
    intro m i j hij
    have hm_le : x (σ i) ≤ x (σ j) := Tuple.monotone_sort x hij.le
    have hij_r : (i.1 : ℝ) < (j.1 : ℝ) := by
      exact_mod_cast (Fin.lt_def.mp hij)
    have heps : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    dsimp only [y]
    nlinarith
  have hy_lim : ∀ i : Fin n, Filter.Tendsto (fun m : ℕ => y m i) Filter.atTop (nhds (x (σ i))) := by
    intro i
    have h1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop h1
    have h3 : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) / ((m : ℝ) + 1)) * ((i.1 : ℝ) + 1))
        Filter.atTop (nhds (0 * ((i.1 : ℝ) + 1))) :=
      h2.mul_const _
    simpa [y] using tendsto_const_nhds.add h3
  have hE_lim : ∀ k : ℕ, Filter.Tendsto (fun m : ℕ => E_fn n (y m) k) Filter.atTop (nhds (E_fn n x k)) := by
    intro k
    rw [← E_fn_perm n x σ k]
    unfold E_fn elemSymmR
    refine Filter.Tendsto.div_const ?_ _
    refine tendsto_finsetSum _ (fun S _ => ?_)
    exact tendsto_finsetProd _ (fun j _ => hy_lim j)
  refine ⟨?_, ?_⟩
  · intro k hk1 hkn
    have hlimL := (hE_lim (k - 1)).mul (hE_lim (k + 1))
    have hlimR := (hE_lim k).pow 2
    exact le_of_tendsto_of_tendsto' hlimL hlimR (fun m =>
      newton_pos n k hn hk1 hkn (y m) (hy_pos m) (hy_mono m))
  · intro k hk1 hkn
    have hlimL := hE_lim k
    have hlimR := (hE_lim 1).pow k
    exact le_of_tendsto_of_tendsto' hlimL hlimR (fun m =>
      maclaurin_pos n k hn hk1 hkn (y m) (hy_pos m) (hy_mono m))

end Conjunct1

section Conjunct2

private noncomputable def elemSymmC (n : ℕ) (δ : Fin n → ℂ) (k : ℕ) : ℂ :=
  Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S => Finset.prod S (fun j => δ j))

private lemma prod_one_add_mul_C (n : ℕ) (δ : Fin n → ℂ) (w : ℂ) :
    Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) + δ j * w) =
      Finset.sum (Finset.range (n + 1)) (fun m => elemSymmC n δ m * w ^ m) := by
  rw [Finset.prod_one_add, Finset.powerset_card_disjiUnion]
  erw [Finset.sum_disjiUnion]
  rw [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  unfold elemSymmC
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hcard : S.card = m := (Finset.mem_powersetCard.mp hS).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]

private lemma orth_two_pi (d : ℤ) :
    intervalIntegral (fun θ : ℝ => Complex.exp (((d : ℂ) * Complex.I) * (θ : ℂ)))
      0 (2 * Real.pi) volume =
      if d = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp
  · have hdc : (d : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hd) Complex.I_ne_zero
    rw [integral_exp_mul_complex hdc]
    have h2pi : Complex.exp (((d : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : ((d : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
          (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    push_cast at h2pi
    simp [hd, h2pi]

private lemma norm_one_add_le_exp (z : ℂ) :
    ‖(1 : ℂ) + z‖ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := by
  have hsq : ‖(1 : ℂ) + z‖ ^ 2 = 1 + (2 * z.re + ‖z‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      zero_add]
    ring
  have hexp : 1 + (2 * z.re + ‖z‖ ^ 2) ≤ Real.exp (2 * z.re + ‖z‖ ^ 2) := by
    linarith [Real.add_one_le_exp (2 * z.re + ‖z‖ ^ 2)]
  have hsq_exp : Real.exp (2 * z.re + ‖z‖ ^ 2) = (Real.exp (z.re + ‖z‖ ^ 2 / 2)) ^ 2 := by
    rw [pow_two (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le, hsq, ← hsq_exp]
  exact hexp

private lemma conjunct2 :
    ∀ (n k : ℕ) (δ : Fin n → ℂ), 2 ≤ k → k ≤ n → Finset.sum Finset.univ (fun j : Fin n => δ j) = 0 →
      let σ2 : ℝ := Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2);
      ‖Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k) (fun S => Finset.prod S (fun j => δ j))‖ ≤
        (Real.exp 1 * σ2 / (k : ℝ)) ^ ((k : ℝ) / 2) := by
  intro n k δ hk2 hkn hsum
  dsimp only
  set σ2 : ℝ := Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2)
  have hσ2_nonneg : 0 ≤ σ2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  by_cases hσ2_zero : σ2 = 0
  · have hδ_zero : ∀ j : Fin n, δ j = 0 := by
      have hsq : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖δ j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hσ2_zero
      intro j
      have h1 : ‖δ j‖ ^ 2 = 0 := hsq j (Finset.mem_univ j)
      have h2 : ‖δ j‖ = 0 := sq_eq_zero_iff.mp h1
      exact norm_eq_zero.mp h2
    have hprod_zero : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        Finset.prod S (fun j => δ j) = 0 := by
      intro S hS
      have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨j, hj⟩
      exact Finset.prod_eq_zero hj (hδ_zero j)
    rw [Finset.sum_eq_zero hprod_zero, norm_zero]
    rw [hσ2_zero, mul_zero, zero_div, Real.zero_rpow (by positivity)]
  · have hσ2_pos : 0 < σ2 := lt_of_le_of_ne hσ2_nonneg (Ne.symm hσ2_zero)
    set r : ℝ := Real.sqrt ((k : ℝ) / σ2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = (k : ℝ) / σ2 := Real.sq_sqrt (by positivity)
    let F : ℝ → ℂ := fun θ =>
      Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) + δ j * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    let G : ℝ → ℂ := fun θ => F θ * Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)
    have hG_eq : ∀ θ : ℝ, G θ = Finset.sum (Finset.range (n + 1)) (fun m =>
        (elemSymmC n δ m * (r : ℂ) ^ m) *
          Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ))) := by
      intro θ
      dsimp only [G, F]
      rw [prod_one_add_mul_C n δ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have hpow : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m =
          (r : ℂ) ^ m * Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [mul_pow, ← Complex.exp_nat_mul]
        congr 2
        ring
      rw [hpow]
      have hexp : Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) =
          Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc elemSymmC n δ m * ((r : ℂ) ^ m * Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) *
            Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)
          = (elemSymmC n δ m * (r : ℂ) ^ m) *
              (Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)) := by ring
        _ = _ := by rw [hexp]
    have hG_int : intervalIntegral G 0 (2 * Real.pi) volume =
        (2 * Real.pi : ℂ) * (r : ℂ) ^ k * elemSymmC n δ k := by
      have hfun : G = fun θ : ℝ => Finset.sum (Finset.range (n + 1)) (fun m =>
          (elemSymmC n δ m * (r : ℂ) ^ m) *
            Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ))) :=
        funext hG_eq
      rw [hfun, intervalIntegral.integral_finsetSum]
      · have hterm : ∀ m ∈ Finset.range (n + 1),
            intervalIntegral (fun θ : ℝ => (elemSymmC n δ m * (r : ℂ) ^ m) *
              Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)))
              0 (2 * Real.pi) volume =
            if m = k then (2 * Real.pi : ℂ) * (r : ℂ) ^ k * elemSymmC n δ k else 0 := by
          intro m _
          rw [intervalIntegral.integral_const_mul, orth_two_pi ((m : ℤ) - (k : ℤ))]
          by_cases hmk : m = k
          · subst hmk
            simp [sub_self]
            ring
          · have hne : (m : ℤ) - (k : ℤ) ≠ 0 := by omega
            simp [hmk, hne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)]
      · intro m _
        have hc : Continuous (fun θ : ℝ => (elemSymmC n δ m * (r : ℂ) ^ m) *
            Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ))) := by
          fun_prop
        exact hc.intervalIntegrable 0 (2 * Real.pi)
    have hG_pt : ∀ θ : ℝ, ‖G θ‖ ≤ Real.exp ((k : ℝ) / 2) := by
      intro θ
      let z : Fin n → ℂ := fun j => δ j * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hnorm_exp : ‖Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)‖ = 1 := by
        have harg : -(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I =
            (((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [harg]
        exact Complex.norm_exp_ofReal_mul_I _
      have hGnorm : ‖G θ‖ = Finset.prod Finset.univ (fun j : Fin n => ‖(1 : ℂ) + z j‖) := by
        dsimp only [G, F]
        rw [norm_mul, hnorm_exp, mul_one, norm_prod]
      rw [hGnorm]
      have hle : Finset.prod Finset.univ (fun j : Fin n => ‖(1 : ℂ) + z j‖) ≤
          Finset.prod Finset.univ (fun j : Fin n => Real.exp ((z j).re + ‖z j‖ ^ 2 / 2)) := by
        gcongr with j
        exact norm_one_add_le_exp (z j)
      refine hle.trans_eq ?_
      rw [← Real.exp_sum]
      congr 1
      have hre_sum : Finset.sum Finset.univ (fun j : Fin n => (z j).re) = 0 := by
        have h1 : Finset.sum Finset.univ (fun j : Fin n => (z j).re) =
            (Finset.sum Finset.univ z).re := (Complex.re_sum _ _).symm
        have h2 : Finset.sum Finset.univ z =
            (Finset.sum Finset.univ δ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          dsimp only [z]
          rw [← Finset.sum_mul]
        rw [h1, h2, hsum, zero_mul, Complex.zero_re]
      have hsq_sum : Finset.sum Finset.univ (fun j : Fin n => ‖z j‖ ^ 2) = (k : ℝ) := by
        have h1 : ∀ j : Fin n, ‖z j‖ ^ 2 = ‖δ j‖ ^ 2 * r ^ 2 := by
          intro j
          dsimp only [z]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow]
        simp_rw [h1, ← Finset.sum_mul]
        change σ2 * r ^ 2 = (k : ℝ)
        rw [hr_sq]
        field_simp [hσ2_pos.ne']
      rw [Finset.sum_add_distrib, hre_sum, zero_add, ← Finset.sum_div, hsq_sum]
    have h2pi_nonneg : 0 ≤ 2 * Real.pi := by positivity
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hint_bound : ‖intervalIntegral G 0 (2 * Real.pi) volume‖ ≤
        (2 * Real.pi) * Real.exp ((k : ℝ) / 2) := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (f := G) (μ := volume) h2pi_nonneg
      have hG_int_norm : IntervalIntegrable (fun θ => ‖G θ‖) volume 0 (2 * Real.pi) := by
        have hc : Continuous G := by
          dsimp only [G, F]
          fun_prop
        exact hc.norm.intervalIntegrable 0 (2 * Real.pi)
      have hconst_int : IntervalIntegrable (fun _ : ℝ => Real.exp ((k : ℝ) / 2)) volume 0 (2 * Real.pi) :=
        continuous_const.intervalIntegrable 0 (2 * Real.pi)
      have h2 := intervalIntegral.integral_mono_on h2pi_nonneg hG_int_norm hconst_int
        (fun θ _ => hG_pt θ)
      simpa using h1.trans h2
    have hnorm_lhs : ‖intervalIntegral G 0 (2 * Real.pi) volume‖ =
        (2 * Real.pi) * r ^ k * ‖elemSymmC n δ k‖ := by
      rw [hG_int, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg,
        Real.norm_of_nonneg hr_pos.le]
    rw [hnorm_lhs] at hint_bound
    have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
    have hdiv : ‖elemSymmC n δ k‖ ≤ Real.exp ((k : ℝ) / 2) / r ^ k := by
      have h1 : (2 * Real.pi * r ^ k) * ‖elemSymmC n δ k‖ ≤
          (2 * Real.pi * r ^ k) * (Real.exp ((k : ℝ) / 2) / r ^ k) := by
        have hcancel : (2 * Real.pi * r ^ k) * (Real.exp ((k : ℝ) / 2) / r ^ k) =
            2 * Real.pi * Real.exp ((k : ℝ) / 2) := by
          field_simp [hrk_pos.ne']
        linarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    refine hdiv.trans_eq ?_
    have hexp_eq : Real.exp ((k : ℝ) / 2) = (Real.exp 1) ^ ((k : ℝ) / 2) := by
      rw [← Real.exp_one_rpow]
    have hrk_eq : r ^ k = ((k : ℝ) / σ2) ^ ((k : ℝ) / 2) := by
      calc r ^ k = r ^ (k : ℝ) := (Real.rpow_natCast r k).symm
        _ = r ^ ((2 : ℝ) * ((k : ℝ) / 2)) := by congr 1; ring
        _ = (r ^ (2 : ℝ)) ^ ((k : ℝ) / 2) := Real.rpow_mul hr_pos.le 2 ((k : ℝ) / 2)
        _ = (r ^ 2) ^ ((k : ℝ) / 2) := by rw [Real.rpow_two]
        _ = ((k : ℝ) / σ2) ^ ((k : ℝ) / 2) := by rw [hr_sq]
    rw [hexp_eq, hrk_eq, ← Real.div_rpow (Real.exp_pos 1).le (by positivity)]
    congr 1
    field_simp [hσ2_pos.ne']

end Conjunct2

section Conjunct3

private lemma integral_one_sub_pow_real (n : ℕ) :
    intervalIntegral (fun t : ℝ => (1 - t) ^ n) 0 1 volume =
      1 / ((n + 1 : ℕ) : ℝ) := by
  let F : ℝ → ℝ := fun t => -(1 - t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) ^ n) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => -(1 - s) ^ (n + 1))
        (-(((n + 1 : ℕ) : ℝ) * (1 - t) ^ n * (-1))) t :=
      (h1.pow (n + 1)).neg
    have h3 := h2.div_const ((n + 1 : ℕ) : ℝ)
    convert h3 using 1
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hcont : Continuous (fun t : ℝ => (1 - t) ^ n) :=
    (continuous_const.sub continuous_id).pow n
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [hint]
  simp [F]
  ring

private lemma conjunct3 :
    ∀ (n k : ℕ), k ≤ n →
      ((n + 1 : ℕ) : ℝ) * intervalIntegral (fun t : ℝ => t ^ k * (1 - t) ^ (n - k)) 0 1 volume =
        1 / (Nat.choose n k : ℝ) := by
  intro n k hkn
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, div_one]
    rw [integral_one_sub_pow_real]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hkn)
    let G : ℝ → ℝ := fun t => t ^ (k + 1) * (1 - t) ^ (n - k)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G (((k + 1 : ℕ) : ℝ) * (t ^ k * (1 - t) ^ (n - k)) -
          ((n - k : ℕ) : ℝ) * (t ^ (k + 1) * (1 - t) ^ (n - (k + 1)))) t := by
      intro t _
      have ht : HasDerivAt (fun s : ℝ => s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) t
      have h1sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hnkm : n - k = (n - (k + 1)) + 1 := by omega
      have hpow : HasDerivAt (fun s : ℝ => (1 - s) ^ (n - k))
          (((n - k : ℕ) : ℝ) * (1 - t) ^ (n - (k + 1)) * (-1)) t := by
        have h := (h1sub.pow (n - k))
        rwa [show n - k - 1 = n - (k + 1) by omega] at h
      have hprod := ht.mul hpow
      convert hprod using 1
      ring
    have hcont1 : Continuous (fun t : ℝ => t ^ k * (1 - t) ^ (n - k)) :=
      (continuous_id.pow k).mul ((continuous_const.sub continuous_id).pow (n - k))
    have hcont2 : Continuous (fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (n - (k + 1))) :=
      (continuous_id.pow (k + 1)).mul ((continuous_const.sub continuous_id).pow (n - (k + 1)))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((hcont1.const_mul _).sub (hcont2.const_mul _)).intervalIntegrable 0 1)
    have hG1 : G 1 = 0 := by
      dsimp only [G]
      rw [sub_self, zero_pow (by omega)]
      ring
    have hG0 : G 0 = 0 := by
      dsimp only [G]
      rw [zero_pow (Nat.succ_ne_zero k)]
      ring
    rw [hG1, hG0, sub_zero] at hint
    rw [intervalIntegral.integral_sub ((hcont1.const_mul _).intervalIntegrable 0 1)
        ((hcont2.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    have hstep : ((n - k : ℕ) : ℝ) *
        (((n + 1 : ℕ) : ℝ) * intervalIntegral (fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (n - (k + 1))) 0 1 volume) =
        ((k + 1 : ℕ) : ℝ) * (1 / (Nat.choose n k : ℝ)) := by
      have hsub : ((n - k : ℕ) : ℝ) *
          intervalIntegral (fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (n - (k + 1))) 0 1 volume =
          ((k + 1 : ℕ) : ℝ) * intervalIntegral (fun t : ℝ => t ^ k * (1 - t) ^ (n - k)) 0 1 volume := by
        linarith
      calc ((n - k : ℕ) : ℝ) *
            (((n + 1 : ℕ) : ℝ) * intervalIntegral (fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (n - (k + 1))) 0 1 volume)
          = ((n + 1 : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) *
              intervalIntegral (fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (n - (k + 1))) 0 1 volume) := by ring
        _ = ((n + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) *
              intervalIntegral (fun t : ℝ => t ^ k * (1 - t) ^ (n - k)) 0 1 volume) := by rw [hsub]
        _ = ((k + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) *
              intervalIntegral (fun t : ℝ => t ^ k * (1 - t) ^ (n - k)) 0 1 volume) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * (1 / (Nat.choose n k : ℝ)) := by rw [ih']
    have hch_nat : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) :=
      Nat.choose_succ_right_eq n k
    have hch_real : (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) := by
      exact_mod_cast hch_nat
    have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show n - k ≠ 0 by omega)
    have hck_ne : (Nat.choose n k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_of_succ_le hkn)).ne'
    have hck1_ne : (Nat.choose n (k + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hkn).ne'
    apply mul_left_cancel₀ hnk_ne
    rw [hstep]
    field_simp [hck_ne, hck1_ne]
    linarith [hch_real]

end Conjunct3

section Conjunct4

private lemma elemSymmC_zero (n : ℕ) (δ : Fin n → ℂ) : elemSymmC n δ 0 = 1 := by
  simp [elemSymmC, Finset.powersetCard_zero]

private lemma elemSymmC_one (n : ℕ) (δ : Fin n → ℂ) :
    elemSymmC n δ 1 = Finset.sum Finset.univ δ := by
  simp [elemSymmC, Finset.powersetCard_one]

private lemma sum_sq_eq_sq_sum_add_two_elemSymmC {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ) :
    (Finset.sum s f) ^ 2 =
      Finset.sum s (fun i => (f i) ^ 2) +
        2 * Finset.sum (s.powersetCard 2) (fun S => Finset.prod S f) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Finset.powersetCard 2 (∅ : Finset ι) = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [Finset.powersetCard_succ_insert ha 1]
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powersetCard] at hS1
      rw [Finset.mem_image] at hS2
      rcases hS2 with ⟨T, hT, rfl⟩
      rw [Finset.mem_powersetCard] at hT
      exact ha (hS1.1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj]
    have himg : Finset.sum ((s.powersetCard 1).image (insert a)) (fun S => Finset.prod S f) =
        f a * Finset.sum s f := by
      rw [Finset.sum_image]
      · have hterm : ∀ T ∈ s.powersetCard 1, Finset.prod (insert a T) f = f a * Finset.prod T f := by
          intro T hT
          have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
          exact Finset.prod_insert haT
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.powersetCard_one,
          Finset.sum_map]
        simp
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha1 : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
        have ha2 : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
        ext x
        by_cases hx : x = a
        · subst hx; simp [ha1, ha2]
        · have hx1 : x ∈ insert a T₁ ↔ x ∈ T₁ := by simp [hx]
          have hx2 : x ∈ insert a T₂ ↔ x ∈ T₂ := by simp [hx]
          rw [← hx1, ← hx2, heq]
    rw [himg, add_sq, ih]
    ring

private lemma elemSymmC_two_of_sum_zero (n : ℕ) (δ : Fin n → ℂ)
    (hsum : Finset.sum Finset.univ δ = 0) :
    2 * elemSymmC n δ 2 = -Finset.sum Finset.univ (fun j => (δ j) ^ 2) := by
  have h := sum_sq_eq_sq_sum_add_two_elemSymmC Finset.univ δ
  rw [hsum, zero_pow two_ne_zero] at h
  change 0 = Finset.sum Finset.univ (fun j => (δ j) ^ 2) + 2 * elemSymmC n δ 2 at h
  linear_combination -h

private lemma prod_one_sub_centered (n : ℕ) (u : ℂ) (δ : Fin n → ℂ) (t : ℂ) :
    Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - t * (u + δ j)) =
      Finset.sum (Finset.range (n + 1)) (fun k =>
        ((-1 : ℂ) ^ k * elemSymmC n δ k) * (t ^ k * (1 - t * u) ^ (n - k))) := by
  have hrew : Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - t * (u + δ j)) =
      Finset.prod Finset.univ (fun j : Fin n => (-t * δ j) + (1 - t * u)) := by
    refine Finset.prod_congr rfl (fun j _ => by ring)
  rw [hrew, Finset.prod_add, Finset.powerset_card_disjiUnion]
  erw [Finset.sum_disjiUnion]
  rw [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold elemSymmC
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hsdiff : (Finset.univ \ S).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hcard]
  rw [Finset.prod_const, hsdiff]
  have hprodS : Finset.prod S (fun j => -t * δ j) = (-1 : ℂ) ^ k * t ^ k * Finset.prod S (fun j => δ j) := by
    have h1 : Finset.prod S (fun j => -t * δ j) =
        Finset.prod S (fun _ => (-1 : ℂ) * t) * Finset.prod S (fun j => δ j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => by ring)
    rw [h1, Finset.prod_const, hcard, mul_pow]
  rw [hprodS]
  ring

private lemma centered_integral_decomp (n : ℕ) (hn : 2 ≤ n) (z : Fin n → ℂ) (u : ℂ)
    (hsum : Finset.sum Finset.univ (fun j : Fin n => z j - u) = 0) :
    let δ : Fin n → ℂ := fun j => z j - u;
    ((n + 1 : ℕ) : ℂ) * intervalIntegral
      (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * z j))
      0 1 volume =
      ((n + 1 : ℕ) : ℂ) * intervalIntegral (fun t : ℝ => (1 - (t : ℂ) * u) ^ n) 0 1 volume +
        Finset.sum (Finset.Icc 2 n) (fun k =>
          ((-1 : ℂ) ^ k * elemSymmC n δ k) *
            (((n + 1 : ℕ) : ℂ) * intervalIntegral
              (fun t : ℝ => (t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k)) 0 1 volume)) := by
  intro δ
  have hfun : (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * z j)) =
      fun t : ℝ => Finset.sum (Finset.range (n + 1)) (fun k =>
        ((-1 : ℂ) ^ k * elemSymmC n δ k) * ((t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k))) := by
    funext t
    have hz : ∀ j : Fin n, z j = u + δ j := fun j => by dsimp only [δ]; ring
    simp_rw [hz]
    exact prod_one_sub_centered n u δ (t : ℂ)
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    have hsplit : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h0 : ((n + 1 : ℕ) : ℂ) * intervalIntegral
        (fun t : ℝ => ((-1 : ℂ) ^ 0 * elemSymmC n δ 0) * ((t : ℂ) ^ 0 * (1 - (t : ℂ) * u) ^ (n - 0)))
        0 1 volume =
        ((n + 1 : ℕ) : ℂ) * intervalIntegral (fun t : ℝ => (1 - (t : ℂ) * u) ^ n) 0 1 volume := by
      congr 1
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp [elemSymmC_zero]
    have h1 : ((n + 1 : ℕ) : ℂ) * intervalIntegral
        (fun t : ℝ => ((-1 : ℂ) ^ 1 * elemSymmC n δ 1) * ((t : ℂ) ^ 1 * (1 - (t : ℂ) * u) ^ (n - 1)))
        0 1 volume = 0 := by
      have he1 : elemSymmC n δ 1 = 0 := by rw [elemSymmC_one]; exact hsum
      simp [he1]
    rw [h0, h1, zero_add]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [intervalIntegral.integral_const_mul]
    ring
  · intro k _
    have hc : Continuous (fun t : ℝ =>
        ((-1 : ℂ) ^ k * elemSymmC n δ k) * ((t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k))) := by
      fun_prop
    exact hc.intervalIntegrable 0 1

private lemma V_main_eq (n : ℕ) (u : ℂ) (hu : u ≠ 0) :
    ((n + 1 : ℕ) : ℂ) * intervalIntegral (fun t : ℝ => (1 - (t : ℂ) * u) ^ n) 0 1 volume =
      (1 - (1 - u) ^ (n + 1)) / u := by
  let F : ℝ → ℂ := fun t => -(1 - (t : ℂ) * u) ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * u)
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hden : ((n + 1 : ℕ) : ℂ) * u ≠ 0 := mul_ne_zero hne hu
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - (t : ℂ) * u) ^ n) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℂ) - (s : ℂ) * u) (-u) t := by
      have hmul : HasDerivAt (fun s : ℝ => (s : ℂ) * u) (1 * u) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
      convert ((hasDerivAt_const t (1 : ℂ)).sub hmul) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => -(1 - (s : ℂ) * u) ^ (n + 1))
        (-(((n + 1 : ℕ) : ℂ) * (1 - (t : ℂ) * u) ^ n * (-u))) t :=
      (h1.pow (n + 1)).neg
    have h3 := h2.div_const (((n + 1 : ℕ) : ℂ) * u)
    convert h3 using 1
    field_simp [hne, hu]
  have hcont : Continuous (fun t : ℝ => (1 - (t : ℂ) * u) ^ n) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [hint]
  dsimp only [F]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero, one_pow]
  field_simp [hne, hu]
  ring

private lemma beta_scaled_bound (n k : ℕ) (hkn : k ≤ n) (a b : ℝ)
    (ha : 0 < a) (hb0 : 0 ≤ b) (hba : b ≤ 1 / a) :
    intervalIntegral (fun t : ℝ => t ^ k * (1 - a * t) ^ (n - k)) 0 b volume ≤
      1 / (a ^ (k + 1) * ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) := by
  let f : ℝ → ℝ := fun t => t ^ k * (1 - a * t) ^ (n - k)
  have hf_cont : Continuous f :=
    (continuous_id.pow k).mul ((continuous_const.sub (continuous_const.mul continuous_id)).pow (n - k))
  have hf_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / a), 0 ≤ f t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 / a := ht.2
    have h1at : 0 ≤ 1 - a * t := by
      have : a * t ≤ 1 := (le_div_iff₀' ha).mp ht1
      linarith
    exact mul_nonneg (pow_nonneg ht0 k) (pow_nonneg h1at (n - k))
  have hsplit : intervalIntegral f 0 (1 / a) volume =
      intervalIntegral f 0 b volume + intervalIntegral f b (1 / a) volume :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 b) (hf_cont.intervalIntegrable b (1 / a))).symm
  have htail_nonneg : 0 ≤ intervalIntegral f b (1 / a) volume := by
    refine intervalIntegral.integral_nonneg hba (fun t ht => hf_nonneg t ⟨hb0.trans ht.1, ht.2⟩)
  have hle : intervalIntegral f 0 b volume ≤ intervalIntegral f 0 (1 / a) volume := by linarith
  have hfull : intervalIntegral f 0 (1 / a) volume =
      1 / (a ^ (k + 1) * ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) := by
    have hfun : f = fun t : ℝ => (a ^ k)⁻¹ * ((a * t) ^ k * (1 - a * t) ^ (n - k)) := by
      funext t
      dsimp only [f]
      rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero k ha.ne')]
    rw [hfun, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_left (fun y : ℝ => y ^ k * (1 - y) ^ (n - k))
      ha.ne' (a := (0 : ℝ)) (b := 1 / a)
    simp only [mul_zero, mul_one_div_cancel ha.ne', smul_eq_mul] at hcomp
    rw [hcomp]
    have hbeta := conjunct3 n k hkn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have hbeta' : intervalIntegral (fun y : ℝ => y ^ k * (1 - y) ^ (n - k)) 0 1 volume =
        1 / (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) := by
      have h1 : ((n + 1 : ℕ) : ℝ) * intervalIntegral (fun y : ℝ => y ^ k * (1 - y) ^ (n - k)) 0 1 volume =
          1 / (Nat.choose n k : ℝ) := hbeta
      field_simp [hn1_pos.ne', hch_pos.ne'] at h1 ⊢
      linarith
    rw [hbeta']
    field_simp [ha.ne', hn1_pos.ne', hch_pos.ne']
    ring
  exact hle.trans_eq hfull

private lemma norm_one_sub_mul_sq (u : ℂ) (t : ℝ) :
    ‖(1 : ℂ) - (t : ℂ) * u‖ ^ 2 = 1 - 2 * u.re * t + ‖u‖ ^ 2 * t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    zero_sub]
  ring

private lemma norm_one_sub_mul_global {u : ℂ} (hR : (915 : ℝ) / 1000 ≤ ‖u‖)
    (hre : ‖u‖ ^ 2 ≤ u.re) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(1 : ℂ) - (t : ℂ) * u‖ ≤ 1 - (596 : ℝ) / 1000 * t ∧ 0 ≤ 1 - (596 : ℝ) / 1000 * t := by
  have hnonneg : 0 ≤ 1 - (596 : ℝ) / 1000 * t := by linarith
  refine ⟨?_, hnonneg⟩
  rw [← sq_le_sq₀ (norm_nonneg _) hnonneg, norm_one_sub_mul_sq]
  have hRsq : ((915 : ℝ) / 1000) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith
  have h1 : 1 - 2 * u.re * t + ‖u‖ ^ 2 * t ^ 2 ≤ 1 - 2 * ‖u‖ ^ 2 * t + ‖u‖ ^ 2 * t ^ 2 := by
    have : 0 ≤ 2 * (u.re - ‖u‖ ^ 2) * t := mul_nonneg (by linarith) ht0
    linarith
  have h2 : 1 - 2 * ‖u‖ ^ 2 * t + ‖u‖ ^ 2 * t ^ 2 ≤ (1 - (596 : ℝ) / 1000 * t) ^ 2 := by
    have hcoeff : 0 ≤ (2 * t - t ^ 2) * (‖u‖ ^ 2 - ((915 : ℝ) / 1000) ^ 2) := by
      have h2t : 0 ≤ 2 * t - t ^ 2 := by nlinarith
      exact mul_nonneg h2t (by linarith)
    nlinarith
  exact h1.trans h2

private lemma norm_one_sub_mul_local {u : ℂ} (hR : (915 : ℝ) / 1000 ≤ ‖u‖)
    (hre : ‖u‖ ^ 2 ≤ u.re) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (55 : ℝ) / 100) :
    ‖(1 : ℂ) - (t : ℂ) * u‖ ≤ 1 - (77 : ℝ) / 100 * t ∧ 0 ≤ 1 - (77 : ℝ) / 100 * t := by
  have hnonneg : 0 ≤ 1 - (77 : ℝ) / 100 * t := by linarith
  refine ⟨?_, hnonneg⟩
  rw [← sq_le_sq₀ (norm_nonneg _) hnonneg, norm_one_sub_mul_sq]
  have hRsq : ((915 : ℝ) / 1000) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith
  have h1 : 1 - 2 * u.re * t + ‖u‖ ^ 2 * t ^ 2 ≤ 1 - 2 * ‖u‖ ^ 2 * t + ‖u‖ ^ 2 * t ^ 2 := by
    have : 0 ≤ 2 * (u.re - ‖u‖ ^ 2) * t := mul_nonneg (by linarith) ht0
    linarith
  have h2 : 1 - 2 * ‖u‖ ^ 2 * t + ‖u‖ ^ 2 * t ^ 2 ≤ (1 - (77 : ℝ) / 100 * t) ^ 2 := by
    have hcoeff : 0 ≤ (2 * t - t ^ 2) * (‖u‖ ^ 2 - ((915 : ℝ) / 1000) ^ 2) := by
      have h2t : 0 ≤ 2 * t - t ^ 2 := by nlinarith
      exact mul_nonneg h2t (by linarith)
    nlinarith
  exact h1.trans h2

private lemma norm_one_sub_mul_tail {u : ℂ} (hR : (915 : ℝ) / 1000 ≤ ‖u‖)
    (hre : ‖u‖ ^ 2 ≤ u.re) {t : ℝ} (ht0 : (55 : ℝ) / 100 ≤ t) (ht1 : t ≤ 1) :
    ‖(1 : ℂ) - (t : ℂ) * u‖ ≤ (577 : ℝ) / 1000 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_one_sub_mul_sq]
  have hRsq : ((915 : ℝ) / 1000) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith
  have h1 : 1 - 2 * u.re * t + ‖u‖ ^ 2 * t ^ 2 ≤ 1 - 2 * ‖u‖ ^ 2 * t + ‖u‖ ^ 2 * t ^ 2 := by
    have : 0 ≤ 2 * (u.re - ‖u‖ ^ 2) * t := mul_nonneg (by linarith) (by linarith)
    linarith
  have h2 : 1 - 2 * ‖u‖ ^ 2 * t + ‖u‖ ^ 2 * t ^ 2 ≤ ((577 : ℝ) / 1000) ^ 2 := by
    have hcoeff : 0 ≤ (2 * t - t ^ 2) * (‖u‖ ^ 2 - ((915 : ℝ) / 1000) ^ 2) := by
      have h2t : 0 ≤ 2 * t - t ^ 2 := by nlinarith
      exact mul_nonneg h2t (by linarith)
    nlinarith
  exact h1.trans h2

private lemma I_k_global_bound (n k : ℕ) (hkn : k ≤ n) (u : ℂ)
    (hR : (915 : ℝ) / 1000 ≤ ‖u‖) (hre : ‖u‖ ^ 2 ≤ u.re) :
    ((n + 1 : ℕ) : ℝ) * ‖intervalIntegral (fun t : ℝ => (t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k)) 0 1 volume‖ ≤
      1 / (((596 : ℝ) / 1000) ^ (k + 1) * (Nat.choose n k : ℝ)) := by
  have h1 := intervalIntegral.norm_integral_le_integral_norm
    (f := fun t : ℝ => (t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k)) (μ := volume) (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hcont_norm : Continuous (fun t : ℝ => ‖(t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k)‖) := by
    fun_prop
  have hcont_rhs : Continuous (fun t : ℝ => t ^ k * (1 - (596 : ℝ) / 1000 * t) ^ (n - k)) := by
    fun_prop
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k)‖ ≤ t ^ k * (1 - (596 : ℝ) / 1000 * t) ^ (n - k) := by
    intro t ht
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hg := norm_one_sub_mul_global hR hre ht.1 ht.2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg.1 _) (pow_nonneg ht.1 k)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
    (hcont_norm.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) hpt
  have h3 := beta_scaled_bound n k hkn ((596 : ℝ) / 1000) 1 (by norm_num) (by norm_num) (by norm_num)
  have htot := h1.trans (h2.trans h3)
  have hn1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left htot hn1
  refine hmul.trans_eq ?_
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn1_ne]

private lemma I_k_twopiece_bound (n k : ℕ) (hkn : k ≤ n) (u : ℂ)
    (hR : (915 : ℝ) / 1000 ≤ ‖u‖) (hre : ‖u‖ ^ 2 ≤ u.re) :
    ((n + 1 : ℕ) : ℝ) * ‖intervalIntegral (fun t : ℝ => (t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k)) 0 1 volume‖ ≤
      1 / (((77 : ℝ) / 100) ^ (k + 1) * (Nat.choose n k : ℝ)) +
        ((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - k) := by
  let g : ℝ → ℝ := fun t => ‖(t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k)‖
  have hcont_g : Continuous g := by dsimp only [g]; fun_prop
  have h1 := intervalIntegral.norm_integral_le_integral_norm
    (f := fun t : ℝ => (t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k)) (μ := volume) (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hsplit : intervalIntegral g 0 1 volume =
      intervalIntegral g 0 ((55 : ℝ) / 100) volume +
        intervalIntegral g ((55 : ℝ) / 100) 1 volume :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable 0 ((55 : ℝ) / 100))
      (hcont_g.intervalIntegrable ((55 : ℝ) / 100) 1)).symm
  have hp1 : intervalIntegral g 0 ((55 : ℝ) / 100) volume ≤
      1 / (((77 : ℝ) / 100) ^ (k + 1) * ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) := by
    have hcont_rhs : Continuous (fun t : ℝ => t ^ k * (1 - (77 : ℝ) / 100 * t) ^ (n - k)) := by
      fun_prop
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) ((55 : ℝ) / 100),
        g t ≤ t ^ k * (1 - (77 : ℝ) / 100 * t) ^ (n - k) := by
      intro t ht
      dsimp only [g]
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hl := norm_one_sub_mul_local hR hre ht.1 ht.2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hl.1 _) (pow_nonneg ht.1 k)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
      (hcont_g.intervalIntegrable 0 ((55 : ℝ) / 100))
      (hcont_rhs.intervalIntegrable 0 ((55 : ℝ) / 100)) hpt
    have hbeta := beta_scaled_bound n k hkn ((77 : ℝ) / 100) ((55 : ℝ) / 100)
      (by norm_num) (by norm_num) (by norm_num)
    exact hmono.trans hbeta
  have hp2 : intervalIntegral g ((55 : ℝ) / 100) 1 volume ≤
      ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - k) := by
    have hpt : ∀ t ∈ Set.Icc ((55 : ℝ) / 100) 1,
        g t ≤ ((577 : ℝ) / 1000) ^ (n - k) := by
      intro t ht
      dsimp only [g]
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
      have ht_pow : t ^ k ≤ 1 := pow_le_one₀ (by linarith [ht.1]) ht.2
      have htail := norm_one_sub_mul_tail hR hre ht.1 ht.2
      calc t ^ k * ‖(1 : ℂ) - (t : ℂ) * u‖ ^ (n - k)
          ≤ 1 * ((577 : ℝ) / 1000) ^ (n - k) := by
            gcongr
        _ = ((577 : ℝ) / 1000) ^ (n - k) := one_mul _
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
      (hcont_g.intervalIntegrable ((55 : ℝ) / 100) 1)
      (continuous_const.intervalIntegrable ((55 : ℝ) / 100) 1) hpt
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hn1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  have hcomb : intervalIntegral g 0 1 volume ≤
      1 / (((77 : ℝ) / 100) ^ (k + 1) * ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) +
        ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - k) := by
    rw [hsplit]
    exact add_le_add hp1 hp2
  have hmul := mul_le_mul_of_nonneg_left (h1.trans hcomb) hn1
  refine hmul.trans_eq ?_
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn1_ne]

private lemma choose_ratio_mono (n k : ℕ) (hn : 23 ≤ n) (hk3 : 3 ≤ k) (hk14 : k ≤ 14) :
    (n : ℝ) ^ ((k : ℝ) / 2) / (Nat.choose n k : ℝ) ≤
      (23 : ℝ) ^ ((k : ℝ) / 2) / (Nat.choose 23 k : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hch_n_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hch_n1_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hlhs_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2) / (Nat.choose (n + 1) k : ℝ) := by
      positivity
    have hrhs_nonneg : 0 ≤ (n : ℝ) ^ ((k : ℝ) / 2) / (Nat.choose n k : ℝ) := by positivity
    rw [← sq_le_sq₀ hlhs_nonneg hrhs_nonneg, div_pow, div_pow]
    have hpow_sq : ∀ x : ℝ, 0 ≤ x → (x ^ ((k : ℝ) / 2)) ^ 2 = x ^ k := by
      intro x hx
      calc (x ^ ((k : ℝ) / 2)) ^ 2
          = (x ^ ((k : ℝ) / 2)) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast (x ^ ((k : ℝ) / 2)) 2).symm
        _ = x ^ (((k : ℝ) / 2) * ((2 : ℕ) : ℝ)) :=
            (Real.rpow_mul hx ((k : ℝ) / 2) ((2 : ℕ) : ℝ)).symm
        _ = x ^ (k : ℝ) := by congr 1; push_cast; ring
        _ = x ^ k := Real.rpow_natCast x k
    rw [hpow_sq ((n + 1 : ℕ) : ℝ) hn1_pos.le, hpow_sq (n : ℝ) hn_pos.le]
    rw [div_le_div_iff₀ (pow_pos hch_n1_pos 2) (pow_pos hch_n_pos 2)]
    have hch_rel : (Nat.choose n k : ℝ) * ((n + 1 : ℕ) : ℝ) =
        (Nat.choose (n + 1) k : ℝ) * ((n + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n k
    have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n + 1 - k by omega)
    have hkey : ((n + 1 : ℕ) : ℝ) ^ (k - 2) * ((n + 1 - k : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ k := by
      have hquad : ((n + 1 : ℕ) : ℝ) * ((n + 1 - k : ℕ) : ℝ) ^ 2 ≤
          (n : ℝ) ^ 2 * ((n + 3 - k : ℕ) : ℝ) := by
        have hnk_cast : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
          have : k ≤ n + 1 := by omega
          push_cast [this]
          ring
        have hnk3_cast : ((n + 3 - k : ℕ) : ℝ) = (n : ℝ) + 3 - (k : ℝ) := by
          have : k ≤ n + 3 := by omega
          push_cast [this]
          ring
        rw [hnk_cast, hnk3_cast]
        push_cast
        have hn_r : (23 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hk3_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have hk14_r : (k : ℝ) ≤ 14 := by exact_mod_cast hk14
        nlinarith [mul_nonneg (sub_nonneg.mpr hk3_r) (sub_nonneg.mpr hk14_r),
          mul_nonneg (sub_nonneg.mpr hn_r) (sub_nonneg.mpr hk3_r),
          mul_nonneg (sub_nonneg.mpr hn_r) (sub_nonneg.mpr hk14_r)]
      have hbern : ((n + 3 - k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
          ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (k - 2) := by
        have ha : (-2 : ℝ) ≤ -1 / ((n + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
          rw [neg_div, neg_le_neg_iff]
          exact div_le_self zero_le_one this |>.trans (by norm_num)
        have h1 := one_add_mul_le_pow ha (k - 2)
        have hlhs : 1 + ((k - 2 : ℕ) : ℝ) * (-1 / ((n + 1 : ℕ) : ℝ)) =
            ((n + 3 - k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          have hle1 : 2 ≤ k := by omega
          have hle2 : k ≤ n + 3 := by omega
          rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
          push_cast
          field_simp [hn1_pos.ne']
          ring
        have hrhs : 1 + (-1 / ((n + 1 : ℕ) : ℝ)) = (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp [hn1_pos.ne']
          ring
        rw [hlhs, hrhs] at h1
        exact h1
      have hbern' : ((n + 3 - k : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (k - 3) ≤ (n : ℝ) ^ (k - 2) := by
        have hdiv : ((n + 3 - k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
            (n : ℝ) ^ (k - 2) / ((n + 1 : ℕ) : ℝ) ^ (k - 2) := by
          rwa [div_pow] at hbern
        have hmul := mul_le_mul_of_nonneg_right hdiv (pow_nonneg hn1_pos.le (k - 2))
        rw [div_mul_cancel₀ _ (pow_ne_zero (k - 2) hn1_pos.ne')] at hmul
        refine le_trans (le_of_eq ?_) hmul
        have hk_eq : k - 2 = (k - 3) + 1 := by omega
        rw [hk_eq, pow_succ]
        field_simp [hn1_pos.ne']
      calc ((n + 1 : ℕ) : ℝ) ^ (k - 2) * ((n + 1 - k : ℕ) : ℝ) ^ 2
          = ((n + 1 : ℕ) : ℝ) ^ (k - 3) * (((n + 1 : ℕ) : ℝ) * ((n + 1 - k : ℕ) : ℝ) ^ 2) := by
            have hk_eq : k - 2 = (k - 3) + 1 := by omega
            rw [hk_eq, pow_succ']
            ring
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (k - 3) * ((n : ℝ) ^ 2 * ((n + 3 - k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hquad (pow_nonneg hn1_pos.le (k - 3))
        _ = (n : ℝ) ^ 2 * (((n + 3 - k : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (k - 3)) := by ring
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) :=
            mul_le_mul_of_nonneg_left hbern' (sq_nonneg _)
        _ = (n : ℝ) ^ k := by
            rw [← pow_add]
            congr 1
            omega
    have hmul_c : ((n + 1 : ℕ) : ℝ) ^ k * (Nat.choose n k : ℝ) ^ 2 * ((n + 1 - k : ℕ) : ℝ) ^ 2 ≤
        (n : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) ^ 2 * ((n + 1 - k : ℕ) : ℝ) ^ 2 := by
      have hL : ((n + 1 : ℕ) : ℝ) ^ k * (Nat.choose n k : ℝ) ^ 2 * ((n + 1 - k : ℕ) : ℝ) ^ 2 =
          ((Nat.choose n k : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) *
            (((n + 1 : ℕ) : ℝ) ^ (k - 2) * ((n + 1 - k : ℕ) : ℝ) ^ 2) := by
        have hpow_k : ((n + 1 : ℕ) : ℝ) ^ k =
            ((n + 1 : ℕ) : ℝ) ^ (k - 2) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow_k]
        ring
      have hR : (n : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) ^ 2 * ((n + 1 - k : ℕ) : ℝ) ^ 2 =
          ((Nat.choose n k : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) * (n : ℝ) ^ k := by
        have hsq : ((Nat.choose (n + 1) k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) ^ 2 =
            ((Nat.choose n k : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [hch_rel]
        calc (n : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) ^ 2 * ((n + 1 - k : ℕ) : ℝ) ^ 2
            = (n : ℝ) ^ k * ((Nat.choose (n + 1) k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) ^ 2 := by ring
          _ = (n : ℝ) ^ k * ((Nat.choose n k : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 2 := by rw [hsq]
          _ = ((Nat.choose n k : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) * (n : ℝ) ^ k := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hkey (by positivity)
    exact le_of_mul_le_mul_right hmul_c (pow_pos hnk_pos 2)

private lemma tail_mono_24 (n k : ℕ) (hn : 23 ≤ n) (hk2 : 2 ≤ k) (hk4 : k ≤ 4) :
    (n : ℝ) ^ ((k : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) * ((577 : ℝ) / 1000) ^ (n - k) ≤
      (23 : ℝ) ^ ((k : ℝ) / 2) * 24 * ((577 : ℝ) / 1000) ^ (23 - k) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    refine le_trans ?_ ih
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep_n : ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2) * ((n + 2 : ℕ) : ℝ) *
        ((577 : ℝ) / 1000) ^ (n + 1 - k) ≤
        (n : ℝ) ^ ((k : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) * ((577 : ℝ) / 1000) ^ (n - k) := by
      have hpow_sub : ((577 : ℝ) / 1000) ^ (n + 1 - k) =
          ((577 : ℝ) / 1000) ^ (n - k) * ((577 : ℝ) / 1000) := by
        rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
      rw [hpow_sub]
      have hratio_rpow : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((k : ℝ) / 2) ≤
          (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
        have hge1 : 1 ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [one_le_div hn_pos]
          exact_mod_cast (by omega : n ≤ n + 1)
        have hexp : (k : ℝ) / 2 ≤ (2 : ℝ) := by
          have : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
          linarith
        calc (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((k : ℝ) / 2)
            ≤ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge1 hexp
          _ = (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := Real.rpow_two _
      have hratio : ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2) * ((n + 2 : ℕ) : ℝ) * ((577 : ℝ) / 1000) ≤
          (n : ℝ) ^ ((k : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) := by
        have h1 : ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2) ≤
            (n : ℝ) ^ ((k : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
          have hdiv : ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2) =
              (n : ℝ) ^ ((k : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((k : ℝ) / 2) := by
            rw [Real.div_rpow hn1_pos.le hn_pos.le]
            field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']
          rw [hdiv]
          exact mul_le_mul_of_nonneg_left hratio_rpow (Real.rpow_nonneg hn_pos.le _)
        have h2 : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 * ((n + 2 : ℕ) : ℝ) * ((577 : ℝ) / 1000) ≤
            ((n + 1 : ℕ) : ℝ) := by
          rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hn_pos 2)]
          push_cast
          have hn_r : (23 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith [sq_nonneg ((n : ℝ) - 23)]
        calc ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2) * ((n + 2 : ℕ) : ℝ) * ((577 : ℝ) / 1000)
            ≤ (n : ℝ) ^ ((k : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 * ((n + 2 : ℕ) : ℝ) *
                ((577 : ℝ) / 1000) := by
              gcongr
          _ = (n : ℝ) ^ ((k : ℝ) / 2) *
                ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 * ((n + 2 : ℕ) : ℝ) * ((577 : ℝ) / 1000)) := by
              ring
          _ ≤ (n : ℝ) ^ ((k : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hn_pos.le _)
      calc ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2) * ((n + 2 : ℕ) : ℝ) *
              (((577 : ℝ) / 1000) ^ (n - k) * ((577 : ℝ) / 1000))
          = (((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2) * ((n + 2 : ℕ) : ℝ) * ((577 : ℝ) / 1000)) *
              ((577 : ℝ) / 1000) ^ (n - k) := by ring
        _ ≤ ((n : ℝ) ^ ((k : ℝ) / 2) * ((n + 1 : ℕ) : ℝ)) * ((577 : ℝ) / 1000) ^ (n - k) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (n : ℝ) ^ ((k : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) * ((577 : ℝ) / 1000) ^ (n - k) := by
            ring
    exact hstep_n

private def pcBound (k : ℕ) : ℝ :=
  match k with
  | 3 => 96
  | 4 => 245
  | 5 => 554
  | 6 => 1134
  | 7 => 2135
  | 8 => 3740
  | 9 => 6156
  | 10 => 9583
  | 11 => 14190
  | 12 => 20077
  | 13 => 27246
  | 14 => 35578
  | _ => 0

private lemma pcBound_spec (k : ℕ) (hk3 : 3 ≤ k) (hk14 : k ≤ 14) :
    (Real.exp 1 * 23 / (k : ℝ)) ^ ((k : ℝ) / 2) ≤ pcBound k := by
  have hexp : Real.exp 1 ≤ (272 : ℝ) / 100 := by
    linarith [Real.exp_one_lt_d9]
  have h1 : (Real.exp 1 * 23 / (k : ℝ)) ^ ((k : ℝ) / 2) ≤
      (((272 : ℝ) / 100) * 23 / (k : ℝ)) ^ ((k : ℝ) / 2) := by
    gcongr
  refine h1.trans ?_
  have hnonneg_L : 0 ≤ (((272 : ℝ) / 100) * 23 / (k : ℝ)) ^ ((k : ℝ) / 2) := by
    positivity
  have hnonneg_R : 0 ≤ pcBound k := by
    interval_cases k <;> simp [pcBound]
  rw [← sq_le_sq₀ hnonneg_L hnonneg_R]
  have hsq_L : ((((272 : ℝ) / 100) * 23 / (k : ℝ)) ^ ((k : ℝ) / 2)) ^ 2 =
      (((272 : ℝ) / 100) * 23 / (k : ℝ)) ^ k := by
    calc ((((272 : ℝ) / 100) * 23 / (k : ℝ)) ^ ((k : ℝ) / 2)) ^ 2
        = ((((272 : ℝ) / 100) * 23 / (k : ℝ)) ^ ((k : ℝ) / 2)) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ = (((272 : ℝ) / 100) * 23 / (k : ℝ)) ^ (((k : ℝ) / 2) * 2) :=
          (Real.rpow_mul (by positivity) _ 2).symm
      _ = (((272 : ℝ) / 100) * 23 / (k : ℝ)) ^ (k : ℝ) := by congr 1; ring
      _ = (((272 : ℝ) / 100) * 23 / (k : ℝ)) ^ k := Real.rpow_natCast _ k
  rw [hsq_L]
  interval_cases k <;> simp [pcBound] <;> norm_num

private lemma choose_23_values :
    Nat.choose 23 3 = 1771 ∧ Nat.choose 23 4 = 8855 ∧ Nat.choose 23 5 = 33649 ∧
    Nat.choose 23 6 = 100947 ∧ Nat.choose 23 7 = 245157 ∧ Nat.choose 23 8 = 490314 ∧
    Nat.choose 23 9 = 817190 ∧ Nat.choose 23 10 = 1144066 ∧ Nat.choose 23 11 = 1352078 ∧
    Nat.choose 23 12 = 1352078 ∧ Nat.choose 23 13 = 1144066 ∧ Nat.choose 23 14 = 817190 := by
  have c2 : Nat.choose 23 2 = 253 := by norm_num [Nat.choose_two_right]
  have c3 : Nat.choose 23 3 * 3 = Nat.choose 23 2 * 21 := Nat.choose_succ_right_eq 23 2
  have c4 : Nat.choose 23 4 * 4 = Nat.choose 23 3 * 20 := Nat.choose_succ_right_eq 23 3
  have c5 : Nat.choose 23 5 * 5 = Nat.choose 23 4 * 19 := Nat.choose_succ_right_eq 23 4
  have c6 : Nat.choose 23 6 * 6 = Nat.choose 23 5 * 18 := Nat.choose_succ_right_eq 23 5
  have c7 : Nat.choose 23 7 * 7 = Nat.choose 23 6 * 17 := Nat.choose_succ_right_eq 23 6
  have c8 : Nat.choose 23 8 * 8 = Nat.choose 23 7 * 16 := Nat.choose_succ_right_eq 23 7
  have c9 : Nat.choose 23 9 * 9 = Nat.choose 23 8 * 15 := Nat.choose_succ_right_eq 23 8
  have c10 : Nat.choose 23 10 * 10 = Nat.choose 23 9 * 14 := Nat.choose_succ_right_eq 23 9
  have c11 : Nat.choose 23 11 * 11 = Nat.choose 23 10 * 13 := Nat.choose_succ_right_eq 23 10
  have c12 : Nat.choose 23 12 * 12 = Nat.choose 23 11 * 12 := Nat.choose_succ_right_eq 23 11
  have c13 : Nat.choose 23 13 * 13 = Nat.choose 23 12 * 11 := Nat.choose_succ_right_eq 23 12
  have c14 : Nat.choose 23 14 * 14 = Nat.choose 23 13 * 10 := Nat.choose_succ_right_eq 23 13
  omega

private noncomputable def pcCap (k : ℕ) : ℝ :=
  match k with
  | 5 => (25 : ℝ) / 1000
  | 6 => (12 : ℝ) / 1000
  | 7 => (6 : ℝ) / 1000
  | 8 => (4 : ℝ) / 1000
  | 9 => (3 : ℝ) / 1000
  | 10 => (2 : ℝ) / 1000
  | 11 => (2 : ℝ) / 1000
  | 12 => (2 : ℝ) / 1000
  | 13 => (2 : ℝ) / 1000
  | 14 => (2 : ℝ) / 1000
  | _ => 0

private lemma pcCap_bound (k : ℕ) (hk5 : 5 ≤ k) (hk14 : k ≤ 14) :
    pcBound k * ((404 : ℝ) / 1000) ^ (k - 2) /
        (((596 : ℝ) / 1000) ^ (k + 1) * (Nat.choose 23 k : ℝ)) ≤ pcCap k := by
  rcases choose_23_values with
    ⟨_, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  interval_cases k <;> simp [pcBound, pcCap, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] <;>
    norm_num

private lemma maclaurin_delta_bound (n k : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (δ : Fin n → ℂ) {s : ℝ} (hs : 0 ≤ s)
    (hσ2 : Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2) ≤ (n : ℝ) * s ^ 2) :
    ‖elemSymmC n δ k‖ ≤ (Nat.choose n k : ℝ) * s ^ k := by
  let x : Fin n → ℝ := fun j => ‖δ j‖
  have hx : ∀ j, 0 ≤ x j := fun j => norm_nonneg (δ j)
  have hmac := (conjunct1 n x hn hx).2 k hk1 hkn
  dsimp only at hmac
  have hE1 : (Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard 1)
      (fun S => Finset.prod S (fun j => x j))) / (Nat.choose n 1 : ℝ) ≤ s := by
    have hsum1 : Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard 1)
        (fun S => Finset.prod S (fun j => x j)) = Finset.sum Finset.univ x := by
      simp [Finset.powersetCard_one]
    rw [hsum1, Nat.choose_one_right]
    have hcs : (Finset.sum Finset.univ x) ^ 2 ≤ (n : ℝ) ^ 2 * s ^ 2 := by
      have h0 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := x)
      rw [Finset.card_univ, Fintype.card_fin] at h0
      have h1 : (n : ℝ) * Finset.sum Finset.univ (fun j => x j ^ 2) ≤ (n : ℝ) * ((n : ℝ) * s ^ 2) :=
        mul_le_mul_of_nonneg_left hσ2 (Nat.cast_nonneg n)
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsum_le : Finset.sum Finset.univ x ≤ (n : ℝ) * s := by
      have hnonneg : 0 ≤ Finset.sum Finset.univ x := Finset.sum_nonneg (fun j _ => hx j)
      have hsq : (Finset.sum Finset.univ x) ^ 2 ≤ ((n : ℝ) * s) ^ 2 := by linarith
      exact (sq_le_sq₀ hnonneg (mul_nonneg hn_pos.le hs)).mp hsq
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  have hnorm_le : ‖elemSymmC n δ k‖ ≤
      Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k)
        (fun S => Finset.prod S (fun j => x j)) := by
    unfold elemSymmC
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum (fun S _ => ?_)
    rw [norm_prod]
  have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hpow : (Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard 1)
      (fun S => Finset.prod S (fun j => x j)) / (Nat.choose n 1 : ℝ)) ^ k ≤ s ^ k := by
    have hnonneg : 0 ≤ Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard 1)
        (fun S => Finset.prod S (fun j => x j)) / (Nat.choose n 1 : ℝ) := by
      refine div_nonneg (Finset.sum_nonneg (fun S _ => Finset.prod_nonneg (fun j _ => hx j))) ?_
      positivity
    gcongr
  have hEk : Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k)
      (fun S => Finset.prod S (fun j => x j)) / (Nat.choose n k : ℝ) ≤ s ^ k := hmac.trans hpow
  have hmul := (div_le_iff₀ hch_pos).mp hEk
  linarith

private lemma conjunct4 :
    ∀ (n : ℕ) (z : Fin n → ℂ), 23 ≤ n → (∀ j : Fin n, ‖z j‖ ≤ 1) →
      let u : ℂ := ((n : ℂ)⁻¹) * Finset.sum Finset.univ (fun j : Fin n => z j);
      let R : ℝ := ‖u‖;
      (915 : ℝ) / 1000 ≤ R → R < 1 → R ^ 2 ≤ u.re →
      1 < ((n + 1 : ℕ) : ℝ) * ‖intervalIntegral (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * z j)) 0 1 volume‖ := by
  intro n z hn hz u R hR_lb hR_ub hR_re
  let δ : Fin n → ℂ := fun j => z j - u
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_δ : Finset.sum Finset.univ δ = 0 := by
    have h1 : Finset.sum Finset.univ δ =
        Finset.sum Finset.univ z - (n : ℂ) * u := by
      simp only [δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have h2 : (n : ℂ) * u = Finset.sum Finset.univ z := by
      dsimp only [u]
      rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
    rw [h1, h2, sub_self]
  set σ2 : ℝ := Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2)
  have hvar : Finset.sum Finset.univ (fun j : Fin n => ‖z j‖ ^ 2) = (n : ℝ) * R ^ 2 + σ2 := by
    have hpt : ∀ j : Fin n, ‖z j‖ ^ 2 = R ^ 2 + 2 * (u * star (δ j)).re + ‖δ j‖ ^ 2 := by
      intro j
      have hz_eq : z j = u + δ j := by dsimp only [δ]; ring
      rw [hz_eq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hcross : Finset.sum Finset.univ (fun j : Fin n => (u * star (δ j)).re) = 0 := by
      have h1 : Finset.sum Finset.univ (fun j : Fin n => (u * star (δ j)).re) =
          (u * star (Finset.sum Finset.univ δ)).re := by
        rw [← Complex.re_sum, ← Finset.mul_sum, star_sum]
      rw [h1, hsum_δ, star_zero, mul_zero, Complex.zero_re]
    rw [hcross, mul_zero, add_zero]
  set s : ℝ := Real.sqrt (1 - R ^ 2)
  have h1mR2_pos : 0 < 1 - R ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mR2_pos
  have hs_sq : s ^ 2 = 1 - R ^ 2 := Real.sq_sqrt h1mR2_pos.le
  have hs_ub : s ≤ (404 : ℝ) / 1000 := by
    rw [← sq_le_sq₀ hs_pos.le (by norm_num), hs_sq]
    nlinarith
  have hσ2_le : σ2 ≤ (n : ℝ) * s ^ 2 := by
    have hsum_le : Finset.sum Finset.univ (fun j : Fin n => ‖z j‖ ^ 2) ≤ (n : ℝ) := by
      calc Finset.sum Finset.univ (fun j : Fin n => ‖z j‖ ^ 2)
          ≤ Finset.sum Finset.univ (fun _ : Fin n => (1 : ℝ)) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            have hj := hz j
            nlinarith [norm_nonneg (z j)]
        _ = (n : ℝ) := by simp
    rw [hvar] at hsum_le
    rw [hs_sq]
    linarith
  have hR_pos : 0 < R := by linarith
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hR_pos.ne'
  let V : ℂ := ((n + 1 : ℕ) : ℂ) *
    intervalIntegral (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * z j))
      0 1 volume
  let I_k : ℕ → ℂ := fun k => ((n + 1 : ℕ) : ℂ) *
    intervalIntegral (fun t : ℝ => (t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k)) 0 1 volume
  let V_main : ℂ := (1 - (1 - u) ^ (n + 1)) / u
  have hdecomp : V = V_main + Finset.sum (Finset.Icc 2 n) (fun k =>
      ((-1 : ℂ) ^ k * elemSymmC n δ k) * I_k k) := by
    have hd := centered_integral_decomp n (by omega) z u hsum_δ
    change V = ((n + 1 : ℕ) : ℂ) *
        intervalIntegral (fun t : ℝ => (1 - (t : ℂ) * u) ^ n) 0 1 volume +
        Finset.sum (Finset.Icc 2 n) (fun k => ((-1 : ℂ) ^ k * elemSymmC n δ k) * I_k k) at hd
    rw [hd, V_main_eq n u hu_ne]
  have h1mu : ‖1 - u‖ ≤ s := by
    rw [← sq_le_sq₀ (norm_nonneg _) hs_pos.le, hs_sq]
    have hsq : ‖1 - u‖ ^ 2 = 1 - 2 * u.re + R ^ 2 := by
      dsimp only [R]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        zero_sub]
      ring
    linarith
  have hV_main_lb : 1 + ((499 : ℝ) / 1000) * s ^ 2 ≤ ‖V_main‖ := by
    have hpow_le : ‖1 - u‖ ^ (n + 1) ≤ s ^ 2 * ((404 : ℝ) / 1000) ^ 22 := by
      have hs1 : s ≤ 1 := hs_ub.trans (by norm_num)
      calc ‖1 - u‖ ^ (n + 1) ≤ s ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) h1mu (n + 1)
        _ ≤ s ^ 24 := pow_le_pow_of_le_one hs_pos.le hs1 (by omega)
        _ = s ^ 2 * s ^ 22 := by ring
        _ ≤ s ^ 2 * ((404 : ℝ) / 1000) ^ 22 := by gcongr
    have hnum_lb : 1 - ‖1 - u‖ ^ (n + 1) ≤ ‖1 - (1 - u) ^ (n + 1)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((1 - u) ^ (n + 1))
      simpa [norm_pow] using htri
    have hVnorm : (1 - ‖1 - u‖ ^ (n + 1)) / R ≤ ‖V_main‖ := by
      dsimp only [V_main]
      rw [norm_div]
      exact div_le_div_of_nonneg_right hnum_lb hR_pos.le
    have h1mR_div : s ^ 2 / 2 ≤ (1 - R) / R := by
      have h2 : R * (1 + R) ≤ 2 := by nlinarith
      have hpos_prod : 0 < R * (1 + R) := by positivity
      have hdiv_le : s ^ 2 / 2 ≤ s ^ 2 / (R * (1 + R)) :=
        div_le_div_of_nonneg_left (sq_nonneg s) hpos_prod h2
      refine hdiv_le.trans_eq ?_
      rw [hs_sq]
      field_simp [hR_pos.ne', (show 1 + R ≠ 0 by linarith)]
      ring
    have hrem_ub : ‖1 - u‖ ^ (n + 1) / R ≤ s ^ 2 * ((404 : ℝ) / 1000) ^ 22 / ((915 : ℝ) / 1000) := by
      exact div_le_div₀ (by positivity) hpow_le (by norm_num) hR_lb
    have hnum_cert : ((499 : ℝ) / 1000) ≤ 1 / 2 - ((404 : ℝ) / 1000) ^ 22 / ((915 : ℝ) / 1000) := by
      norm_num
    have hcomb : 1 + ((499 : ℝ) / 1000) * s ^ 2 ≤ (1 - ‖1 - u‖ ^ (n + 1)) / R := by
      have hdiff : (1 - ‖1 - u‖ ^ (n + 1)) / R - 1 = (1 - R) / R - ‖1 - u‖ ^ (n + 1) / R := by
        field_simp [hR_pos.ne']
        ring
      have hmul_s : ((499 : ℝ) / 1000) * s ^ 2 ≤
          s ^ 2 / 2 - s ^ 2 * ((404 : ℝ) / 1000) ^ 22 / ((915 : ℝ) / 1000) := by
        nlinarith [sq_nonneg s]
      linarith
    exact hcomb.trans hVnorm
  have hIk_norm : ∀ k : ℕ, ‖I_k k‖ = ((n + 1 : ℕ) : ℝ) *
      ‖intervalIntegral (fun t : ℝ => (t : ℂ) ^ k * (1 - (t : ℂ) * u) ^ (n - k)) 0 1 volume‖ := by
    intro k
    dsimp only [I_k]
    rw [norm_mul, Complex.norm_natCast]
  have herr_k2 : ‖elemSymmC n δ 2‖ * ‖I_k 2‖ ≤ ((101 : ℝ) / 1000) * s ^ 2 := by
    have he2 : ‖elemSymmC n δ 2‖ ≤ ((n : ℝ) / 2) * s ^ 2 := by
      have h2 := congrArg norm (elemSymmC_two_of_sum_zero n δ hsum_δ)
      rw [norm_mul, Complex.norm_ofNat, norm_neg] at h2
      have htri : ‖Finset.sum Finset.univ (fun j : Fin n => (δ j) ^ 2)‖ ≤ σ2 := by
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [norm_pow]
      linarith
    have hI2 := I_k_twopiece_bound n 2 (by omega) u hR_lb hR_re
    rw [← hIk_norm 2] at hI2
    have hpiece1 : ((n : ℝ) / 2) * (1 / (((77 : ℝ) / 100) ^ 3 * (Nat.choose n 2 : ℝ))) ≤
        1 / (22 * ((77 : ℝ) / 100) ^ 3) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hch2 : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
        have h := Nat.choose_two_right n
        have hmul : 2 * Nat.choose n 2 = n * (n - 1) := by
          rw [h]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
        have hmul_r : 2 * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast hmul
        linarith
      rw [hch2]
      have hcancel : ((n : ℝ) / 2) * (1 / (((77 : ℝ) / 100) ^ 3 * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2))) =
          1 / (((n - 1 : ℕ) : ℝ) * ((77 : ℝ) / 100) ^ 3) := by
        field_simp [hn_pos.ne', hn1_pos.ne']
      rw [hcancel]
      have h22 : (22 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 22 ≤ n - 1)
      gcongr
    have hpiece2 : ((n : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 2)) ≤
        (23 * 24 / 2 : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 21 := by
      have ht := tail_mono_24 n 2 hn (by omega) (by omega)
      have hrpow2 : ∀ x : ℝ, 0 ≤ x → x ^ ((2 : ℕ) / 2 : ℝ) = x := by
        intro x _
        simp
      rw [hrpow2 (n : ℝ) (Nat.cast_nonneg n), hrpow2 23 (by norm_num)] at ht
      have ht' : (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((577 : ℝ) / 1000) ^ (n - 2) ≤
          23 * 24 * ((577 : ℝ) / 1000) ^ 21 := by
        simpa using ht
      linarith
    have hcert2 : 1 / (22 * ((77 : ℝ) / 100) ^ 3) +
        (23 * 24 / 2 : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 21 ≤ (101 : ℝ) / 1000 := by
      norm_num
    calc ‖elemSymmC n δ 2‖ * ‖I_k 2‖
        ≤ (((n : ℝ) / 2) * s ^ 2) *
            (1 / (((77 : ℝ) / 100) ^ 3 * (Nat.choose n 2 : ℝ)) +
              ((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 2)) := by
          gcongr
      _ = (((n : ℝ) / 2) * (1 / (((77 : ℝ) / 100) ^ 3 * (Nat.choose n 2 : ℝ))) +
            ((n : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 2))) * s ^ 2 := by
          ring
      _ ≤ (1 / (22 * ((77 : ℝ) / 100) ^ 3) +
            (23 * 24 / 2 : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 21) * s ^ 2 := by
          gcongr
      _ ≤ ((101 : ℝ) / 1000) * s ^ 2 := mul_le_mul_of_nonneg_right hcert2 (sq_nonneg s)
  have he_pc : ∀ k : ℕ, 3 ≤ k → k ≤ 14 →
      ‖elemSymmC n δ k‖ ≤ (Real.exp 1 / (k : ℝ)) ^ ((k : ℝ) / 2) *
        (n : ℝ) ^ ((k : ℝ) / 2) * ((404 : ℝ) / 1000) ^ (k - 2) * s ^ 2 := by
    intro k hk3 hk14
    have hpc := conjunct2 n k δ (by omega) (by omega) hsum_δ
    dsimp only at hpc
    change ‖elemSymmC n δ k‖ ≤ (Real.exp 1 * σ2 / (k : ℝ)) ^ ((k : ℝ) / 2) at hpc
    have h1 : (Real.exp 1 * σ2 / (k : ℝ)) ^ ((k : ℝ) / 2) ≤
        (Real.exp 1 * ((n : ℝ) * s ^ 2) / (k : ℝ)) ^ ((k : ℝ) / 2) := by
      gcongr
    have h2 : (Real.exp 1 * ((n : ℝ) * s ^ 2) / (k : ℝ)) ^ ((k : ℝ) / 2) =
        (Real.exp 1 / (k : ℝ)) ^ ((k : ℝ) / 2) * (n : ℝ) ^ ((k : ℝ) / 2) * s ^ k := by
      have hek_nonneg : 0 ≤ Real.exp 1 / (k : ℝ) := by positivity
      have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
      have hs2_pow : (s ^ 2) ^ ((k : ℝ) / 2) = s ^ k := by
        calc (s ^ 2) ^ ((k : ℝ) / 2) = (s ^ (2 : ℝ)) ^ ((k : ℝ) / 2) := by rw [Real.rpow_two]
          _ = s ^ ((2 : ℝ) * ((k : ℝ) / 2)) := (Real.rpow_mul hs_pos.le 2 _).symm
          _ = s ^ (k : ℝ) := by congr 1; ring
          _ = s ^ k := Real.rpow_natCast s k
      calc (Real.exp 1 * ((n : ℝ) * s ^ 2) / (k : ℝ)) ^ ((k : ℝ) / 2)
          = ((Real.exp 1 / (k : ℝ)) * (n : ℝ) * s ^ 2) ^ ((k : ℝ) / 2) := by ring_nf
        _ = ((Real.exp 1 / (k : ℝ)) * (n : ℝ)) ^ ((k : ℝ) / 2) * (s ^ 2) ^ ((k : ℝ) / 2) :=
            Real.mul_rpow (mul_nonneg hek_nonneg hn_nonneg) (sq_nonneg s)
        _ = (Real.exp 1 / (k : ℝ)) ^ ((k : ℝ) / 2) * (n : ℝ) ^ ((k : ℝ) / 2) * s ^ k := by
            rw [Real.mul_rpow hek_nonneg hn_nonneg, hs2_pow]
    have hsk : s ^ k ≤ ((404 : ℝ) / 1000) ^ (k - 2) * s ^ 2 := by
      have hk_eq : k = (k - 2) + 2 := by omega
      conv_lhs => rw [hk_eq, pow_add]
      have hpow : s ^ (k - 2) ≤ ((404 : ℝ) / 1000) ^ (k - 2) :=
        pow_le_pow_left₀ hs_pos.le hs_ub (k - 2)
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg s)
    calc ‖elemSymmC n δ k‖
        ≤ (Real.exp 1 / (k : ℝ)) ^ ((k : ℝ) / 2) * (n : ℝ) ^ ((k : ℝ) / 2) * s ^ k := by
          refine hpc.trans (h1.trans ?_)
          rw [h2]
      _ ≤ ((Real.exp 1 / (k : ℝ)) ^ ((k : ℝ) / 2) * (n : ℝ) ^ ((k : ℝ) / 2)) *
            (((404 : ℝ) / 1000) ^ (k - 2) * s ^ 2) :=
          mul_le_mul_of_nonneg_left hsk (by positivity)
      _ = (Real.exp 1 / (k : ℝ)) ^ ((k : ℝ) / 2) * (n : ℝ) ^ ((k : ℝ) / 2) *
            ((404 : ℝ) / 1000) ^ (k - 2) * s ^ 2 := by ring
  have herr_k3 : ‖elemSymmC n δ 3‖ * ‖I_k 3‖ ≤ ((70 : ℝ) / 1000) * s ^ 2 := by
    have he3 : ‖elemSymmC n δ 3‖ ≤ (Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) *
        (n : ℝ) ^ ((3 : ℝ) / 2) * ((404 : ℝ) / 1000) ^ (3 - 2) * s ^ 2 := by
      simpa using he_pc 3 (by omega) (by omega)
    have hI3 := I_k_twopiece_bound n 3 (by omega) u hR_lb hR_re
    rw [← hIk_norm 3] at hI3
    have hpc3 := pcBound_spec 3 (by omega) (by omega)
    have hpc3' : (Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) * (23 : ℝ) ^ ((3 : ℝ) / 2) ≤ 96 := by
      have heq : (Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) * (23 : ℝ) ^ ((3 : ℝ) / 2) =
          (Real.exp 1 * 23 / ((3 : ℕ) : ℝ)) ^ (((3 : ℕ) : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        norm_num; ring
      rw [heq]
      simpa [pcBound] using hpc3
    have hch3 : (n : ℝ) ^ ((3 : ℝ) / 2) / (Nat.choose n 3 : ℝ) ≤
        (23 : ℝ) ^ ((3 : ℝ) / 2) / (Nat.choose 23 3 : ℝ) := by
      simpa using choose_ratio_mono n 3 hn (by omega) (by omega)
    have ht3 : (n : ℝ) ^ ((3 : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) * ((577 : ℝ) / 1000) ^ (n - 3) ≤
        (23 : ℝ) ^ ((3 : ℝ) / 2) * 24 * ((577 : ℝ) / 1000) ^ 20 := by
      simpa using tail_mono_24 n 3 hn (by omega) (by omega)
    have h23_3 : Nat.choose 23 3 = 1771 := choose_23_values.1
    have hcert3 : (96 : ℝ) * ((404 : ℝ) / 1000) / (((77 : ℝ) / 100) ^ 4 * (Nat.choose 23 3 : ℝ)) +
        (96 : ℝ) * ((404 : ℝ) / 1000) * 24 * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 20 ≤
        (70 : ℝ) / 1000 := by
      rw [h23_3]
      norm_num
    have hcomb3 : (Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
          ((404 : ℝ) / 1000) ^ (3 - 2) *
          (1 / (((77 : ℝ) / 100) ^ 4 * (Nat.choose n 3 : ℝ)) +
            ((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 3)) ≤
        (96 : ℝ) * ((404 : ℝ) / 1000) / (((77 : ℝ) / 100) ^ 4 * (Nat.choose 23 3 : ℝ)) +
          (96 : ℝ) * ((404 : ℝ) / 1000) * 24 * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 20 := by
      have hp1 : (Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
            ((404 : ℝ) / 1000) ^ 1 * (1 / (((77 : ℝ) / 100) ^ 4 * (Nat.choose n 3 : ℝ))) ≤
          (96 : ℝ) * ((404 : ℝ) / 1000) / (((77 : ℝ) / 100) ^ 4 * (Nat.choose 23 3 : ℝ)) := by
        calc (Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
              ((404 : ℝ) / 1000) ^ 1 * (1 / (((77 : ℝ) / 100) ^ 4 * (Nat.choose n 3 : ℝ)))
            = (Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) *
                ((n : ℝ) ^ ((3 : ℝ) / 2) / (Nat.choose n 3 : ℝ)) *
                ((404 : ℝ) / 1000) / ((77 : ℝ) / 100) ^ 4 := by ring
          _ ≤ (Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) *
                ((23 : ℝ) ^ ((3 : ℝ) / 2) / (Nat.choose 23 3 : ℝ)) *
                ((404 : ℝ) / 1000) / ((77 : ℝ) / 100) ^ 4 := by gcongr
          _ = ((Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) * (23 : ℝ) ^ ((3 : ℝ) / 2)) *
                ((404 : ℝ) / 1000) / (((77 : ℝ) / 100) ^ 4 * (Nat.choose 23 3 : ℝ)) := by ring
          _ ≤ (96 : ℝ) * ((404 : ℝ) / 1000) / (((77 : ℝ) / 100) ^ 4 * (Nat.choose 23 3 : ℝ)) := by
              gcongr
      have hp2 : (Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
            ((404 : ℝ) / 1000) ^ 1 *
            (((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 3)) ≤
          (96 : ℝ) * ((404 : ℝ) / 1000) * 24 * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 20 := by
        calc (Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
              ((404 : ℝ) / 1000) ^ 1 *
              (((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 3))
            = (Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) *
                ((n : ℝ) ^ ((3 : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) * ((577 : ℝ) / 1000) ^ (n - 3)) *
                ((404 : ℝ) / 1000) * ((45 : ℝ) / 100) := by ring
          _ ≤ (Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) *
                ((23 : ℝ) ^ ((3 : ℝ) / 2) * 24 * ((577 : ℝ) / 1000) ^ 20) *
                ((404 : ℝ) / 1000) * ((45 : ℝ) / 100) := by gcongr
          _ = ((Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) * (23 : ℝ) ^ ((3 : ℝ) / 2)) *
                ((404 : ℝ) / 1000) * 24 * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 20 := by ring
          _ ≤ (96 : ℝ) * ((404 : ℝ) / 1000) * 24 * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 20 := by
              gcongr
      rw [mul_add]
      exact add_le_add hp1 hp2
    calc ‖elemSymmC n δ 3‖ * ‖I_k 3‖
        ≤ ((Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
              ((404 : ℝ) / 1000) ^ (3 - 2) * s ^ 2) *
            (1 / (((77 : ℝ) / 100) ^ 4 * (Nat.choose n 3 : ℝ)) +
              ((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 3)) := by
          gcongr
      _ = ((Real.exp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
            ((404 : ℝ) / 1000) ^ (3 - 2) *
            (1 / (((77 : ℝ) / 100) ^ 4 * (Nat.choose n 3 : ℝ)) +
              ((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 3))) * s ^ 2 := by
          ring
      _ ≤ ((70 : ℝ) / 1000) * s ^ 2 :=
          mul_le_mul_of_nonneg_right (hcomb3.trans hcert3) (sq_nonneg s)
  have herr_k4 : ‖elemSymmC n δ 4‖ * ‖I_k 4‖ ≤ ((30 : ℝ) / 1000) * s ^ 2 := by
    have he4 : ‖elemSymmC n δ 4‖ ≤ (Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) *
        (n : ℝ) ^ ((4 : ℝ) / 2) * ((404 : ℝ) / 1000) ^ (4 - 2) * s ^ 2 := by
      simpa using he_pc 4 (by omega) (by omega)
    have hI4 := I_k_twopiece_bound n 4 (by omega) u hR_lb hR_re
    rw [← hIk_norm 4] at hI4
    have hpc4 := pcBound_spec 4 (by omega) (by omega)
    have hpc4' : (Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) * (23 : ℝ) ^ ((4 : ℝ) / 2) ≤ 245 := by
      have heq : (Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) * (23 : ℝ) ^ ((4 : ℝ) / 2) =
          (Real.exp 1 * 23 / ((4 : ℕ) : ℝ)) ^ (((4 : ℕ) : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        norm_num; ring
      rw [heq]
      simpa [pcBound] using hpc4
    have hch4 : (n : ℝ) ^ ((4 : ℝ) / 2) / (Nat.choose n 4 : ℝ) ≤
        (23 : ℝ) ^ ((4 : ℝ) / 2) / (Nat.choose 23 4 : ℝ) := by
      simpa using choose_ratio_mono n 4 hn (by omega) (by omega)
    have ht4 : (n : ℝ) ^ ((4 : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) * ((577 : ℝ) / 1000) ^ (n - 4) ≤
        (23 : ℝ) ^ ((4 : ℝ) / 2) * 24 * ((577 : ℝ) / 1000) ^ 19 := by
      simpa using tail_mono_24 n 4 hn (by omega) (by omega)
    have h23_4 : Nat.choose 23 4 = 8855 := choose_23_values.2.1
    have hcert4 : (245 : ℝ) * ((404 : ℝ) / 1000) ^ 2 / (((77 : ℝ) / 100) ^ 5 * (Nat.choose 23 4 : ℝ)) +
        (245 : ℝ) * ((404 : ℝ) / 1000) ^ 2 * 24 * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 19 ≤
        (30 : ℝ) / 1000 := by
      rw [h23_4]
      norm_num
    have hcomb4 : (Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) * (n : ℝ) ^ ((4 : ℝ) / 2) *
          ((404 : ℝ) / 1000) ^ (4 - 2) *
          (1 / (((77 : ℝ) / 100) ^ 5 * (Nat.choose n 4 : ℝ)) +
            ((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 4)) ≤
        (245 : ℝ) * ((404 : ℝ) / 1000) ^ 2 / (((77 : ℝ) / 100) ^ 5 * (Nat.choose 23 4 : ℝ)) +
          (245 : ℝ) * ((404 : ℝ) / 1000) ^ 2 * 24 * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 19 := by
      have hp1 : (Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) * (n : ℝ) ^ ((4 : ℝ) / 2) *
            ((404 : ℝ) / 1000) ^ 2 * (1 / (((77 : ℝ) / 100) ^ 5 * (Nat.choose n 4 : ℝ))) ≤
          (245 : ℝ) * ((404 : ℝ) / 1000) ^ 2 / (((77 : ℝ) / 100) ^ 5 * (Nat.choose 23 4 : ℝ)) := by
        calc (Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) * (n : ℝ) ^ ((4 : ℝ) / 2) *
              ((404 : ℝ) / 1000) ^ 2 * (1 / (((77 : ℝ) / 100) ^ 5 * (Nat.choose n 4 : ℝ)))
            = (Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) *
                ((n : ℝ) ^ ((4 : ℝ) / 2) / (Nat.choose n 4 : ℝ)) *
                ((404 : ℝ) / 1000) ^ 2 / ((77 : ℝ) / 100) ^ 5 := by ring
          _ ≤ (Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) *
                ((23 : ℝ) ^ ((4 : ℝ) / 2) / (Nat.choose 23 4 : ℝ)) *
                ((404 : ℝ) / 1000) ^ 2 / ((77 : ℝ) / 100) ^ 5 := by gcongr
          _ = ((Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) * (23 : ℝ) ^ ((4 : ℝ) / 2)) *
                ((404 : ℝ) / 1000) ^ 2 / (((77 : ℝ) / 100) ^ 5 * (Nat.choose 23 4 : ℝ)) := by ring
          _ ≤ (245 : ℝ) * ((404 : ℝ) / 1000) ^ 2 / (((77 : ℝ) / 100) ^ 5 * (Nat.choose 23 4 : ℝ)) := by
              gcongr
      have hp2 : (Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) * (n : ℝ) ^ ((4 : ℝ) / 2) *
            ((404 : ℝ) / 1000) ^ 2 *
            (((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 4)) ≤
          (245 : ℝ) * ((404 : ℝ) / 1000) ^ 2 * 24 * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 19 := by
        calc (Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) * (n : ℝ) ^ ((4 : ℝ) / 2) *
              ((404 : ℝ) / 1000) ^ 2 *
              (((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 4))
            = (Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) *
                ((n : ℝ) ^ ((4 : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) * ((577 : ℝ) / 1000) ^ (n - 4)) *
                ((404 : ℝ) / 1000) ^ 2 * ((45 : ℝ) / 100) := by ring
          _ ≤ (Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) *
                ((23 : ℝ) ^ ((4 : ℝ) / 2) * 24 * ((577 : ℝ) / 1000) ^ 19) *
                ((404 : ℝ) / 1000) ^ 2 * ((45 : ℝ) / 100) := by gcongr
          _ = ((Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) * (23 : ℝ) ^ ((4 : ℝ) / 2)) *
                ((404 : ℝ) / 1000) ^ 2 * 24 * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 19 := by ring
          _ ≤ (245 : ℝ) * ((404 : ℝ) / 1000) ^ 2 * 24 * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ 19 := by
              gcongr
      rw [mul_add]
      exact add_le_add hp1 hp2
    calc ‖elemSymmC n δ 4‖ * ‖I_k 4‖
        ≤ ((Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) * (n : ℝ) ^ ((4 : ℝ) / 2) *
              ((404 : ℝ) / 1000) ^ (4 - 2) * s ^ 2) *
            (1 / (((77 : ℝ) / 100) ^ 5 * (Nat.choose n 4 : ℝ)) +
              ((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 4)) := by
          gcongr
      _ = ((Real.exp 1 / (4 : ℝ)) ^ ((4 : ℝ) / 2) * (n : ℝ) ^ ((4 : ℝ) / 2) *
            ((404 : ℝ) / 1000) ^ (4 - 2) *
            (1 / (((77 : ℝ) / 100) ^ 5 * (Nat.choose n 4 : ℝ)) +
              ((n + 1 : ℕ) : ℝ) * ((45 : ℝ) / 100) * ((577 : ℝ) / 1000) ^ (n - 4))) * s ^ 2 := by
          ring
      _ ≤ ((30 : ℝ) / 1000) * s ^ 2 :=
          mul_le_mul_of_nonneg_right (hcomb4.trans hcert4) (sq_nonneg s)
  have herr_mid : ∀ k ∈ Finset.Icc 5 14, ‖elemSymmC n δ k‖ * ‖I_k k‖ ≤ pcCap k * s ^ 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hek := he_pc k (by omega) hk.2
    have hIk := I_k_global_bound n k (by omega) u hR_lb hR_re
    rw [← hIk_norm k] at hIk
    have hpck := pcBound_spec k (by omega) hk.2
    have hchk := choose_ratio_mono n k hn (by omega) hk.2
    have hpck' : (Real.exp 1 / (k : ℝ)) ^ ((k : ℝ) / 2) * (23 : ℝ) ^ ((k : ℝ) / 2) ≤ pcBound k := by
      have heq : (Real.exp 1 / (k : ℝ)) ^ ((k : ℝ) / 2) * (23 : ℝ) ^ ((k : ℝ) / 2) =
          (Real.exp 1 * 23 / (k : ℝ)) ^ ((k : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        ring
      rw [heq]
      exact hpck
    have hcap := pcCap_bound k hk.1 hk.2
    calc ‖elemSymmC n δ k‖ * ‖I_k k‖
        ≤ ((Real.exp 1 / (k : ℝ)) ^ ((k : ℝ) / 2) * (n : ℝ) ^ ((k : ℝ) / 2) *
              ((404 : ℝ) / 1000) ^ (k - 2) * s ^ 2) *
            (1 / (((596 : ℝ) / 1000) ^ (k + 1) * (Nat.choose n k : ℝ))) := by
          gcongr
      _ = ((Real.exp 1 / (k : ℝ)) ^ ((k : ℝ) / 2) *
            ((n : ℝ) ^ ((k : ℝ) / 2) / (Nat.choose n k : ℝ)) *
            ((404 : ℝ) / 1000) ^ (k - 2) / ((596 : ℝ) / 1000) ^ (k + 1)) * s ^ 2 := by ring
      _ ≤ ((Real.exp 1 / (k : ℝ)) ^ ((k : ℝ) / 2) *
            ((23 : ℝ) ^ ((k : ℝ) / 2) / (Nat.choose 23 k : ℝ)) *
            ((404 : ℝ) / 1000) ^ (k - 2) / ((596 : ℝ) / 1000) ^ (k + 1)) * s ^ 2 := by gcongr
      _ = (((Real.exp 1 / (k : ℝ)) ^ ((k : ℝ) / 2) * (23 : ℝ) ^ ((k : ℝ) / 2)) *
            ((404 : ℝ) / 1000) ^ (k - 2) /
            (((596 : ℝ) / 1000) ^ (k + 1) * (Nat.choose 23 k : ℝ))) * s ^ 2 := by ring
      _ ≤ (pcBound k * ((404 : ℝ) / 1000) ^ (k - 2) /
            (((596 : ℝ) / 1000) ^ (k + 1) * (Nat.choose 23 k : ℝ))) * s ^ 2 := by gcongr
      _ ≤ pcCap k * s ^ 2 := mul_le_mul_of_nonneg_right hcap (sq_nonneg s)
  have herr_tail_sum :
      Finset.sum (Finset.Icc 15 n) (fun k => ‖elemSymmC n δ k‖ * ‖I_k k‖) ≤
        ((94 : ℝ) / 1000) * s ^ 2 := by
    have hterm : ∀ k ∈ Finset.Icc 15 n,
        ‖elemSymmC n δ k‖ * ‖I_k k‖ ≤
          (s ^ 2 / (((404 : ℝ) / 1000) ^ 2 * ((596 : ℝ) / 1000))) * ((404 : ℝ) / 596) ^ k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hmac := maclaurin_delta_bound n k (by omega) (by omega) hk.2 δ hs_pos.le hσ2_le
      have hIk := I_k_global_bound n k hk.2 u hR_lb hR_re
      rw [← hIk_norm k] at hIk
      have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hk.2
      have h1 : ‖elemSymmC n δ k‖ * ‖I_k k‖ ≤
          ((Nat.choose n k : ℝ) * s ^ k) *
            (1 / (((596 : ℝ) / 1000) ^ (k + 1) * (Nat.choose n k : ℝ))) := by
        gcongr
      have h2 : ((Nat.choose n k : ℝ) * s ^ k) *
            (1 / (((596 : ℝ) / 1000) ^ (k + 1) * (Nat.choose n k : ℝ))) =
          s ^ k / ((596 : ℝ) / 1000) ^ (k + 1) := by
        field_simp [hch_pos.ne']
      have h3 : s ^ k ≤ ((404 : ℝ) / 1000) ^ (k - 2) * s ^ 2 := by
        have hk_eq : k = (k - 2) + 2 := by omega
        conv_lhs => rw [hk_eq, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs_pos.le hs_ub (k - 2)) (sq_nonneg s)
      have h4 : (((404 : ℝ) / 1000) ^ (k - 2) * s ^ 2) / ((596 : ℝ) / 1000) ^ (k + 1) =
          (s ^ 2 / (((404 : ℝ) / 1000) ^ 2 * ((596 : ℝ) / 1000))) * ((404 : ℝ) / 596) ^ k := by
        have hpow_num : ((404 : ℝ) / 1000) ^ k =
            ((404 : ℝ) / 1000) ^ (k - 2) * ((404 : ℝ) / 1000) ^ 2 := by
          rw [← pow_add]
          congr 1
          omega
        have hpow_den : ((596 : ℝ) / 1000) ^ (k + 1) =
            ((596 : ℝ) / 1000) ^ k * ((596 : ℝ) / 1000) := pow_succ _ k
        have hdiv_pow : ((404 : ℝ) / 596) ^ k =
            ((404 : ℝ) / 1000) ^ k / ((596 : ℝ) / 1000) ^ k := by
          rw [← div_pow]
          congr 1
          norm_num
        rw [hdiv_pow, hpow_num, hpow_den]
        ring
      refine h1.trans (h2 ▸ ?_)
      rw [← h4]
      exact div_le_div_of_nonneg_right h3 (by positivity)
    have hsum1 : Finset.sum (Finset.Icc 15 n) (fun k => ‖elemSymmC n δ k‖ * ‖I_k k‖) ≤
        (s ^ 2 / (((404 : ℝ) / 1000) ^ 2 * ((596 : ℝ) / 1000))) *
          Finset.sum (Finset.Icc 15 n) (fun k => ((404 : ℝ) / 596) ^ k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hgeom : Finset.sum (Finset.Icc 15 n) (fun k => ((404 : ℝ) / 596) ^ k) ≤
        ((404 : ℝ) / 596) ^ 15 / (1 - (404 : ℝ) / 596) := by
      rw [show Finset.Icc 15 n = Finset.Ico 15 (n + 1) by ext k; simp]
      have hIco := geom_sum_Ico_mul_neg ((404 : ℝ) / 596) (show 15 ≤ n + 1 by omega)
      have hpos : (0 : ℝ) < 1 - (404 : ℝ) / 596 := by norm_num
      have hpow_nonneg : 0 ≤ ((404 : ℝ) / 596) ^ (n + 1) := by positivity
      have hle : Finset.sum (Finset.Ico 15 (n + 1)) (fun k => ((404 : ℝ) / 596) ^ k) *
          (1 - (404 : ℝ) / 596) ≤ ((404 : ℝ) / 596) ^ 15 := by
        linarith
      exact (le_div_iff₀ hpos).mpr hle
    have hcert_tail : ((404 : ℝ) / 596) ^ 15 /
        ((((404 : ℝ) / 1000) ^ 2 * ((596 : ℝ) / 1000)) * (1 - (404 : ℝ) / 596)) ≤ (94 : ℝ) / 1000 := by
      norm_num
    calc Finset.sum (Finset.Icc 15 n) (fun k => ‖elemSymmC n δ k‖ * ‖I_k k‖)
        ≤ (s ^ 2 / (((404 : ℝ) / 1000) ^ 2 * ((596 : ℝ) / 1000))) *
            Finset.sum (Finset.Icc 15 n) (fun k => ((404 : ℝ) / 596) ^ k) := hsum1
      _ ≤ (s ^ 2 / (((404 : ℝ) / 1000) ^ 2 * ((596 : ℝ) / 1000))) *
            (((404 : ℝ) / 596) ^ 15 / (1 - (404 : ℝ) / 596)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (((404 : ℝ) / 596) ^ 15 /
            ((((404 : ℝ) / 1000) ^ 2 * ((596 : ℝ) / 1000)) * (1 - (404 : ℝ) / 596))) * s ^ 2 := by
          ring
      _ ≤ ((94 : ℝ) / 1000) * s ^ 2 := mul_le_mul_of_nonneg_right hcert_tail (sq_nonneg s)
  have herr_total : Finset.sum (Finset.Icc 2 n) (fun k => ‖elemSymmC n δ k‖ * ‖I_k k‖) ≤
      ((355 : ℝ) / 1000) * s ^ 2 := by
    have hIcc_split : Finset.Icc 2 n =
        insert 2 (insert 3 (insert 4 (Finset.Icc 5 14 ∪ Finset.Icc 15 n))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 5 14) (Finset.Icc 15 n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hIcc_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_union hdisj]
    have hmid_sum : Finset.sum (Finset.Icc 5 14) (fun k => ‖elemSymmC n δ k‖ * ‖I_k k‖) ≤
        ((60 : ℝ) / 1000) * s ^ 2 := by
      have h1 : Finset.sum (Finset.Icc 5 14) (fun k => ‖elemSymmC n δ k‖ * ‖I_k k‖) ≤
          Finset.sum (Finset.Icc 5 14) (fun k => pcCap k * s ^ 2) :=
        Finset.sum_le_sum herr_mid
      have h2 : Finset.sum (Finset.Icc 5 14) (fun k => pcCap k * s ^ 2) =
          Finset.sum (Finset.Icc 5 14) pcCap * s ^ 2 := (Finset.sum_mul _ _ _).symm
      have h3 : Finset.sum (Finset.Icc 5 14) pcCap = (60 : ℝ) / 1000 := by
        have hIcc14 : Finset.Icc 5 14 = {5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
        rw [hIcc14]
        simp [pcCap]
        norm_num
      rw [h2, h3] at h1
      exact h1
    linarith
  have hnorm_tri : ‖V_main‖ - Finset.sum (Finset.Icc 2 n) (fun k => ‖elemSymmC n δ k‖ * ‖I_k k‖) ≤
      ‖V‖ := by
    have herr_norm : ‖Finset.sum (Finset.Icc 2 n) (fun k => ((-1 : ℂ) ^ k * elemSymmC n δ k) * I_k k)‖ ≤
        Finset.sum (Finset.Icc 2 n) (fun k => ‖elemSymmC n δ k‖ * ‖I_k k‖) := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum (fun k _ => ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hrev : ‖V_main‖ - ‖Finset.sum (Finset.Icc 2 n) (fun k => ((-1 : ℂ) ^ k * elemSymmC n δ k) * I_k k)‖ ≤
        ‖V‖ := by
      rw [hdecomp]
      have h1 := norm_sub_norm_le V_main
        (-(Finset.sum (Finset.Icc 2 n) (fun k => ((-1 : ℂ) ^ k * elemSymmC n δ k) * I_k k)))
      simpa [norm_neg, sub_neg_eq_add] using h1
    linarith
  have hV_gt : 1 < ‖V‖ := by
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    linarith
  have hV_norm_eq : ‖V‖ = ((n + 1 : ℕ) : ℝ) *
      ‖intervalIntegral (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * z j))
        0 1 volume‖ := by
    dsimp only [V]
    rw [norm_mul, Complex.norm_natCast]
  rwa [hV_norm_eq] at hV_gt

end Conjunct4

section Conjunct5

private lemma poly_eval_one_eq_integral (n : ℕ) (ζ : Fin n → ℂ) :
    let P' : Polynomial ℂ :=
      Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X);
    let P : Polynomial ℂ :=
      Finset.sum (Finset.range (n + 1)) (fun m =>
        Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1));
    P.eval 1 = intervalIntegral
      (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * (ζ j)⁻¹))
      0 1 volume := by
  intro P' P
  have hdeg : P'.natDegree ≤ n := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc Finset.sum Finset.univ (fun j : Fin n =>
          ((1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X).natDegree)
        ≤ Finset.sum Finset.univ (fun _ : Fin n => 1) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          exact (Polynomial.natDegree_sub_le _ _).trans (by
            simpa using (Polynomial.natDegree_C_mul_X_pow_le (ζ j)⁻¹ 1))
      _ = n := by simp
  have hP'sum : P' = Finset.sum (Finset.range (n + 1)) (fun m =>
      Polynomial.C (P'.coeff m) * Polynomial.X ^ m) :=
    Polynomial.as_sum_range_C_mul_X_pow' P' (Nat.lt_succ_of_le hdeg)
  have hPeval : P.eval 1 =
      Finset.sum (Finset.range (n + 1)) (fun m => P'.coeff m / ((m + 1 : ℕ) : ℂ)) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  have hint_pow : ∀ m : ℕ, intervalIntegral (fun t : ℝ => (t : ℂ) ^ m) 0 1 volume =
      1 / ((m + 1 : ℕ) : ℂ) := by
    intro m
    let F : ℝ → ℂ := fun t => (t : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((t : ℂ) ^ m) t := by
      intro t _
      have hpow : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        exact (h1.pow (m + 1)).congr_deriv (by simp)
      have hdiv := hpow.div_const ((m + 1 : ℕ) : ℂ)
      convert hdiv using 1
      have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp [hne]
    have hcont : Continuous (fun t : ℝ => (t : ℂ) ^ m) := Complex.continuous_ofReal.pow m
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    rw [hint]
    simp [F]
  have hfun : (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * (ζ j)⁻¹)) =
      fun t : ℝ => Finset.sum (Finset.range (n + 1)) (fun m => P'.coeff m * (t : ℂ) ^ m) := by
    funext t
    have heval1 : P'.eval (t : ℂ) =
        Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * (ζ j)⁻¹) := by
      simp only [P', Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      refine Finset.prod_congr rfl (fun j _ => by ring)
    rw [← heval1]
    conv_lhs => rw [hP'sum]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [hPeval]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [intervalIntegral.integral_const_mul, hint_pow]
    ring
  · intro m _
    exact ((Complex.continuous_ofReal.pow m).const_mul _).intervalIntegrable 0 1

private lemma conjunct5 :
    ∀ (n : ℕ) (ζ : Fin n → ℂ), 23 ≤ n → (∀ j : Fin n, 1 ≤ ‖ζ j‖) → (∃ j₀ : Fin n, ζ j₀ = 1) →
      let u : ℂ := ((n : ℂ)⁻¹) * Finset.sum Finset.univ (fun j : Fin n => (ζ j)⁻¹);
      let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X);
      let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1));
      u ≠ 0 → 1 ≤ (u⁻¹).re → ‖u⁻¹‖ ≤ (1000 : ℝ) / 915 → 1 ≤ ((n + 1 : ℕ) : ℝ) * ‖P.eval 1‖ := by
  intro n ζ hn hζ _ u P' P hu_ne hu_inv_re hu_inv_norm
  let z : Fin n → ℂ := fun j => (ζ j)⁻¹
  have hz : ∀ j : Fin n, ‖z j‖ ≤ 1 := by
    intro j
    dsimp only [z]
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hζ j)
  have hR_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hR_lb : (915 : ℝ) / 1000 ≤ ‖u‖ := by
    rw [norm_inv] at hu_inv_norm
    have h := inv_anti₀ (by positivity) hu_inv_norm
    simpa [inv_inv] using h
  have hR_le_one : ‖u‖ ≤ 1 := by
    dsimp only [u]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsum_le : ‖Finset.sum Finset.univ z‖ ≤ (n : ℝ) := by
      calc ‖Finset.sum Finset.univ z‖ ≤ Finset.sum Finset.univ (fun j : Fin n => ‖z j‖) :=
            norm_sum_le _ _
        _ ≤ Finset.sum Finset.univ (fun _ : Fin n => (1 : ℝ)) := Finset.sum_le_sum (fun j _ => hz j)
        _ = (n : ℝ) := by simp
    calc (n : ℝ)⁻¹ * ‖Finset.sum Finset.univ z‖ ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  have hR_re : ‖u‖ ^ 2 ≤ u.re := by
    have hinv_re : (u⁻¹).re = u.re / ‖u‖ ^ 2 := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hinv_re] at hu_inv_re
    have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hR_pos
    simpa using (le_div_iff₀ hsq_pos).mp hu_inv_re
  rw [poly_eval_one_eq_integral n ζ]
  rcases lt_or_eq_of_le hR_le_one with hR_lt | hR_eq
  · exact (conjunct4 n z hn hz hR_lb hR_lt hR_re).le
  · have hu_re_eq : u.re = 1 := by
      have h1 : u.re ≤ ‖u‖ := Complex.re_le_norm u
      rw [hR_eq] at hR_re h1
      linarith
    have hsum_re : Finset.sum Finset.univ (fun j : Fin n => 1 - (z j).re) = 0 := by
      have hu_re_sum : u.re = (n : ℝ)⁻¹ * Finset.sum Finset.univ (fun j : Fin n => (z j).re) := by
        dsimp only [u]
        have hcast : ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hsum_z_re : Finset.sum Finset.univ (fun j : Fin n => (z j).re) = (n : ℝ) := by
        rw [hu_re_eq] at hu_re_sum
        calc Finset.sum Finset.univ (fun j : Fin n => (z j).re)
            = (n : ℝ) * ((n : ℝ)⁻¹ * Finset.sum Finset.univ (fun j : Fin n => (z j).re)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
          _ = (n : ℝ) * 1 := by rw [← hu_re_sum]
          _ = (n : ℝ) := mul_one _
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum_z_re, sub_self]
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ 1 - (z j).re := by
      intro j _
      linarith [Complex.re_le_norm (z j), hz j]
    have hj_re : ∀ j : Fin n, (z j).re = 1 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_re
      intro j
      linarith [h0 j (Finset.mem_univ j)]
    have hj_one : ∀ j : Fin n, z j = 1 := by
      intro j
      have him_sq : (z j).im ^ 2 = 0 := by
        have hnorm_sq : (z j).re ^ 2 + (z j).im ^ 2 = ‖z j‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
        have hle1 : ‖z j‖ ^ 2 ≤ 1 := by nlinarith [hz j, norm_nonneg (z j)]
        have hre1 := hj_re j
        nlinarith
      have him0 : (z j).im = 0 := sq_eq_zero_iff.mp him_sq
      exact Complex.ext (hj_re j) him0
    have hfun : (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * z j)) =
        fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ n := by
      funext t
      have hprod : Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * z j) =
          Finset.prod Finset.univ (fun _ : Fin n => ((1 - t : ℝ) : ℂ)) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [hj_one j, mul_one]
        push_cast
        ring
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hfun]
    have hcast_fn : (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ n) =
        fun t : ℝ => (((1 - t) ^ n : ℝ) : ℂ) := by
      funext t
      push_cast
      rfl
    rw [hcast_fn, intervalIntegral.integral_ofReal, integral_one_sub_pow_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_one_div_cancel hn1_ne]

end Conjunct5

end Conjectures.Goldbach.DualsmaleCenteredFactorAndLens_aux

theorem Conjectures.Goldbach.DualsmaleCenteredFactorAndLens : ((∀ (n : ℕ) (x : Fin n → ℝ), 2 ≤ n → (∀ j : Fin n, 0 ≤ x j) → let E : ℕ → ℝ := fun k => (Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k) (fun S => Finset.prod S (fun j => x j))) / (Nat.choose n k : ℝ); (∀ k : ℕ, 1 ≤ k → k < n → E (k - 1) * E (k + 1) ≤ E k ^ 2) ∧ (∀ k : ℕ, 1 ≤ k → k ≤ n → E k ≤ E 1 ^ k)) ∧ (∀ (n k : ℕ) (δ : Fin n → ℂ), 2 ≤ k → k ≤ n → Finset.sum Finset.univ (fun j : Fin n => δ j) = 0 → let σ2 : ℝ := Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2); ‖Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k) (fun S => Finset.prod S (fun j => δ j))‖ ≤ (Real.exp 1 * σ2 / (k : ℝ)) ^ ((k : ℝ) / 2)) ∧ (∀ (n k : ℕ), k ≤ n → ((n + 1 : ℕ) : ℝ) * intervalIntegral (fun t : ℝ => t ^ k * (1 - t) ^ (n - k)) 0 1 MeasureTheory.volume = 1 / (Nat.choose n k : ℝ)) ∧ (∀ (n : ℕ) (z : Fin n → ℂ), 23 ≤ n → (∀ j : Fin n, ‖z j‖ ≤ 1) → let u : ℂ := ((n : ℂ)⁻¹) * Finset.sum Finset.univ (fun j : Fin n => z j); let R : ℝ := ‖u‖; (915 : ℝ) / 1000 ≤ R → R < 1 → R ^ 2 ≤ u.re → 1 < ((n + 1 : ℕ) : ℝ) * ‖intervalIntegral (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - (t : ℂ) * z j)) 0 1 MeasureTheory.volume‖) ∧ (∀ (n : ℕ) (ζ : Fin n → ℂ), 23 ≤ n → (∀ j : Fin n, 1 ≤ ‖ζ j‖) → (∃ j₀ : Fin n, ζ j₀ = 1) → let u : ℂ := ((n : ℂ)⁻¹) * Finset.sum Finset.univ (fun j : Fin n => (ζ j)⁻¹); let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X); let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)); u ≠ 0 → 1 ≤ (u⁻¹).re → ‖u⁻¹‖ ≤ (1000 : ℝ) / 915 → 1 ≤ ((n + 1 : ℕ) : ℝ) * ‖P.eval 1‖)) := by
  exact ⟨Conjectures.Goldbach.DualsmaleCenteredFactorAndLens_aux.conjunct1,
    Conjectures.Goldbach.DualsmaleCenteredFactorAndLens_aux.conjunct2,
    Conjectures.Goldbach.DualsmaleCenteredFactorAndLens_aux.conjunct3,
    Conjectures.Goldbach.DualsmaleCenteredFactorAndLens_aux.conjunct4,
    Conjectures.Goldbach.DualsmaleCenteredFactorAndLens_aux.conjunct5⟩
