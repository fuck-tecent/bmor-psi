import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.RothEstimates
section

namespace Fin

theorem sum_le_two_mul_last : ∀ {n : ℕ} (D : Fin (n + 1) → ℝ), (∀ j, 0 ≤ D j) →
    (∀ j : Fin n, 2 * D j.castSucc ≤ D j.succ) → ∑ j, D j ≤ 2 * D (Fin.last n) := by
  intro n
  induction n with
  | zero =>
      intro D hnn _
      rw [Fin.sum_univ_one]
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0]
      linarith [hnn (Fin.last 0)]
  | succ n ih =>
      intro D hnn h
      rw [Fin.sum_univ_castSucc]
      have hIH := ih (fun j ↦ D j.castSucc) (fun j ↦ hnn _)
        (fun j ↦ by rw [← Fin.succ_castSucc]; exact h j.castSucc)
      have hlast := h (Fin.last n)
      rw [Fin.succ_last] at hlast
      linarith [hnn (Fin.last (n + 1))]

end Fin

namespace Real

theorem sum_range_cast_id (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

theorem le_sum_max_sub_div_aux {p e n : ℕ} (hn : n ≤ p) {x : ℝ} :
    (n : ℝ) * x - (n : ℝ) * ((n : ℝ) - 1) / 2 / e
      ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
  have hstep : ∑ i ∈ Finset.range n, (x - (i : ℕ) / (e : ℝ))
      ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
    refine le_trans (Finset.sum_le_sum fun i _ ↦ le_max_right 0 _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hn))
      fun i _ _ ↦ le_max_left _ _
  refine le_trans (le_of_eq ?_) hstep
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_range_cast_id]

theorem le_sum_max_sub_div {p e : ℕ} (hp : 0 < p) (hple : p ≤ e + 1) (he : 1 ≤ e) {x : ℝ}
    (hx : 0 ≤ x) :
    (p : ℝ) * min (x / 2) (x ^ 2 / 4)
      ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
  have hep : (0 : ℝ) < e := by exact_mod_cast he
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp
  have hple' : (p : ℝ) ≤ (e : ℝ) + 1 := by exact_mod_cast hple
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  rcases le_or_gt ((p : ℝ) - 1) (x * e) with hcase | hcase
  · refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hpp.le) ?_
    refine le_trans ?_ (le_sum_max_sub_div_aux (le_refl p) (e := e) (x := x))
    have hd1 : ((p : ℝ) - 1) / e ≤ x := (div_le_iff₀ hep).mpr hcase
    have hd2 : (p : ℝ) * ((p : ℝ) - 1) / 2 / e = (p : ℝ) * (((p : ℝ) - 1) / e) / 2 := by
      field_simp
    rw [hd2]
    have := mul_le_mul_of_nonneg_left hd1 hpp.le
    linarith
  · set N : ℕ := ⌊x * e⌋₊ with hN
    have hfl : (N : ℝ) ≤ x * e := Nat.floor_le (by positivity)
    have hfl' : x * e < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hNp : N + 1 ≤ p := by
      have h1 : (N : ℝ) + 1 < (p : ℝ) := by linarith
      have h2 : N + 1 < p := by exact_mod_cast h1
      omega
    have hkey := le_sum_max_sub_div_aux (n := N + 1) (e := e) hNp (x := x)
    have hkey' : ((N : ℝ) + 1) * x - ((N : ℝ) + 1) * (N : ℝ) / 2 / e
        ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
      refine le_trans (le_of_eq ?_) hkey
      push_cast
      ring
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hpp.le) (le_trans ?_ hkey')
    have h2e : (p : ℝ) ≤ 2 * e := by linarith
    have hNe : (N : ℝ) / e ≤ x := (div_le_iff₀ hep).mpr hfl
    have hA : ((N : ℝ) + 1) * (N : ℝ) / 2 / e = ((N : ℝ) + 1) * ((N : ℝ) / e) / 2 := by
      field_simp
    have hstep1 : ((N : ℝ) + 1) * x / 2
        ≤ ((N : ℝ) + 1) * x - ((N : ℝ) + 1) * (N : ℝ) / 2 / e := by
      rw [hA]
      have := mul_le_mul_of_nonneg_left hNe (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
      linarith
    have hstep2 : x * e * x / 2 ≤ ((N : ℝ) + 1) * x / 2 := by
      have := mul_le_mul_of_nonneg_right hfl'.le hx
      linarith
    have hstep3 : (p : ℝ) * (x ^ 2 / 4) ≤ x * e * x / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h2e (sq_nonneg x)]
    linarith

theorem roth_numeric {mm θ t x s c : ℝ} (hmm : 0 ≤ mm) (hθ0 : 0 < θ) (hθ : θ < 1 / 2)
    (hs : s ≤ θ ^ 2) (hx : x = t - s) (hc : c ≤ 2 * mm + 2)
    (ht : 2 * (mm + 2) * θ < t) (hmin : min (x / 2) (x ^ 2 / 4) ≤ c * θ ^ 2 + s) : False := by
  have hθ2 : θ ^ 2 < θ / 2 := by nlinarith
  have hxlb : (2 * mm + 3.5) * θ < x := by nlinarith
  have hub : c * θ ^ 2 + s ≤ (2 * mm + 3) * θ ^ 2 := by nlinarith
  have hx0 : 0 < x := by nlinarith
  rcases min_cases (x / 2) (x ^ 2 / 4) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at hmin
    have hgap : (0 : ℝ) < (2 * mm + 3) * (θ / 2 - θ ^ 2) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [hgap]
  · rw [h] at hmin
    have hpos : (0 : ℝ) < (2 * mm + 3.5) * θ := mul_pos (by linarith) hθ0
    have hsq : ((2 * mm + 3.5) * θ) ^ 2 < x ^ 2 := by
      rw [sq, sq]
      exact mul_self_lt_mul_self hpos.le hxlb
    have hfin : (2 * mm + 3) * θ ^ 2 * 4 ≤ ((2 * mm + 3.5) * θ) ^ 2 := by
      nlinarith [sq_nonneg θ, mul_nonneg (mul_nonneg hmm hmm) (sq_nonneg θ),
        mul_nonneg hmm (sq_nonneg θ)]
    linarith

end Real

-- Adapted from ArithmeticHeights.GramCovolume
section

noncomputable section

namespace ZLattice

open Module MeasureTheory Matrix Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem covolume_eq_abs_det_orthonormalBasis (b : Basis κ ℤ L) (o : OrthonormalBasis κ ℝ E) :
    covolume L = |(o.toBasis.toMatrix ((↑) ∘ b)).det| := by
  have hfd : (volume : Measure E).real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
    simp [measureReal_def, o.volume_parallelepiped]
  rw [covolume_eq_det_mul_measureReal L volume b o.toBasis, hfd, mul_one, Basis.det_apply]

theorem covolume_sq_eq_det_gram (b : Basis κ ℤ L) :
    covolume L ^ 2 = (Matrix.of fun i j ↦ inner ℝ (b i : E) (b j : E)).det := by
  have hcard : Fintype.card κ = finrank ℝ E :=
    (finrank_eq_card_basis (b.ofZLatticeBasis ℝ L)).symm
  let o : OrthonormalBasis κ ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq hcard).symm
  have hG : (Matrix.of fun i j ↦ inner ℝ (b i : E) (b j : E))
      = (o.toBasis.toMatrix ((↑) ∘ b))ᵀ * o.toBasis.toMatrix ((↑) ∘ b) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Basis.toMatrix_apply, Function.comp_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, Matrix.of_apply]
    rw [← o.sum_inner_mul_inner (b i : E) (b j : E)]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_comm]
  rw [hG, covolume_eq_abs_det_orthonormalBasis L b o, Matrix.det_mul, Matrix.det_transpose, ← sq,
    sq_abs]

theorem covolume_eq_sqrt_det_gram (b : Basis κ ℤ L) :
    covolume L = √((Matrix.of fun i j ↦ inner ℝ (b i : E) (b j : E)).det) := by
  rw [← covolume_sq_eq_det_gram L b, Real.sqrt_sq (covolume_pos L volume).le]

section Comp

omit [MeasurableSpace E] [BorelSpace E]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in

theorem det_gram_of_inner (f : E →ₗ[ℝ] F) (A : E →ₗ[ℝ] E) (b : Basis κ ℝ E)
    (h : ∀ x y, inner ℝ (f x) (f y) = inner ℝ (A x) y) :
    (Matrix.of fun i j ↦ inner ℝ (f (b i)) (f (b j))).det
      = A.det * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)).det := by
  classical
  set M := LinearMap.toMatrix b b A with hM
  have key : (Matrix.of fun i j ↦ inner ℝ (f (b i)) (f (b j)))
      = Mᵀ * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    rw [h (b i) (b j), ← b.sum_repr (A (b i)), sum_inner]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [real_inner_smul_left, hM, LinearMap.toMatrix_apply]
  rw [key, Matrix.det_mul, Matrix.det_transpose, hM, LinearMap.det_toMatrix]

theorem det_gram_comp (f : E →ₗ[ℝ] F) (b : Basis κ ℝ E) :
    (Matrix.of fun i j ↦ inner ℝ (f (b i)) (f (b j))).det
      = (LinearMap.adjoint f ∘ₗ f).det * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)).det :=
  det_gram_of_inner f _ b fun x y ↦ by simp [LinearMap.adjoint_inner_left]

variable [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] in

theorem covolume_sq_eq_det_gram_comp {W : Submodule ℝ F} (L : Submodule ℤ ↥W)
    [DiscreteTopology L] [IsZLattice ℝ L] (c : Basis κ ℤ L) (f : E →ₗ[ℝ] F) (A : E →ₗ[ℝ] E)
    (b : Basis κ ℝ E) (h : ∀ x y, inner ℝ (f x) (f y) = inner ℝ (A x) y)
    (hc : ∀ i, ((c i : ↥W) : F) = f (b i)) :
    covolume L ^ 2 = A.det * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)).det := by
  rw [covolume_sq_eq_det_gram L c, ← det_gram_of_inner f A b h]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [Matrix.of_apply]
  rw [← hc i, ← hc j]
  exact rfl

end Comp

end ZLattice

end

end
