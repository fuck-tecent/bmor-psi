import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev001
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev002
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev010
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev013
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev015
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev016
import Mathlib.Algebra.Order.Group.Int.Sum
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.InterpDet -/
section
open Finset Matrix Height AdmissibleAbsValues

namespace Matveev.InterpDet

variable {J : ℕ}

section Sums

lemma sum_fin_cast (J : ℕ) : ∑ n : Fin J, (n : ℝ) = J * (J - 1) / 2 := by
  have h := Finset.sum_range_id_mul_two J
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ (n : ℝ)) J]
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · have h' : ((∑ i ∈ range J, i : ℕ) : ℝ) * 2 = J * ((J - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hJ] at h'
    push_cast at h'
    linarith

lemma sum_abs_le (J : ℕ) : ∑ n : Fin J, |(n : ℝ) - (J - 1) / 2| ≤ (J : ℝ) ^ 2 / 4 := by
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    match J, ih with
    | 0, _ => simp
    | 1, _ => simp
    | (m + 2), ih =>
      have h := ih m (by omega)
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have e : ∀ n : Fin m, |((Fin.succ (Fin.castSucc n) : Fin (m + 2)) : ℝ) -
          (((m + 2 : ℕ) : ℝ) - 1) / 2| = |(n : ℝ) - ((m : ℝ) - 1) / 2| := fun n ↦ by
        congr 1
        simp
        ring
      simp only [e]
      have e0 : |((0 : Fin (m + 2)) : ℝ) - (((m + 2 : ℕ) : ℝ) - 1) / 2| = ((m : ℝ) + 1) / 2 := by
        rw [abs_of_nonpos] <;> push_cast <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) m]
      have e1 : |((Fin.succ (Fin.last m) : Fin (m + 2)) : ℝ) - (((m + 2 : ℕ) : ℝ) - 1) / 2| =
          ((m : ℝ) + 1) / 2 := by
        rw [abs_of_nonneg] <;> push_cast <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [e0, e1]
      push_cast
      nlinarith

end Sums

section Arch

lemma arch_bound (u : Fin J → ℂ) (x : Fin J → ℝ) (t X : ℝ) (hu : ∀ j, ‖u j‖ = Real.exp (x j - t))
    (hx : ∀ j, |x j| ≤ X) :
    ‖(vandermonde u).det‖ ^ 2 ≤
      (J : ℝ) ^ J * Real.exp (X * (J : ℝ) ^ 2 / 2) * ∏ j, ‖u j‖ ^ (J - 1) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have hX : 0 ≤ X := (abs_nonneg _).trans (hx ⟨0, hJ⟩)
  set T : ℝ := ((J : ℝ) - 1) / 2 with hT
  set M : Matrix (Fin J) (Fin J) ℂ := of fun n j ↦
    ((Real.exp (-(T * x j)) : ℝ) : ℂ) * (((Real.exp (n * t) : ℝ) : ℂ) * (vandermonde u)ᵀ n j) with hM
  have hentry : ∀ n j, ‖M n j‖ ≤ Real.exp (|(n : ℝ) - T| * X) := fun n j ↦ by
    rw [hM, of_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), transpose_apply,
      vandermonde_apply, norm_pow, hu, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    calc -(T * x j) + ((n : ℝ) * t + (n : ℝ) * (x j - t)) = ((n : ℝ) - T) * x j := by ring
      _ ≤ |((n : ℝ) - T) * x j| := le_abs_self _
      _ = |(n : ℝ) - T| * |x j| := abs_mul _ _
      _ ≤ |(n : ℝ) - T| * X := mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
  have hH := DiscHeight.norm_det_sq_le M (fun n ↦ Real.exp (|(n : ℝ) - T| * X))
    (fun _ ↦ Real.exp_pos _) hentry
  have hdet : M.det = (∏ j, ((Real.exp (-(T * x j)) : ℝ) : ℂ)) *
      ((∏ n : Fin J, ((Real.exp (n * t) : ℝ) : ℂ)) * (vandermonde u).det) := by
    rw [← det_transpose (vandermonde u),
      ← det_mul_column (fun n : Fin J ↦ ((Real.exp ((n : ℕ) * t) : ℝ) : ℂ)),
      ← det_mul_row (fun j ↦ ((Real.exp (-(T * x j)) : ℝ) : ℂ))]
    rfl
  have hnorm : ‖M.det‖ ^ 2 * ∏ j, ‖u j‖ ^ (J - 1) = ‖(vandermonde u).det‖ ^ 2 := by
    rw [hdet, norm_mul, norm_mul, norm_prod, norm_prod]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hu,
      ← Real.exp_nat_mul, ← Real.exp_sum]
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hzero : ((2 : ℕ) : ℝ) * ∑ j, -(T * x j) + ((2 : ℕ) : ℝ) * ∑ n : Fin J, (n : ℝ) * t +
        ∑ j, ((J - 1 : ℕ) : ℝ) * (x j - t) = 0 := by
      rw [← sum_mul, sum_fin_cast, ← mul_sum, sum_sub_distrib, sum_neg_distrib, ← mul_sum,
        Nat.cast_sub hJ]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hT]
      push_cast
      ring
    calc _ = Real.exp (((2 : ℕ) : ℝ) * ∑ j, -(T * x j) + ((2 : ℕ) : ℝ) * ∑ n : Fin J, (n : ℝ) * t +
          ∑ j, ((J - 1 : ℕ) : ℝ) * (x j - t)) * ‖(vandermonde u).det‖ ^ 2 := by
            rw [Real.exp_add, Real.exp_add]; ring
      _ = _ := by rw [hzero, Real.exp_zero, one_mul]
  rw [← hnorm]
  refine mul_le_mul_of_nonneg_right (hH.trans ?_) (prod_nonneg fun j _ ↦ by positivity)
  rw [Fintype.card_fin, ← Real.exp_sum, ← Real.exp_nat_mul, ← sum_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h4 := mul_le_mul_of_nonneg_right (sum_abs_le J) hX
  push_cast
  rw [hT]
  linarith

end Arch

section Nonarch

lemma nonarch_bound {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (γ : Fin J → K) (x : Fin J → ℝ) (t X : ℝ) (hγ : ∀ j, v (γ j) = Real.exp (x j - t))
    (hx : ∀ j, |x j| ≤ X) :
    v (vandermonde γ).det ^ 2 ≤ Real.exp (X * (J : ℝ) ^ 2 / 2) * ∏ j, v (γ j) ^ (J - 1) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have hX : 0 ≤ X := (abs_nonneg _).trans (hx ⟨0, hJ⟩)
  obtain ⟨π, -, hπ⟩ := hv.finset_image_add_of_nonempty
    (fun π : Equiv.Perm (Fin J) ↦ Equiv.Perm.sign π • ∏ i, vandermonde γ (π i) i)
    (univ_nonempty (α := Equiv.Perm (Fin J)))
  rw [← det_apply] at hπ
  have hterm : v (Equiv.Perm.sign π • ∏ i, vandermonde γ (π i) i) =
      Real.exp (∑ i : Fin J, (i : ℝ) * (x (π i) - t)) := by
    have hs : v (Equiv.Perm.sign π • ∏ i, vandermonde γ (π i) i) =
        v (∏ i, vandermonde γ (π i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h, Units.smul_def]
    rw [hs, map_prod, Real.exp_sum]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [vandermonde_apply, map_pow, hγ, ← Real.exp_nat_mul]
  rw [hterm] at hπ
  have h2 := pow_le_pow_left₀ (v.nonneg _) hπ 2
  refine h2.trans ?_
  simp only [hγ, ← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  set T : ℝ := ((J : ℝ) - 1) / 2 with hT
  have hperm : ∑ j, x j = ∑ i, x (π i) := (Equiv.sum_comp π x).symm
  have hbound : ∑ i : Fin J, ((i : ℝ) - T) * x (π i) ≤ (J : ℝ) ^ 2 / 4 * X := by
    calc ∑ i : Fin J, ((i : ℝ) - T) * x (π i) ≤ ∑ i : Fin J, |(i : ℝ) - T| * X := by
          refine sum_le_sum fun i _ ↦ ?_
          calc ((i : ℝ) - T) * x (π i) ≤ |((i : ℝ) - T) * x (π i)| := le_abs_self _
            _ = |(i : ℝ) - T| * |x (π i)| := abs_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (hx _) (abs_nonneg _)
      _ = (∑ i : Fin J, |(i : ℝ) - T|) * X := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_abs_le J) hX
  have e1 : ∑ i : Fin J, (i : ℝ) * (x (π i) - t) =
      ∑ i : Fin J, ((i : ℝ) - T) * x (π i) + T * ∑ i, x (π i) - (J * (J - 1) / 2) * t := by
    rw [← sum_fin_cast, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have e2 : ∑ j, ((J - 1 : ℕ) : ℝ) * (x j - t) = 2 * T * ∑ i, x (π i) - (J * (J - 1)) * t := by
    rw [← mul_sum, sum_sub_distrib, hperm, Nat.cast_sub hJ]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hT]
    push_cast
    ring
  rw [e1, e2]
  push_cast
  linarith

end Nonarch

section Vanishing

lemma sum_perm_eq_zero (a z : Fin J → ℂ) (m : ℕ) (k : Fin J → ℕ)
    (h : 2 * (m + ∑ n, k n) < J * (J - 1)) :
    ∑ π : Equiv.Perm (Fin J), (Equiv.Perm.sign π : ℂ) *
      ((∑ n, a n * z (π n)) ^ m * ∏ n, (a n * z (π n)) ^ k n) = 0 := by
  induction m generalizing k with
  | zero =>
    
    have hk : ¬ Function.Injective k := fun hinj ↦ by
      have h1 : ∑ n : Fin J, (n : ℕ) ≤ ∑ n, k n := by
        have hinj' : Function.Injective fun n ↦ ((k n : ℕ) : ℤ) := fun x y hxy ↦
          hinj (Int.natCast_inj.mp hxy)
        have hc : (univ.image fun n ↦ ((k n : ℕ) : ℤ)).card = J := by
          rw [card_image_of_injective _ hinj', card_univ, Fintype.card_fin]
        have h2 := Finset.sum_range_le_sum (s := univ.image fun n ↦ ((k n : ℕ) : ℤ)) (c := 0)
          (fun x hx ↦ by
            obtain ⟨n, -, rfl⟩ := mem_image.mp hx
            exact Int.natCast_nonneg _)
        rw [hc, sum_image fun x _ y _ hxy ↦ hinj' hxy] at h2
        simp only [zero_add] at h2
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ n) J]
        have h3 : ((∑ i ∈ range J, i : ℕ) : ℤ) ≤ ((∑ n, k n : ℕ) : ℤ) := by
          push_cast
          exact h2
        exact Int.ofNat_le.mp h3
      have h3 := Finset.sum_range_id_mul_two J
      rw [← Fin.sum_univ_eq_sum_range (fun n ↦ n) J] at h3
      omega
    obtain ⟨n, n', hnn, hne⟩ : ∃ n n', k n = k n' ∧ n ≠ n' := by
      simpa [Function.Injective] using hk
    set A : Matrix (Fin J) (Fin J) ℂ := of fun n j ↦ z j ^ k n with hA
    have hdet : A.det = 0 := det_zero_of_row_eq hne (by
      ext j; simp [hA, hnn])
    have hexp : ∀ π : Equiv.Perm (Fin J), (Equiv.Perm.sign π : ℂ) *
        ((∑ n, a n * z (π n)) ^ 0 * ∏ n, (a n * z (π n)) ^ k n) =
        (∏ n, a n ^ k n) * ((Equiv.Perm.sign π : ℂ) * ∏ n, A n (π n)) := fun π ↦ by
      simp only [pow_zero, one_mul, mul_pow, prod_mul_distrib, hA, of_apply]
      ring
    rw [sum_congr rfl fun π _ ↦ hexp π, ← mul_sum]
    have : A.det = ∑ π : Equiv.Perm (Fin J), (Equiv.Perm.sign π : ℂ) * ∏ n, A n (π n) := by
      rw [← det_transpose, det_apply']
      rfl
    rw [← this, hdet, mul_zero]
  | succ m ih =>
    have hstep : ∀ π : Equiv.Perm (Fin J), (Equiv.Perm.sign π : ℂ) *
        ((∑ n, a n * z (π n)) ^ (m + 1) * ∏ n, (a n * z (π n)) ^ k n) =
        ∑ i, (Equiv.Perm.sign π : ℂ) * ((∑ n, a n * z (π n)) ^ m *
          ∏ n, (a n * z (π n)) ^ (k + Pi.single i 1 : Fin J → ℕ) n) := fun π ↦ by
      have hprod : ∀ i, ∏ n, (a n * z (π n)) ^ (k + Pi.single i 1 : Fin J → ℕ) n =
          (a i * z (π i)) * ∏ n, (a n * z (π n)) ^ k n := fun i ↦ by
        simp only [Pi.add_apply, pow_add, prod_mul_distrib]
        rw [mul_comm]
        congr 1
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      simp only [hprod]
      rw [pow_succ, ← mul_sum, ← mul_sum, ← sum_mul]
      ring
    rw [sum_congr rfl fun π _ ↦ hstep π, sum_comm]
    refine sum_eq_zero fun i _ ↦ ih _ ?_
    have : ∑ n, (k + Pi.single i 1 : Fin J → ℕ) n = ∑ n, k n + 1 := by
      simp [sum_add_distrib]
    rw [this]
    omega

lemma exists_pow_mul {ι : Type*} (S : Finset ι) (s c : ι → ℂ) (m : ℕ)
    (h : ∀ k < m, ∑ π ∈ S, s π * c π ^ k = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ ζ, ∑ π ∈ S, s π * Complex.exp (c π * ζ) = ζ ^ m * g ζ := by
  set f : ℂ → ℂ := fun ζ ↦ ∑ π ∈ S, s π * Complex.exp (c π * ζ) with hf
  have hd : Differentiable ℂ f := by
    intro ζ
    fun_prop
  have hder : ∀ k, iteratedDeriv k f = fun ζ ↦ ∑ π ∈ S, s π * c π ^ k * Complex.exp (c π * ζ) := by
    intro k
    induction k with
    | zero => simp [hf]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext ζ
      have hfun : ∀ π ∈ S, HasDerivAt (fun ζ ↦ s π * c π ^ k * Complex.exp (c π * ζ))
          (s π * c π ^ (k + 1) * Complex.exp (c π * ζ)) ζ := fun π _ ↦ by
        have h1 : HasDerivAt (fun ζ ↦ c π * ζ) (c π) ζ := by
          simpa using (hasDerivAt_id ζ).const_mul (c π)
        have h2 := (h1.cexp).const_mul (s π * c π ^ k)
        convert h2 using 1
        ring
      exact (HasDerivAt.fun_sum hfun).deriv
  obtain ⟨g, hg, hfg⟩ := InterpFormula.exists_taylor hd 0 m
  refine ⟨g, hg, fun ζ ↦ ?_⟩
  have h0 : ∑ τ ∈ range m, iteratedDeriv τ f 0 / τ.factorial * (ζ - 0) ^ τ = 0 := by
    refine sum_eq_zero fun τ hτ ↦ ?_
    rw [hder]
    simp [h τ (mem_range.mp hτ)]
  have := hfg ζ
  rw [h0, zero_add, sub_zero] at this
  exact this

end Vanishing

section Special

lemma special_bound (z : Fin J → ℂ) (w : ℂ) {Y R : ℝ} (hz : ∀ j, ‖z j‖ ≤ Y) (hR : 1 ≤ R) :
    ‖(vandermonde fun j ↦ Complex.exp (z j - w)).det‖ ^ 2 ≤
      (J : ℝ) ^ J * Real.exp (Y * R * (J : ℝ) ^ 2 / 2) * (R ^ (J * (J - 1)))⁻¹ *
        ∏ j, ‖Complex.exp (z j - w)‖ ^ (J - 1) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have hY : 0 ≤ Y := (norm_nonneg _).trans (hz ⟨0, hJ⟩)
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  set T : ℂ := ((J : ℂ) - 1) / 2 with hT
  have hTR : ∀ n : Fin J, ‖((n : ℕ) : ℂ) - T‖ = |(n : ℝ) - ((J : ℝ) - 1) / 2| := fun n ↦ by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    rw [hT]
    push_cast
    rfl
  
  set A : ℂ → Matrix (Fin J) (Fin J) ℂ := fun ζ ↦ of fun n j ↦
    Complex.exp ((((n : ℕ) : ℂ) - T) * z j * ζ) with hA
  have hG : ∀ ζ, (A ζ).det = ∑ π : Equiv.Perm (Fin J), (Equiv.Perm.sign π : ℂ) *
      Complex.exp ((∑ n : Fin J, (((n : ℕ) : ℂ) - T) * z (π n)) * ζ) := fun ζ ↦ by
    rw [← det_transpose, det_apply']
    refine sum_congr rfl fun π _ ↦ ?_
    congr 1
    rw [sum_mul, Complex.exp_sum]
    rfl
  have hm2 : 2 * (J * (J - 1) / 2) = J * (J - 1) := by
    rw [Nat.mul_comm 2]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self J).two_dvd
  set m := J * (J - 1) / 2 with hm
  obtain ⟨g, hg, hfg⟩ := exists_pow_mul (univ : Finset (Equiv.Perm (Fin J)))
    (fun π ↦ (Equiv.Perm.sign π : ℂ)) (fun π ↦ ∑ n : Fin J, (((n : ℕ) : ℂ) - T) * z (π n)) m
    (fun k hk ↦ by
      have := sum_perm_eq_zero (fun n ↦ ((n : ℕ) : ℂ) - T) z k 0 (by
        simp only [Pi.zero_apply, sum_const_zero, add_zero]
        omega)
      simpa using this)
  have hGg : ∀ ζ, (A ζ).det = ζ ^ m * g ζ := fun ζ ↦ (hG ζ).trans (hfg ζ)
  
  set C : ℝ := (J : ℝ) ^ J * Real.exp (Y * R * (J : ℝ) ^ 2 / 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have hcirc : ∀ ζ : ℂ, ‖ζ‖ = R → ‖(A ζ).det‖ ^ 2 ≤ C := fun ζ hζ ↦ by
    have hH := DiscHeight.norm_det_sq_le (A ζ)
      (fun n ↦ Real.exp (|(n : ℝ) - ((J : ℝ) - 1) / 2| * (Y * R))) (fun _ ↦ Real.exp_pos _)
      (fun n j ↦ by
        change ‖Complex.exp ((((n : ℕ) : ℂ) - T) * z j * ζ)‖ ≤ _
        rw [Complex.norm_exp, Real.exp_le_exp]
        calc ((((n : ℕ) : ℂ) - T) * z j * ζ).re ≤ ‖(((n : ℕ) : ℂ) - T) * z j * ζ‖ := Complex.re_le_norm _
          _ = |(n : ℝ) - ((J : ℝ) - 1) / 2| * (‖z j‖ * R) := by
              rw [norm_mul, norm_mul, hTR, hζ, mul_assoc]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact mul_le_mul_of_nonneg_right (hz j) hR0.le)
    refine hH.trans ?_
    rw [Fintype.card_fin, ← Real.exp_sum, ← Real.exp_nat_mul, ← sum_mul, hC]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right (sum_abs_le J) (mul_nonneg hY hR0.le)
    push_cast
    linarith
  
  have hg1 : ‖g 1‖ ≤ √C * (R ^ m)⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) R)
      Metric.isBounded_ball hg.diffContOnCl (fun ζ hζ ↦ ?_) ?_
    · rw [frontier_ball _ hR0.ne', mem_sphere_zero_iff_norm] at hζ
      have h1 : ‖(A ζ).det‖ ≤ √C := Real.le_sqrt_of_sq_le (hcirc ζ hζ)
      rw [hGg, norm_mul, norm_pow, hζ] at h1
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hR0 m), mul_comm]
      exact h1
    · rw [closure_ball _ hR0.ne', mem_closedBall_zero_iff]
      simpa using hR
  have hA1 : ‖(A 1).det‖ ^ 2 ≤ C * (R ^ (J * (J - 1)))⁻¹ := by
    rw [hGg, one_pow, one_mul]
    calc ‖g 1‖ ^ 2 ≤ (√C * (R ^ m)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg1 2
      _ = C * (R ^ (J * (J - 1)))⁻¹ := by
          rw [mul_pow, Real.sq_sqrt hC0, inv_pow, ← pow_mul, mul_comm m 2, hm2]
  
  have hdet : (A 1).det = (∏ j, Complex.exp (-(T * z j))) *
      ((∏ n : Fin J, Complex.exp ((n : ℕ) * w)) *
        (vandermonde fun j ↦ Complex.exp (z j - w)).det) := by
    rw [← det_transpose (vandermonde _),
      ← det_mul_column (fun n : Fin J ↦ Complex.exp ((n : ℕ) * w)),
      ← det_mul_row (fun j ↦ Complex.exp (-(T * z j)))]
    congr 1
    ext n j
    simp only [hA, of_apply, transpose_apply, vandermonde_apply, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    ring
  have hnorm : ‖(A 1).det‖ ^ 2 * ∏ j, ‖Complex.exp (z j - w)‖ ^ (J - 1) =
      ‖(vandermonde fun j ↦ Complex.exp (z j - w)).det‖ ^ 2 := by
    rw [hdet, norm_mul, norm_mul, norm_prod, norm_prod]
    simp only [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_sum]
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hre1 : ∀ j, (-(T * z j)).re = -(((J : ℝ) - 1) / 2 * (z j).re) := fun j ↦ by
      have : T = (((((J : ℝ) - 1) / 2 : ℝ)) : ℂ) := by rw [hT]; push_cast; rfl
      rw [this, Complex.neg_re, Complex.re_ofReal_mul]
    have hre2 : ∀ n : Fin J, (((n : ℕ) : ℂ) * w).re = (n : ℝ) * w.re := fun n ↦ by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    have hzero : ((2 : ℕ) : ℝ) * ∑ j, (-(T * z j)).re +
        ((2 : ℕ) : ℝ) * ∑ n : Fin J, (((n : ℕ) : ℂ) * w).re +
        ∑ j, ((J - 1 : ℕ) : ℝ) * (z j - w).re = 0 := by
      simp only [hre1, hre2, Complex.sub_re]
      rw [← sum_mul, sum_fin_cast, ← mul_sum, sum_sub_distrib, sum_neg_distrib, ← mul_sum,
        Nat.cast_sub hJ]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    calc _ = Real.exp (((2 : ℕ) : ℝ) * ∑ j, (-(T * z j)).re +
          ((2 : ℕ) : ℝ) * ∑ n : Fin J, (((n : ℕ) : ℂ) * w).re +
          ∑ j, ((J - 1 : ℕ) : ℝ) * (z j - w).re) *
          ‖(vandermonde fun j ↦ Complex.exp (z j - w)).det‖ ^ 2 := by
            rw [Real.exp_add, Real.exp_add]; ring
      _ = _ := by rw [hzero, Real.exp_zero, one_mul]
  rw [← hnorm]
  exact mul_le_mul_of_nonneg_right hA1 (prod_nonneg fun j _ ↦ by positivity)

end Special

section Main

variable {K : Type*} [Field K] [NumberField K]

lemma placeSum_mono_places {f g : AbsoluteValue K ℝ → ℝ} (hf : FinNA f) (hg : FinNA g)
    (hA : ∀ v ∈ archAbsVal (K := K), f v ≤ g v) (hF : ∀ v : nonarchAbsVal (K := K), f v.val ≤ g v.val) :
    placeSum f ≤ placeSum g := by
  exact add_le_add (Multiset.sum_map_le_sum_map _ _ hA) (finsum_le_finsum hf hg hF)

open scoped Classical in
 
noncomputable def ext (f : NumberField.InfinitePlace K → ℝ) (v : AbsoluteValue K ℝ) : ℝ :=
  ∑ u : NumberField.InfinitePlace K, if u.val = v then f u else 0

lemma ext_val (f : NumberField.InfinitePlace K → ℝ) (u : NumberField.InfinitePlace K) :
    ext f u.val = f u := by
  classical
  rw [ext, Finset.sum_eq_single u]
  · simp
  · intro u' _ h
    rw [ite_eq_right]
    exact fun h' ↦ h (Subtype.ext h')
  · simp

lemma ext_nonarch (f : NumberField.InfinitePlace K → ℝ) (v : nonarchAbsVal (K := K)) :
    ext f v.val = 0 := by
  classical
  refine sum_eq_zero fun u _ ↦ ?_
  rw [ite_eq_right]
  intro hu
  have h2 : u.val (2 : K) = 2 := by
    have h := NumberField.InfinitePlace.norm_embedding_eq u (2 : K)
    rw [map_ofNat] at h
    have h' : u.val (2 : K) = ‖(2 : ℂ)‖ := h.symm
    rw [h']
    simp
  have h1 : v.val ((2 : ℕ) : K) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (by simp) v.val.map_one
      (AdmissibleAbsValues.isNonarchimedean _ v.prop)
  rw [hu] at h2
  push_cast at h1
  rw [h2] at h1
  norm_num at h1

lemma ext_finNA (f : NumberField.InfinitePlace K → ℝ) : FinNA (ext f) := by
  refine Set.Finite.subset Set.finite_empty fun v hv ↦ ?_
  exact hv (ext_nonarch f v)

lemma placeSum_ext (f : NumberField.InfinitePlace K → ℝ) :
    placeSum (ext f) = ∑ v : NumberField.InfinitePlace K, v.mult * f v := by
  have hfin : ∑ᶠ v : nonarchAbsVal (K := K), ext f v.val = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ ext_nonarch f v
  rw [placeSum, hfin, add_zero, NumberField.sum_archAbsVal_eq]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [ext_val, nsmul_eq_mul]

open scoped Classical in
 
theorem interp_det (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (hα : ∀ k, α k ≠ 0)
    (γ : Fin J → K) (hγ0 : ∀ j, γ j ≠ 0) (hγ : Function.Injective γ)
    (l : Fin J → ι → ℝ) (v₀ : ι → ℝ)
    (hlog : ∀ j, ∀ v : AbsoluteValue K ℝ,
      Real.log (v (γ j)) = ∑ k, (l j k - v₀ k) * Real.log (v (α k)))
    (c : ι → ℝ) (hc : ∀ j k, |l j k| ≤ c k)
    (z : Fin J → ℂ) (w : ℂ) (hz : ∀ j, Complex.exp (z j - w) = σ (γ j))
    {Y R : ℝ} (hY : ∀ j, ‖z j‖ ≤ Y) (hR : 1 ≤ R) :
    0 ≤ (Module.finrank ℚ K : ℝ) * (J * Real.log J) +
        (J : ℝ) ^ 2 * ∑ k, c k * logHeight₁ (α k) +
      (NumberField.InfinitePlace.mk σ).mult *
        (Y * R * (J : ℝ) ^ 2 / 2 - J * (J - 1) * Real.log R) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hc0 : ∀ k, 0 ≤ c k := fun k ↦ (abs_nonneg _).trans (hc ⟨0, hJ⟩ k)
  
  have hdet0 : (vandermonde γ).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hγ
  have hP0 : ∏ j, γ j ^ (J - 1) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hγ0 j)
  set Θ : K := (vandermonde γ).det ^ 2 / ∏ j, γ j ^ (J - 1) with hΘ
  have hΘ0 : Θ ≠ 0 := div_ne_zero (pow_ne_zero _ hdet0) hP0
  have hlogΘ : ∀ (v : AbsoluteValue K ℝ) (B : ℝ),
      v (vandermonde γ).det ^ 2 ≤ Real.exp B * ∏ j, v (γ j) ^ (J - 1) → Real.log (v Θ) ≤ B := by
    intro v B h
    have hpos : 0 < ∏ j, v (γ j) ^ (J - 1) := prod_pos fun j _ ↦ pow_pos (v.pos (hγ0 j)) _
    rw [Real.log_le_iff_le_exp (v.pos hΘ0), hΘ, map_div₀, map_pow, map_prod]
    simp only [map_pow]
    rwa [div_le_iff₀ hpos]
  
  set x : AbsoluteValue K ℝ → Fin J → ℝ := fun v j ↦ ∑ k, l j k * Real.log (v (α k)) with hx
  set t : AbsoluteValue K ℝ → ℝ := fun v ↦ ∑ k, v₀ k * Real.log (v (α k)) with ht
  set X : AbsoluteValue K ℝ → ℝ := fun v ↦ ∑ k, c k * |Real.log (v (α k))| with hX
  have hvγ : ∀ v j, v (γ j) = Real.exp (x v j - t v) := fun v j ↦ by
    rw [← Real.exp_log (v.pos (hγ0 j)), hlog, hx, ht]
    congr 1
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have hxX : ∀ v j, |x v j| ≤ X v := fun v j ↦ by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hc j k) (abs_nonneg _)
  have hX0 : ∀ v, 0 ≤ X v := fun v ↦ sum_nonneg fun k _ ↦ mul_nonneg (hc0 k) (abs_nonneg _)
  
  set E : ℝ := Y * R * (J : ℝ) ^ 2 / 2 - J * (J - 1) * Real.log R with hE
  set a : NumberField.InfinitePlace K → ℝ := fun v ↦
    J * Real.log J + if v = NumberField.InfinitePlace.mk σ then E else 0 with ha
  set g : AbsoluteValue K ℝ → ℝ := fun v ↦ ((J : ℝ) ^ 2 / 2) * X v + ext a v with hg
  have hJJ : (J : ℝ) ^ J = Real.exp (J * Real.log J) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hJR, Real.rpow_natCast]
  have hmkτ : ∀ τ : K →+* ℂ, ∀ y : K, (NumberField.InfinitePlace.mk τ).val y = ‖τ y‖ := fun τ y ↦
    NumberField.InfinitePlace.apply τ y
  have hgen : ∀ v : NumberField.InfinitePlace K,
      Real.log (v.val Θ) ≤ (J : ℝ) ^ 2 / 2 * X v.val + J * Real.log J := by
    intro v
    refine hlogΘ _ _ ?_
    have hv : ∀ y : K, v.val y = ‖v.embedding y‖ := fun y ↦
      (NumberField.InfinitePlace.norm_embedding_eq v y).symm
    have h := arch_bound (fun j ↦ v.embedding (γ j)) (x v.val) (t v.val) (X v.val)
      (fun j ↦ by rw [← hv]; exact hvγ _ _) (hxX _)
    have hmap : (vandermonde fun j ↦ v.embedding (γ j)).det = v.embedding (vandermonde γ).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [vandermonde_apply]
    rw [hmap, ← hv, hJJ, ← Real.exp_add] at h
    simp only [← hv] at h
    convert h using 3
    ring
  have hspec : Real.log ((NumberField.InfinitePlace.mk σ).val Θ) ≤ J * Real.log J + E := by
    refine hlogΘ _ _ ?_
    have h := special_bound z w hY hR
    have hmap : (vandermonde fun j ↦ Complex.exp (z j - w)).det = σ (vandermonde γ).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [vandermonde_apply, hz]
    have hRpow : (R ^ (J * (J - 1)))⁻¹ = Real.exp (-(J * (J - 1) * Real.log R)) := by
      rw [← Real.exp_log (pow_pos hR0 (J * (J - 1))), ← Real.exp_neg, Real.log_pow, Nat.cast_mul,
        Nat.cast_sub hJ, Nat.cast_one]
    rw [hmap, hJJ, hRpow, ← Real.exp_add, ← Real.exp_add] at h
    simp only [hz] at h
    simp only [hmkτ]
    convert h using 3
    rw [hE]
    ring
  have hA : ∀ v ∈ archAbsVal (K := K), Real.log (v Θ) ≤ g v := by
    intro v hv
    obtain ⟨u, rfl⟩ := NumberField.isInfinitePlace_iff v |>.mp
      (NumberField.mem_multisetInfinitePlace.mp hv)
    rw [hg]
    simp only [ext_val, ha]
    by_cases h : u = NumberField.InfinitePlace.mk σ
    · rw [ite_eq_left h]
      have h1 := hspec
      rw [← h] at h1
      have h2 : 0 ≤ (J : ℝ) ^ 2 / 2 * X u.val := mul_nonneg (by positivity) (hX0 _)
      linarith
    · rw [ite_eq_right h, add_zero]
      exact hgen u
  have hF : ∀ v : nonarchAbsVal (K := K), Real.log (v.val Θ) ≤ g v.val := by
    intro v
    have h1 := nonarch_bound v.val (AdmissibleAbsValues.isNonarchimedean _ v.prop) γ (x v.val) (t v.val)
      (X v.val) (hvγ _) (hxX _)
    have h2 := hlogΘ v.val (X v.val * (J : ℝ) ^ 2 / 2) h1
    rw [hg]
    simp only [ext_nonarch, add_zero]
    linarith
  
  have hXfin : FinNA X := FinNA.sum univ fun k _ ↦
    (FinNA.comp (hα k) (φ := fun y ↦ |Real.log y|) (by simp)).const_mul (c k)
  have hafin := ext_finNA a
  have hsum := placeSum_mono_places (FinNA.comp hΘ0 (φ := Real.log) Real.log_one)
    ((hXfin.const_mul ((J : ℝ) ^ 2 / 2)).add hafin) hA hF
  rw [placeSum_log hΘ0, placeSum_add (hXfin.const_mul _) hafin, placeSum_const_mul,
    placeSum_ext] at hsum
  have hXsum : placeSum X = ∑ k, c k * (2 * logHeight₁ (α k)) := by
    rw [hX, placeSum_sum univ fun k _ ↦
      (FinNA.comp (hα k) (φ := fun y ↦ |Real.log y|) (by simp)).const_mul (c k)]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [placeSum_const_mul, placeSum_abs_log (hα k)]
  have hasum : ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * a v =
      Module.finrank ℚ K * (J * Real.log J) + (NumberField.InfinitePlace.mk σ).mult * E := by
    simp only [ha, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [← sum_mul]
    congr 2
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := K)
  rw [hXsum, hasum] at hsum
  have hX2 : (J : ℝ) ^ 2 / 2 * ∑ k, c k * (2 * logHeight₁ (α k)) =
      (J : ℝ) ^ 2 * ∑ k, c k * logHeight₁ (α k) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hX2] at hsum
  linarith

end Main

end Matveev.InterpDet
end

/- Matveev.LatBasis -/
section
open Finset

namespace Matveev

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_lat_basis (Λ : AddSubgroup (ι → ℝ))
    (hN : (intLattice ι).relIndex Λ ≠ 0) :
    ∃ (n' : ℕ) (e : Fin n' → ι → ℝ), n' ≤ Fintype.card ι ∧ (∀ j, e j ∈ Λ) ∧
      ∀ l ∈ Λ, ∃ μ : Fin n' → ℤ, l = ∑ j, μ j • e j := by
  classical
  set N := (intLattice ι).relIndex Λ with hNdef
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  set b : ι → (ι → ℝ) := fun i ↦ (N : ℝ)⁻¹ • Pi.single i (1 : ℝ) with hb
  
  have hbR : LinearIndependent ℝ b := by
    have h := (Pi.basisFun ℝ ι).linearIndependent
    have : b = fun i ↦ (N : ℝ)⁻¹ • (Pi.basisFun ℝ ι) i := by
      funext i; simp [hb, Pi.basisFun_apply]
    rw [this]
    exact h.units_smul (fun _ ↦ Units.mk0 _ (inv_ne_zero hN0))
  have hbZ : LinearIndependent ℤ b :=
    hbR.restrict_scalars' ℤ
  
  set Λs := Λ.toIntSubmodule with hΛs
  have hle : Λs ≤ Submodule.span ℤ (Set.range b) := by
    intro l hl
    have hl' : l ∈ Λ := hl
    have hNl := nsmul_mem_intLattice hl'
    have hk : ∀ i, ∃ k : ℤ, (N • l) i = k := hNl
    choose k hk using hk
    have e : l = ∑ i, k i • b i := by
      funext j
      rw [Finset.sum_apply]
      have hj := hk j
      simp only [Pi.smul_apply, nsmul_eq_mul] at hj
      have hterm : ∀ i, (k i • b i) j = if i = j then (k i : ℝ) * (N : ℝ)⁻¹ else 0 := by
        intro i
        simp only [hb, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Pi.single_apply]
        by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← hj]
      field_simp
    rw [e]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨n', B⟩ := Submodule.basisOfPidOfLESpan hbZ hle
  have hcard : n' ≤ Fintype.card ι := by
    have := Module.Basis.card_le_card_of_le hle (Module.Basis.span hbZ) B
    simpa using this
  refine ⟨n', fun j ↦ (B j : ι → ℝ), hcard, fun j ↦ (B j).2, fun l hl ↦ ?_⟩
  refine ⟨B.repr ⟨l, hl⟩, ?_⟩
  have h := B.sum_repr ⟨l, hl⟩
  have h' := congrArg (fun x : Λs ↦ (x : ι → ℝ)) h
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
  exact h'.symm

end Matveev
end

/- Matveev.MahlerBound -/
section
open NumberField Module Finset Height

namespace Matveev.MahlerBound

noncomputable def need (d : ℕ) : ℝ := 1 / (1.5 * d * (1 + Real.log d))

section RootsOfUnity

lemma prod_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, p ≤ (S.card + 1) * ∏ p ∈ S, (p - 1) ∧ 2 ^ S.card ≤ 2 * ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    obtain ⟨h1, h2⟩ := ih fun p hp ↦ hS p (mem_insert_of_mem hp)
    have hmem : m ∉ s := fun h ↦ lt_irrefl _ (hm m h)
    have hm2 := hS m (mem_insert_self m s)
    have hcard : s.card + 2 ≤ m := by
      have hsub : s ⊆ Ico 2 m := fun p hp ↦ mem_Ico.mpr ⟨hS p (mem_insert_of_mem hp), hm p hp⟩
      have := card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    rw [prod_insert hmem, prod_insert hmem, card_insert_of_notMem hmem]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    constructor
    · calc (k + 1) * ∏ p ∈ s, p ≤ (k + 1) * ((s.card + 1) * ∏ p ∈ s, (p - 1)) := by gcongr
        _ = ((k + 1) * (s.card + 1)) * ∏ p ∈ s, (p - 1) := by ring
        _ ≤ ((s.card + 1 + 1) * k) * ∏ p ∈ s, (p - 1) := by
            refine Nat.mul_le_mul_right _ ?_
            nlinarith
        _ = _ := by ring
    · rcases Nat.eq_zero_or_pos s.card with h0 | h0
      · rw [card_eq_zero] at h0
        subst h0
        simp
        omega
      · have hk : 2 ≤ k := by omega
        calc 2 ^ (s.card + 1) = 2 * 2 ^ s.card := by rw [pow_succ, mul_comm]
          _ ≤ k * (2 * ∏ p ∈ s, (p - 1)) := Nat.mul_le_mul hk h2
          _ = _ := by ring

lemma le_totient_mul (N : ℕ) (hN : 0 < N) :
    (N : ℝ) ≤ 2 * N.totient * (1 + Real.log N.totient) := by
  obtain ⟨h1, h2⟩ := prod_le N.primeFactors fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
  have h3 := Nat.totient_mul_prod_primeFactors N
  set A := ∏ p ∈ N.primeFactors, p with hA
  set B := ∏ p ∈ N.primeFactors, (p - 1) with hB
  set w := N.primeFactors.card with hw
  have hA0 : 0 < A := prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hB0 : 0 < B := prod_pos fun p hp ↦ by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hAN : A ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  
  have hBφ : B ≤ N.totient := by
    have : A * B ≤ A * N.totient := by
      calc A * B ≤ N * B := Nat.mul_le_mul_right _ hAN
        _ = N.totient * A := h3.symm
        _ = A * N.totient := mul_comm _ _
    exact Nat.le_of_mul_le_mul_left this hA0
  have hNw : N ≤ N.totient * (w + 1) := by
    have : N * B ≤ N.totient * (w + 1) * B := by
      calc N * B = N.totient * A := h3.symm
        _ ≤ N.totient * ((w + 1) * B) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hB0
  have hφ0 : 0 < N.totient := Nat.totient_pos.mpr hN
  have hφR : (0 : ℝ) < N.totient := by exact_mod_cast hφ0
  have h4 : 2 ^ w ≤ 2 * N.totient := h2.trans (Nat.mul_le_mul_left _ hBφ)
  have h5 : (w : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log N.totient := by
    have h6 : (2 : ℝ) ^ w ≤ 2 * N.totient := by exact_mod_cast h4
    have h7 := Real.log_le_log (by positivity) h6
    rwa [Real.log_pow, Real.log_mul (by norm_num) hφR.ne'] at h7
  have hl2 := Real.log_two_gt_d9
  have hlφ : 0 ≤ Real.log N.totient := Real.log_natCast_nonneg _
  have h8 : (w : ℝ) ≤ 1 + 2 * Real.log N.totient := by
    by_contra! hcon
    have : (1 + 2 * Real.log N.totient) * Real.log 2 < w * Real.log 2 :=
      mul_lt_mul_of_pos_right hcon (by linarith)
    nlinarith
  have h9 : (N : ℝ) ≤ N.totient * (w + 1) := by exact_mod_cast hNw
  calc (N : ℝ) ≤ N.totient * (w + 1) := h9
    _ ≤ N.totient * (2 + 2 * Real.log N.totient) :=
        mul_le_mul_of_nonneg_left (by linarith) hφR.le
    _ = _ := by ring

variable {K : Type*} [Field K] [NumberField K]

lemma pi_le_of_root_of_unity (σ : K →+* ℂ) (x : K) (ℓ : ℂ) (hℓ : Complex.exp ℓ = σ x) (hℓ0 : ℓ ≠ 0)
    {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) :
    Real.pi ≤ finrank ℚ K * (1 + Real.log (finrank ℚ K)) * ‖ℓ‖ := by
  set N := orderOf x with hN
  have hN0 : 0 < N := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hx⟩)
  have hprim : IsPrimitiveRoot x N := IsPrimitiveRoot.orderOf x
  have hφ : N.totient ≤ finrank ℚ K := by
    have h2 : (minpoly ℚ x).natDegree ≤ finrank ℚ K := minpoly.natDegree_le x
    rwa [← Polynomial.cyclotomic_eq_minpoly_rat hprim hN0, Polynomial.natDegree_cyclotomic] at h2
  
  have h1 : Complex.exp (N * ℓ) = 1 := by
    rw [Complex.exp_nat_mul, hℓ, ← map_pow, pow_orderOf_eq_one, map_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hk0 : k ≠ 0 := fun h ↦ by
    rw [h, Int.cast_zero, zero_mul] at hk
    rcases mul_eq_zero.mp hk with h' | h'
    · exact hN0.ne' (by exact_mod_cast h')
    · exact hℓ0 h'
  have h2 : (N : ℝ) * ‖ℓ‖ = |(k : ℝ)| * (2 * Real.pi) := by
    have := congrArg norm hk
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_intCast,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one] at this
    simpa using this
  have h3 : 2 * Real.pi ≤ N * ‖ℓ‖ := by
    rw [h2]
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    nlinarith [Real.pi_pos]
  
  have hD : (N.totient : ℝ) ≤ finrank ℚ K := by exact_mod_cast hφ
  have hφ0 : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hN0
  have hD0 : (0 : ℝ) < finrank ℚ K := hφ0.trans_le hD
  have hlog : Real.log N.totient ≤ Real.log (finrank ℚ K) := Real.log_le_log hφ0 hD
  have hlφ : 0 ≤ Real.log N.totient := Real.log_natCast_nonneg _
  have h4 : (N : ℝ) ≤ 2 * finrank ℚ K * (1 + Real.log (finrank ℚ K)) := by
    refine (le_totient_mul N hN0).trans ?_
    gcongr
  set Q : ℝ := finrank ℚ K * (1 + Real.log (finrank ℚ K)) with hQ
  have h5 : 2 * Real.pi ≤ 2 * Q * ‖ℓ‖ := by
    refine h3.trans ?_
    rw [hQ]
    have := mul_le_mul_of_nonneg_right h4 (norm_nonneg ℓ)
    linarith
  linarith

lemma root_of_unity (σ : K →+* ℂ) (x : K) (ℓ : ℂ) (hℓ : Complex.exp ℓ = σ x) (hℓ0 : ℓ ≠ 0) {n : ℕ}
    (hn : 0 < n) (hx : x ^ n = 1) : need (finrank ℚ K) ≤ ‖ℓ‖ := by
  have h5 := pi_le_of_root_of_unity σ x ℓ hℓ hℓ0 hn hx
  have hD0 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  have hl : 0 ≤ Real.log (finrank ℚ K : ℝ) := Real.log_natCast_nonneg _
  set Q : ℝ := finrank ℚ K * (1 + Real.log (finrank ℚ K)) with hQ
  have hQ0 : 0 < Q := mul_pos hD0 (by linarith)
  rw [need, div_le_iff₀ (by nlinarith)]
  have hpi := Real.pi_gt_three
  have h6 : ‖ℓ‖ * (1.5 * (finrank ℚ K : ℝ) * (1 + Real.log (finrank ℚ K))) = 1.5 * (Q * ‖ℓ‖) := by
    rw [hQ]; ring
  rw [h6]
  linarith

end RootsOfUnity

section Analytic

lemma log_factorial_le {n : ℕ} (hn : 0 < n) :
    Real.log n.factorial ≤ 1 + Real.log n / 2 + n * Real.log n - n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add] at h
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at h
  set n := m + 1 with hnd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  rw [div_le_iff₀ hden] at h
  have h1 := Real.log_le_log (by exact_mod_cast n.factorial_pos) h
  have h2 : Real.exp 1 / √2 * (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) =
      Real.exp 1 * (√n * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Real.sqrt_mul (by norm_num)]
    have : √(2 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h2, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt hnR.le, Real.log_pow,
    Real.log_div hnR.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
  linarith

lemma log_pi_div : -0.94 ≤ Real.log (Real.pi / 8) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hpi := Real.pi_gt_d4
  have he := Real.exp_one_gt_d9
  have h1 : Real.exp (-0.94) ≤ 0.3926 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h2 : (Real.exp 0.94) ^ 50 = Real.exp 1 ^ 47 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have h3 : ((0.3926 : ℝ)⁻¹) ^ 50 ≤ (Real.exp 0.94) ^ 50 := by
      rw [h2]
      calc ((0.3926 : ℝ)⁻¹) ^ 50 ≤ (2.7182818283 : ℝ) ^ 47 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) he.le _
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le h3
  linarith

lemma analytic {K : Type*} [Field K] [NumberField K] (x : 𝓞 K)
    (hx : IntermediateField.adjoin ℚ {(x : K)} = ⊤) (hx0 : x ≠ 0)
    (hroot : ∀ n, 0 < n → (x : K) ^ n ≠ 1) {p : ℕ} (hp : p.Prime) (hpd : finrank ℚ K + 1 < p) :
    finrank ℚ K * Real.log (p / finrank ℚ K) + 1.06 * finrank ℚ K - 2 - Real.log (finrank ℚ K) ≤
      (2 * finrank ℚ K - 1) * (p + 1) * Real.log (∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1) := by
  have h := MahlerDet.discr_sq_mul_le x hx hx0 hroot hp hpd
  set d := finrank ℚ K with hd
  set M := ∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1 with hM
  have hd0 : 0 < d := finrank_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hM1 : 0 < M := prod_pos fun σ _ ↦ by positivity
  have hΔ0 : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  
  have hmin : 2 * d * Real.log d + d * Real.log (Real.pi / 4) - 2 * Real.log d.factorial ≤
      Real.log |(discr K : ℝ)| := by
    have h1 : ((d : ℝ) ^ (2 * d) / ((4 / Real.pi) ^ (2 * InfinitePlace.nrComplexPlaces K) *
        (d.factorial : ℝ) ^ 2)) ≤ |(discr K : ℝ)| := by
      have := abs_discr_ge' K
      rw [← hd] at this
      refine this.trans_eq ?_
      push_cast
      rfl
    have hf0 : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
    have hpi := Real.pi_pos
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at h2
    have hr : 2 * InfinitePlace.nrComplexPlaces K ≤ d := by
      have := InfinitePlace.card_add_two_mul_card_eq_rank K
      omega
    have hl4 : 0 ≤ Real.log (4 / Real.pi) :=
      Real.log_nonneg (by rw [le_div_iff₀ hpi]; linarith [Real.pi_le_four])
    have h3 : ((2 * InfinitePlace.nrComplexPlaces K : ℕ) : ℝ) * Real.log (4 / Real.pi) ≤
        d * Real.log (4 / Real.pi) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hl4
    have h4 : Real.log (Real.pi / 4) = -Real.log (4 / Real.pi) := by
      rw [← Real.log_inv, inv_div]
    rw [h4]
    push_cast at h2 h3 ⊢
    linarith
  
  have h1 := Real.log_le_log (by positivity) h
  have h2d : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * d)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at h1
  have hcast : ((2 * (2 * d - 1) * (p + 1) : ℕ) : ℝ) = 2 * ((2 * (d : ℝ) - 1) * (p + 1)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast] at h1
  have hl2d : Real.log ((2 * d : ℕ) : ℝ) = Real.log 2 + Real.log d := by
    push_cast
    exact Real.log_mul (by norm_num) hdR.ne'
  rw [hl2d] at h1
  push_cast at h1
  have hfac := log_factorial_le hd0
  have hpi8 := log_pi_div
  have hsplit : Real.log (Real.pi / 8) = Real.log (Real.pi / 4) - Real.log 2 := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    congr 1
    ring
  have hlpd : Real.log ((p : ℝ) / d) = Real.log p - Real.log d := Real.log_div hpR.ne' hdR.ne'
  rw [hsplit] at hpi8
  rw [hlpd]
  have h8 : (d : ℝ) * (-0.94) ≤ d * (Real.log (Real.pi / 4) - Real.log 2) :=
    mul_le_mul_of_nonneg_left hpi8 hdR.le
  nlinarith

lemma le_log_of_pow {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b) (h : (2.7182818286 : ℝ) ^ a ≤ x ^ b) :
    (a : ℝ) / b ≤ Real.log x := by
  have h1 : Real.exp 1 ^ a ≤ x ^ b :=
    (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le a).trans h
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow, Real.log_exp, mul_one] at h2
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  linarith

lemma log_le_of_pow {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b) (h : x ^ b ≤ (2.7182818283 : ℝ) ^ a) :
    Real.log x ≤ (a : ℝ) / b := by
  have h1 : x ^ b ≤ Real.exp 1 ^ a :=
    h.trans (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le a)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow, Real.log_exp, mul_one] at h2
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  linarith

lemma numeric {d p : ℝ} (hd : 7 ≤ d) (hp1 : d + 2 ≤ p) (hp2 : p ≤ 2 * d + 2) :
    (2 * d - 1) * (p + 1) * (1 / (1.5 * d * (1 + Real.log d))) ≤
      d * Real.log (p / d) + 1.06 * d - 2 - Real.log d := by
  have hd0 : 0 < d := by linarith
  have hp0 : 0 < p := by linarith
  set u := Real.log d with hu
  have hu1 : 1.94 ≤ u := by
    have h1 : ((97 : ℕ) : ℝ) / (50 : ℕ) ≤ Real.log 7 :=
      le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.log 7 ≤ u := Real.log_le_log (by norm_num) hd
    norm_num at h1 ⊢
    linarith
  have hu2 : u ≤ 0.95 + d / 7 := by
    have h1 : Real.log 7 ≤ ((195 : ℕ) : ℝ) / (100 : ℕ) :=
      log_le_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.log (d / 7) ≤ d / 7 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hd0.ne' (by norm_num)] at h2
    norm_num at h1 ⊢
    linarith
  have hlog : d * (p - d) / p ≤ d * Real.log (p / d) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < p / d by positivity)
    rw [inv_div] at h1
    have h2 : d * (p - d) / p = d * (1 - d / p) := by field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 hd0.le
  set C := (2 * d - 1) * (p + 1) / (1.5 * d) with hC
  have hC1 : (2 * d - 1) * (p + 1) * (1 / (1.5 * d * (1 + u))) = C / (1 + u) := by
    rw [hC]
    have : (1 : ℝ) + u ≠ 0 := by linarith
    field_simp
  have hClow : 2.94 * (1 + u) ≤ C := by
    rw [hC, le_div_iff₀ (by positivity)]
    have : 2.94 * (1 + u) * (1.5 * d) ≤ 2.94 * (1.95 + d / 7) * (1.5 * d) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    nlinarith
  
  have hmono : C / (1 + u) + u ≤ C / 2.94 + 1.94 := by
    have h1u : 0 < 1 + u := by linarith
    rw [div_add' _ _ _ h1u.ne', div_le_iff₀ h1u]
    have h2 : 0 ≤ (u - 1.94) * (C / 2.94 - (1 + u)) := by
      refine mul_nonneg (by linarith) ?_
      rw [sub_nonneg, le_div_iff₀ (by norm_num)]
      linarith
    have h3 : (C / 2.94 + 1.94) * (1 + u) - (C + u * (1 + u)) = (u - 1.94) * (C / 2.94 - (1 + u)) := by
      ring
    linarith
  
  have hpoly : C / 2.94 ≤ d * (p - d) / p + 1.06 * d - 3.94 := by
    have h1 : C / 2.94 = (2 * d - 1) * (p + 1) / (4.41 * d) := by
      rw [hC]
      field_simp
      ring
    rw [h1, div_le_iff₀ (by positivity)]
    have h2 : (d * (p - d) / p + 1.06 * d - 3.94) * (4.41 * d) =
        ((d * (p - d) + (1.06 * d - 3.94) * p) * (4.41 * d)) / p := by
      field_simp
      ring
    rw [h2, le_div_iff₀ hp0]
    have h3 : 0 ≤ (2 * d - 1) * ((p - d - 2) * (2 * d + 2 - p)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have h4 : 0 ≤ (p - d - 2) * (d - 7) := mul_nonneg (by linarith) (by linarith)
    have h5 : 0 ≤ (p - d - 2) * (d - 7) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h6 : 0 ≤ (2 * d + 2 - p) * (d - 7) := mul_nonneg (by linarith) (by linarith)
    have h7 : 0 ≤ (2 * d + 2 - p) * (d - 7) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h8 : 0 ≤ (d - 7) ^ 3 := by
      have : 0 ≤ d - 7 := by linarith
      positivity
    nlinarith
  rw [hC1]
  linarith

end Analytic

section Generator

variable {K : Type*} [Field K] [NumberField K]

lemma need_le_log_mahler (x : 𝓞 K) (hx : IntermediateField.adjoin ℚ {(x : K)} = ⊤) (hx0 : x ≠ 0)
    (hroot : ∀ n, 0 < n → (x : K) ^ n ≠ 1) (hd2 : 2 ≤ finrank ℚ K) :
    need (finrank ℚ K) ≤ Real.log (∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1) := by
  set d := finrank ℚ K with hd
  set M := ∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1 with hM
  have hM0 : 0 < M := prod_pos fun σ _ ↦ by positivity
  by_contra! hcon
  
  have hexp : ∀ {r : ℝ}, 0 < r → need d ≤ Real.log r → M ≤ r := fun {r} hr h ↦ by
    have := (hcon.le.trans h)
    exact (Real.log_le_log_iff hM0 hr).mp this
  rcases lt_or_ge d 5 with hd5 | hd5
  · refine hroot 120 (by norm_num) (SmallDegree.pow_eq_one_of_small x hx hx0 ?_)
    obtain h | h : d = 2 ∨ (d = 3 ∨ d = 4) := by omega
    · left
      refine ⟨h, hexp (by norm_num) ?_⟩
      have h1 : ((13 : ℕ) : ℝ) / (66 : ℕ) ≤ Real.log 1.22 :=
        le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
      refine le_trans ?_ h1
      have hl := Real.log_two_gt_d9
      rw [need, h, div_le_div_iff₀ (by push_cast; linarith) (by norm_num)]
      push_cast
      linarith
    · right
      refine ⟨h, hexp (by norm_num) ?_⟩
      have h1 : ((1 : ℕ) : ℝ) / (9 : ℕ) ≤ Real.log 1.12 :=
        le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
      refine le_trans ?_ h1
      have hl : 1 ≤ Real.log (d : ℝ) := by
        have h3 : ((1 : ℕ) : ℝ) / (1 : ℕ) ≤ Real.log 3 :=
          le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
        have h4 : Real.log 3 ≤ Real.log (d : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ d))
        norm_num at h3
        linarith
      have hdR : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
      rw [need, div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      nlinarith
  · 
    have key : ∀ p : ℕ, p.Prime → d + 1 < p →
        (2 * (d : ℝ) - 1) * (p + 1) * need d ≤
          d * Real.log (p / d) + 1.06 * d - 2 - Real.log d → False := by
      intro p hp hpd h
      have h1 := analytic x hx hx0 hroot hp hpd
      rw [← hd, ← hM] at h1
      have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd5
      have hc : 0 < (2 * (d : ℝ) - 1) * (p + 1) := mul_pos (by linarith) (by positivity)
      have h2 := h.trans h1
      exact absurd (le_of_mul_le_mul_left h2 hc) (not_le.mpr hcon)
    obtain h | h | h : d = 5 ∨ d = 6 ∨ 7 ≤ d := by omega
    · refine key 11 (by norm_num) (by omega) ?_
      rw [need, h]
      have h1 : ((37 : ℕ) : ℝ) / (23 : ℕ) ≤ Real.log 5 :=
        le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
      have h2 : Real.log 5 ≤ ((161 : ℕ) : ℝ) / (100 : ℕ) :=
        log_le_of_pow (by norm_num) (by norm_num) (by norm_num)
      have h3 : ((26 : ℕ) : ℝ) / (33 : ℕ) ≤ Real.log (11 / 5) :=
        le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
      push_cast at h1 h2 h3 ⊢
      have h4 : (2 * 5 - 1) * (11 + 1) * (1 / (1.5 * 5 * (1 + Real.log 5))) ≤ (5.53 : ℝ) := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        linarith
      linarith
    · refine key 11 (by norm_num) (by omega) ?_
      rw [need, h]
      have h1 : ((179 : ℕ) : ℝ) / (100 : ℕ) ≤ Real.log 6 :=
        le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
      have h2 : Real.log 6 ≤ ((18 : ℕ) : ℝ) / (10 : ℕ) :=
        log_le_of_pow (by norm_num) (by norm_num) (by norm_num)
      have h3 : ((6 : ℕ) : ℝ) / (10 : ℕ) ≤ Real.log (11 / 6) :=
        le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
      push_cast at h1 h2 h3 ⊢
      have h4 : (2 * 6 - 1) * (11 + 1) * (1 / (1.5 * 6 * (1 + Real.log 6))) ≤ (5.3 : ℝ) := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        linarith
      linarith
    · obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (d + 1) (by omega)
      refine key p hp hp1 ?_
      rw [need]
      refine numeric (by exact_mod_cast h) ?_ ?_
      · exact_mod_cast (by omega : d + 2 ≤ p)
      · exact_mod_cast (by omega : p ≤ 2 * d + 2)

lemma need_le_log_two (d : ℕ) (hd : 0 < d) : need d ≤ Real.log 2 := by
  have hl := Real.log_two_gt_d9
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
  rw [need, div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ d * (1 + Real.log d) := by nlinarith
  nlinarith

lemma need_le_logHeight_of_generator (x : K) (hx : IntermediateField.adjoin ℚ {x} = ⊤) (hx0 : x ≠ 0)
    (hroot : ∀ n, 0 < n → x ^ n ≠ 1) : need (finrank ℚ K) ≤ logHeight₁ x := by
  have hd0 : 0 < finrank ℚ K := finrank_pos
  obtain ⟨n, hn, a, ha, hN⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  have hH := DiscHeight.mulHeight₁_eq_mul x hn ha hN
  set M := ∏ σ : K →+* ℂ, max ‖σ x‖ 1 with hM
  have hM1 : 1 ≤ M := one_le_prod₀ fun σ _ ↦ le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hlogH : logHeight₁ x = Real.log (mulHeight₁ x) := rfl
  have hbig : ∀ {r : ℝ}, 0 < r → r ≤ mulHeight₁ x → Real.log r ≤ logHeight₁ x := fun hr h ↦ by
    rw [hlogH]; exact Real.log_le_log hr h
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · 
    obtain rfl : n = 1 := by omega
    rw [Nat.cast_one, one_mul] at ha hH
    subst ha
    have ha0 : a ≠ 0 := fun h ↦ hx0 (by rw [h]; rfl)
    rcases Nat.lt_or_ge (finrank ℚ K) 2 with hd | hd
    · 
      have hd1 : finrank ℚ K = 1 := by omega
      refine (need_le_log_two _ hd0).trans (hbig (by norm_num) ?_)
      have hN : (Algebra.norm ℤ a).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr ha0)
      
      obtain ⟨q, hq⟩ : ∃ q : ℚ, algebraMap ℚ K q = (a : K) := by
        have h1 := Subalgebra.bot_eq_top_of_finrank_eq_one hd1
        have h2 : (a : K) ∈ (⊥ : Subalgebra ℚ K) := by rw [h1]; trivial
        exact Algebra.mem_bot.mp h2
      have hqint : IsIntegral ℤ q := by
        have h3 : IsIntegral ℤ (algebraMap ℚ K q) := by rw [hq]; exact a.isIntegral_coe
        exact isIntegral_algebraMap_iff.mp h3
      obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqint
      have hma : (a : K) = (m : K) := by
        rw [← hq, ← hm]
        simp
      have hm2 : 2 ≤ |m| := by
        by_contra! hcon
        have : m = 0 ∨ m = 1 ∨ m = -1 := by
          rw [abs_lt] at hcon
          omega
        rcases this with h | h | h
        · rw [h, Int.cast_zero] at hma
          exact hx0 hma
        · exact hroot 1 one_pos (by rw [hma, h]; simp)
        · exact hroot 2 two_pos (by rw [hma, h]; simp)
      have hnorm : ∀ σ : K →+* ℂ, max ‖σ (a : K)‖ 1 = ((|m| : ℤ) : ℝ) := fun σ ↦ by
        rw [hma, map_intCast, Complex.norm_intCast, ← Int.cast_abs]
        refine max_eq_left ?_
        exact_mod_cast (by omega : (1 : ℤ) ≤ |m|)
      rw [hH, hM]
      simp only [hnorm, prod_const, card_univ, Embeddings.card, hd1, pow_one]
      exact_mod_cast hm2
    · have h1 := need_le_log_mahler a hx ha0 hroot hd
      refine h1.trans (hbig hM0 ?_)
      exact hH.ge
  · 
    refine (need_le_log_two _ hd0).trans (hbig (by norm_num) ?_)
    rw [hH]
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith

end Generator

section Final

variable {K : Type*} [Field K] [NumberField K]

theorem need_le_logHeight (x : K) (hx0 : x ≠ 0) (hroot : ∀ n, 0 < n → x ^ n ≠ 1) :
    need (finrank ℚ K) ≤ logHeight₁ x := by
  set E := IntermediateField.adjoin ℚ {x} with hE
  let y : E := IntermediateField.AdjoinSimple.gen ℚ x
  have hy : (y : K) = x := IntermediateField.AdjoinSimple.coe_gen ℚ x
  have hgen : IntermediateField.adjoin ℚ {y} = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top, hy]
  have hy0 : y ≠ 0 := fun h ↦ hx0 (by rw [← hy, h]; rfl)
  have h1 := need_le_logHeight_of_generator y hgen hy0 fun n hn h ↦ hroot n hn (by
    rw [← hy]
    have := congrArg Subtype.val h
    simpa using this)
  have h2 := HeightBaseChange.logHeight₁_ringHom' (algebraMap E K) y
  have h3 : algebraMap E K y = x := hy
  rw [h3] at h2
  set d := finrank ℚ E with hd
  set D := finrank ℚ K with hD
  have hd0 : 0 < d := finrank_pos
  have hdD : d ≤ D := by
    rw [hd, hD, ← finrank_mul_finrank ℚ E K]
    exact Nat.le_mul_of_pos_right _ finrank_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdDR : (d : ℝ) ≤ D := by exact_mod_cast hdD
  have hDR : (0 : ℝ) < D := hdR.trans_le hdDR
  have hl : Real.log (d : ℝ) ≤ Real.log (D : ℝ) := Real.log_le_log hdR hdDR
  have hl0 : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
  have hmono : need D ≤ need d := by
    rw [need, need]
    refine one_div_le_one_div_of_le (by positivity) ?_
    gcongr
  have hn0 : 0 ≤ need d := by rw [need]; positivity
  have hyh : need D ≤ logHeight₁ y := hmono.trans h1
  have hyh0 : 0 ≤ logHeight₁ y := hn0.trans h1
  have h4 : logHeight₁ x = D * logHeight₁ y / d := by
    rw [eq_div_iff hdR.ne']
    linarith
  rw [h4, le_div_iff₀ hdR]
  nlinarith

theorem one_div_max_le (σ : K →+* ℂ) (x : K) (ℓ : ℂ) (hℓ : Complex.exp ℓ = σ x) (hℓ0 : ℓ ≠ 0) :
    1 / max (logHeight₁ x) ‖ℓ‖ ≤ 1.5 * finrank ℚ K * Real.log (Real.exp 1 * finrank ℚ K) := by
  have hx0 : x ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hℓ
    exact Complex.exp_ne_zero _ hℓ
  have hD0 : 0 < finrank ℚ K := finrank_pos
  have hDR : (0 : ℝ) < finrank ℚ K := by exact_mod_cast hD0
  have hl0 : 0 ≤ Real.log (finrank ℚ K : ℝ) := Real.log_natCast_nonneg _
  have hmain : need (finrank ℚ K) ≤ max (logHeight₁ x) ‖ℓ‖ := by
    by_cases hroot : ∃ n, 0 < n ∧ x ^ n = 1
    · obtain ⟨n, hn, hx⟩ := hroot
      exact (root_of_unity σ x ℓ hℓ hℓ0 hn hx).trans (le_max_right _ _)
    · push Not at hroot
      exact (need_le_logHeight x hx0 fun n hn ↦ hroot n hn).trans (le_max_left _ _)
  have hneed : 0 < need (finrank ℚ K) := by rw [need]; positivity
  have hlog : Real.log (Real.exp 1 * finrank ℚ K) = 1 + Real.log (finrank ℚ K : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hDR.ne', Real.log_exp]
  rw [hlog]
  calc 1 / max (logHeight₁ x) ‖ℓ‖ ≤ 1 / need (finrank ℚ K) := one_div_le_one_div_of_le hneed hmain
    _ = 1.5 * finrank ℚ K * (1 + Real.log (finrank ℚ K : ℝ)) := by rw [need, one_div_one_div]

end Final

end Matveev.MahlerBound
end
