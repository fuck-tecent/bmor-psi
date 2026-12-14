import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.House

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/AuxFunction.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial

namespace Matveev.Baker

abbrev Idx (N : ℕ) := ℕ × (Fin N → ℕ) × ℕ

structure Data (N : ℕ) where
  ℓ : Fin N → ℂ
  β : Fin N → ℂ
  β₀ : ℂ

variable {N : ℕ} (D : Data N)

namespace Data

def γ (j : Idx N) (r : Fin N) : ℂ := j.2.1 r + j.2.2 * D.β r

def c (j : Idx N) : ℂ := j.2.2 * D.β₀

def W (j : Idx N) : ℂ := D.c j + ∑ r, D.γ j r * D.ℓ r

noncomputable def P (j : Idx N) (m : Fin N → ℕ) : ℂ := ∏ r, (D.γ j r * D.ℓ r) ^ m r

end Data

noncomputable def Q {R : Type*} [CommRing R] (c : R) (k : ℕ) : ℕ → R[X]
  | 0 => X ^ k
  | m + 1 => derivative (Q c k m) + C c * Q c k m

namespace Data

noncomputable def term (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  (Q (D.c j) j.1 m₀).eval z * D.P j m * Complex.exp (z * D.W j)

noncomputable def f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ S, p j * D.term j m₀ m z

lemma P_add_single (j : Idx N) (m : Fin N → ℕ) (r : Fin N) :
    D.P j (m + Pi.single r 1) = D.P j m * (D.γ j r * D.ℓ r) := by
  classical
  simp only [P, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single r (fun s _ hs ↦ by simp [hs]) (by simp)]
  simp

lemma sum_term_add_single (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    ∑ r, D.term j m₀ (m + Pi.single r 1) z =
      (Q (D.c j) j.1 m₀).eval z * D.P j m * Complex.exp (z * D.W j) *
        ∑ r, D.γ j r * D.ℓ r := by
  simp only [term, P_add_single]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

theorem hasDerivAt_term (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.term j m₀ m)
      (D.term j (m₀ + 1) m z + ∑ r, D.term j m₀ (m + Pi.single r 1) z) z := by
  have h1 := (Q (D.c j) j.1 m₀).hasDerivAt z
  have h2 : HasDerivAt (fun z ↦ Complex.exp (z * D.W j))
      (Complex.exp (z * D.W j) * (1 * D.W j)) z :=
    ((hasDerivAt_id z).mul_const (D.W j)).cexp
  refine ((h1.mul_const (D.P j m)).mul h2).congr_deriv ?_
  rw [sum_term_add_single]
  simp only [term, Q, eval_add, eval_mul, eval_C, W]
  ring

theorem hasDerivAt_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.f S p m₀ m)
      (D.f S p (m₀ + 1) m z + ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z := by
  have h := HasDerivAt.fun_sum (u := S) fun j _ ↦ (D.hasDerivAt_term j m₀ m z).const_mul (p j)
  refine h.congr_deriv ?_
  simp only [f, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem differentiable_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) :
    Differentiable ℂ (D.f S p m₀ m) :=
  fun z ↦ (D.hasDerivAt_f S p m₀ m z).differentiableAt

theorem deriv_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) :
    deriv (D.f S p m₀ m) =
      fun z ↦ D.f S p (m₀ + 1) m z + ∑ r, D.f S p m₀ (m + Pi.single r 1) z :=
  funext fun z ↦ (D.hasDerivAt_f S p m₀ m z).deriv

lemma sum_add_single (m : Fin N → ℕ) (r : Fin N) :
    ∑ s, (m + Pi.single r 1 : Fin N → ℕ) s = ∑ s, m s + 1 := by
  simp [Finset.sum_add_distrib, Finset.sum_pi_single']

theorem iteratedDeriv_f_eq_zero (S : Finset (Idx N)) (p : Idx N → ℂ) {z : ℂ} {T : ℕ}
    (h : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T → D.f S p m₀ m z = 0) :
    ∀ k m₀ (m : Fin N → ℕ), k + (m₀ + ∑ r, m r) ≤ T →
      iteratedDeriv k (D.f S p m₀ m) z = 0 := by
  intro k
  induction k with
  | zero =>
    intro m₀ m hk
    rw [iteratedDeriv_zero]
    exact h m₀ m (by omega)
  | succ k ih =>
    intro m₀ m hk
    have hcd : ∀ m₀' (m' : Fin N → ℕ), ContDiffAt ℂ k (D.f S p m₀' m') z := fun _ _ ↦
      (Differentiable.contDiff (D.differentiable_f S p _ _)).contDiffAt
    have hsumd : ContDiffAt ℂ k (fun z ↦ ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z :=
      (Differentiable.contDiff
        (Differentiable.fun_sum fun r _ ↦ D.differentiable_f S p _ _)).contDiffAt
    rw [iteratedDeriv_succ', D.deriv_f]
    change iteratedDeriv k
      (D.f S p (m₀ + 1) m + fun z ↦ ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z = 0
    rw [iteratedDeriv_add (hcd _ _) hsumd, iteratedDeriv_fun_sum fun r _ ↦ hcd _ _,
      ih (m₀ + 1) m (by omega), zero_add]
    refine Finset.sum_eq_zero fun r _ ↦ ih m₀ _ ?_
    rw [sum_add_single]
    omega

end Data

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/AuxGen.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial

namespace Matveev.Baker

section QP

variable {R : Type*} [CommRing R]

noncomputable def QP (c : R) (F : R[X]) : ℕ → R[X]
  | 0 => F
  | m + 1 => derivative (QP c F m) + C c * QP c F m

lemma QP_X_pow (c : R) (k : ℕ) : ∀ m, QP c (X ^ k) m = Q c k m
  | 0 => rfl
  | m + 1 => by simp only [QP, Q, QP_X_pow c k m]

lemma QP_map {S : Type*} [CommRing S] (φ : R →+* S) (c : R) (F : R[X]) :
    ∀ m, (QP c F m).map φ = QP (φ c) (F.map φ) m
  | 0 => rfl
  | m + 1 => by
    simp only [QP, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
      QP_map φ c F m]

theorem QP_eq_sum (c : R) (F : R[X]) (m : ℕ) :
    QP c F m = ∑ μ ∈ Finset.range (m + 1),
      C ((m.choose μ : R) * c ^ (m - μ)) * derivative^[μ] F := by
  induction m with
  | zero => simp [QP]
  | succ m ih =>
    rw [QP, ih, derivative_sum, Finset.mul_sum]
    simp only [derivative_C_mul, ← Function.iterate_succ_apply' derivative]

    have h1 : ∀ μ ∈ Finset.range (m + 1),
        C ((((m + 1).choose (μ + 1) : ℕ) : R) * c ^ (m + 1 - (μ + 1))) *
            derivative^[μ + 1] F =
          C ((m.choose μ : R) * c ^ (m - μ)) * derivative^[μ + 1] F +
          C ((m.choose (μ + 1) : R) * c ^ (m - μ)) * derivative^[μ + 1] F := by
      intro μ _
      rw [Nat.choose_succ_succ', Nat.add_sub_add_right, ← add_mul, ← C_add]
      congr 2
      push_cast
      ring
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_congr rfl h1, Finset.sum_add_distrib, add_assoc]
    congr 1

    conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    conv_lhs => rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, map_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero, Function.iterate_zero_apply, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμ' : μ < m := Finset.mem_range.mp hμ
      rw [show m - μ = m - (μ + 1) + 1 by omega, pow_succ, ← mul_assoc, ← C_mul]
      congr 2
      ring
    · rw [← mul_assoc, ← C_mul, pow_succ, mul_comm c]

end QP

namespace Data

variable {N : ℕ} (D : Data N) {ι : Type*} (S : Finset ι) (p : ι → ℂ) (F : ι → Polynomial ℂ)
  (lam : ι → (Fin N → ℕ) × ℕ)

noncomputable def termG (i : ι) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  (QP (D.c (0, lam i)) (F i) m₀).eval z * D.P (0, lam i) m * Complex.exp (z * D.W (0, lam i))

noncomputable def fG (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ S, p i * D.termG F lam i m₀ m z

theorem hasDerivAt_termG (i : ι) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.termG F lam i m₀ m)
      (D.termG F lam i (m₀ + 1) m z + ∑ r, D.termG F lam i m₀ (m + Pi.single r 1) z) z := by
  have h1 := (QP (D.c (0, lam i)) (F i) m₀).hasDerivAt z
  have h2 : HasDerivAt (fun z ↦ Complex.exp (z * D.W (0, lam i)))
      (Complex.exp (z * D.W (0, lam i)) * (1 * D.W (0, lam i))) z :=
    ((hasDerivAt_id z).mul_const (D.W (0, lam i))).cexp
  refine ((h1.mul_const (D.P (0, lam i) m)).mul h2).congr_deriv ?_
  have hsum : ∑ r, D.termG F lam i m₀ (m + Pi.single r 1) z =
      (QP (D.c (0, lam i)) (F i) m₀).eval z * D.P (0, lam i) m *
        Complex.exp (z * D.W (0, lam i)) * ∑ r, D.γ (0, lam i) r * D.ℓ r := by
    simp only [termG, P_add_single]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum]
  simp only [termG, QP, eval_add, eval_mul, eval_C, W]
  ring

theorem hasDerivAt_fG (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.fG S p F lam m₀ m)
      (D.fG S p F lam (m₀ + 1) m z + ∑ r, D.fG S p F lam m₀ (m + Pi.single r 1) z) z := by
  have h := HasDerivAt.fun_sum (u := S) fun i _ ↦
    (D.hasDerivAt_termG F lam i m₀ m z).const_mul (p i)
  refine h.congr_deriv ?_
  simp only [fG, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem differentiable_fG (m₀ : ℕ) (m : Fin N → ℕ) : Differentiable ℂ (D.fG S p F lam m₀ m) :=
  fun z ↦ (D.hasDerivAt_fG S p F lam m₀ m z).differentiableAt

theorem deriv_fG (m₀ : ℕ) (m : Fin N → ℕ) :
    deriv (D.fG S p F lam m₀ m) =
      fun z ↦ D.fG S p F lam (m₀ + 1) m z + ∑ r, D.fG S p F lam m₀ (m + Pi.single r 1) z :=
  funext fun z ↦ (D.hasDerivAt_fG S p F lam m₀ m z).deriv

lemma iteratedDeriv_succ_fG (k m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    iteratedDeriv (k + 1) (D.fG S p F lam m₀ m) z =
      iteratedDeriv k (D.fG S p F lam (m₀ + 1) m) z +
        ∑ r, iteratedDeriv k (D.fG S p F lam m₀ (m + Pi.single r 1)) z := by
  have hcd : ∀ m₀' (m' : Fin N → ℕ), ContDiffAt ℂ k (D.fG S p F lam m₀' m') z := fun _ _ ↦
    (Differentiable.contDiff (D.differentiable_fG S p F lam _ _)).contDiffAt
  have hsumd : ContDiffAt ℂ k (fun z ↦ ∑ r, D.fG S p F lam m₀ (m + Pi.single r 1) z) z :=
    (Differentiable.contDiff
      (Differentiable.fun_sum fun r _ ↦ D.differentiable_fG S p F lam _ _)).contDiffAt
  rw [iteratedDeriv_succ', D.deriv_fG]
  change iteratedDeriv k
    (D.fG S p F lam (m₀ + 1) m + fun z ↦ ∑ r, D.fG S p F lam m₀ (m + Pi.single r 1) z) z = _
  rw [iteratedDeriv_add (hcd _ _) hsumd, iteratedDeriv_fun_sum fun r _ ↦ hcd _ _]

theorem iteratedDeriv_fG_eq_zero {z : ℂ} {T : ℕ}
    (h : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T → D.fG S p F lam m₀ m z = 0) :
    ∀ k m₀ (m : Fin N → ℕ), k + (m₀ + ∑ r, m r) ≤ T →
      iteratedDeriv k (D.fG S p F lam m₀ m) z = 0 := by
  intro k
  induction k with
  | zero =>
    intro m₀ m hk
    rw [iteratedDeriv_zero]
    exact h m₀ m (by omega)
  | succ k ih =>
    intro m₀ m hk
    rw [iteratedDeriv_succ_fG, ih (m₀ + 1) m (by omega), zero_add]
    refine Finset.sum_eq_zero fun r _ ↦ ih m₀ _ ?_
    rw [sum_add_single]
    omega

theorem norm_iteratedDeriv_fG_le {z : ℂ} {T : ℕ} {ε : ℝ}
    (h : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T → ‖D.fG S p F lam m₀ m z‖ ≤ ε) :
    ∀ k m₀ (m : Fin N → ℕ), k + (m₀ + ∑ r, m r) ≤ T →
      ‖iteratedDeriv k (D.fG S p F lam m₀ m) z‖ ≤ ((N : ℝ) + 1) ^ k * ε := by
  intro k
  induction k with
  | zero =>
    intro m₀ m hk
    rw [iteratedDeriv_zero, pow_zero, one_mul]
    exact h m₀ m (by omega)
  | succ k ih =>
    intro m₀ m hk
    rw [iteratedDeriv_succ_fG]
    refine (norm_add_le _ _).trans ?_
    have h1 := ih (m₀ + 1) m (by omega)
    have h2 : ‖∑ r, iteratedDeriv k (D.fG S p F lam m₀ (m + Pi.single r 1)) z‖ ≤
        N * (((N : ℝ) + 1) ^ k * ε) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r, ‖iteratedDeriv k (D.fG S p F lam m₀ (m + Pi.single r 1)) z‖
          ≤ ∑ _r : Fin N, ((N : ℝ) + 1) ^ k * ε :=
            Finset.sum_le_sum fun r _ ↦ ih m₀ _ (by rw [sum_add_single]; omega)
        _ = N * (((N : ℝ) + 1) ^ k * ε) := by simp
    calc ‖iteratedDeriv k (D.fG S p F lam (m₀ + 1) m) z‖ +
          ‖∑ r, iteratedDeriv k (D.fG S p F lam m₀ (m + Pi.single r 1)) z‖
        ≤ ((N : ℝ) + 1) ^ k * ε + N * (((N : ℝ) + 1) ^ k * ε) := add_le_add h1 h2
      _ = ((N : ℝ) + 1) ^ (k + 1) * ε := by ring

end Data

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Values.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial

namespace Matveev.Baker

lemma Q_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (k : ℕ) :
    ∀ m, (Q c k m).map φ = Q (φ c) k m
  | 0 => by simp [Q]
  | m + 1 => by
    simp only [Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
      Q_map φ c k m]

structure AlgData (K : Type*) [Field K] (N : ℕ) where
  α : Fin N → K
  αn : K
  β : Fin N → K
  β₀ : K

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N) (σ : K →+* ℂ)

namespace AlgData

def toData (ℓ : Fin N → ℂ) : Data N := ⟨ℓ, fun r ↦ σ (A.β r), σ A.β₀⟩

def γ (j : Idx N) (r : Fin N) : K := j.2.1 r + j.2.2 * A.β r

noncomputable def τ (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  (Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) * (∏ r, A.γ j r ^ m r) *
    ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2))

noncomputable def ξ (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  ∑ j ∈ S, (p j : K) * A.τ j m₀ m l

variable {A σ}
variable {ℓ : Fin N → ℂ} {ℓn : ℂ} (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
  (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
include hℓ hℓn hrel

omit hℓ hℓn in

lemma W_eq (j : Idx N) : (A.toData σ ℓ).W j = ∑ r, (j.2.1 r : ℂ) * ℓ r + j.2.2 * ℓn := by
  simp only [Data.W, Data.c, Data.γ, toData, hrel, add_mul, Finset.sum_add_distrib, mul_add,
    Finset.mul_sum]
  have : ∀ r, (j.2.2 : ℂ) * σ (A.β r) * ℓ r = j.2.2 * (σ (A.β r) * ℓ r) := fun r ↦ by ring
  simp only [this]
  ring

lemma exp_natCast_mul_W (j : Idx N) (l : ℕ) :
    Complex.exp ((l : ℂ) * (A.toData σ ℓ).W j) =
      σ ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) := by
  rw [W_eq hrel, mul_add, Complex.exp_add, Finset.mul_sum, Complex.exp_sum, map_mul,
    map_prod, map_pow]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [map_pow, ← hℓ r, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  · rw [← hℓn, ← Complex.exp_nat_mul]
    push_cast
    ring_nf

omit hℓ hℓn hrel in
lemma γ_toData (j : Idx N) (r : Fin N) : (A.toData σ ℓ).γ j r = σ (A.γ j r) := by
  simp [Data.γ, γ, toData]

theorem term_natCast (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).term j m₀ m l = (∏ r, ℓ r ^ m r) * σ (A.τ j m₀ m l) := by
  have hc : (A.toData σ ℓ).c j = σ (j.2.2 * A.β₀) := by simp [Data.c, toData]
  have hQ : (Q ((A.toData σ ℓ).c j) j.1 m₀).eval (l : ℂ) =
      σ ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) := by
    rw [hc, ← Q_map, ← map_natCast σ l, eval_map_apply]
  have hP : (A.toData σ ℓ).P j m = σ (∏ r, A.γ j r ^ m r) * ∏ r, ℓ r ^ m r := by
    simp only [Data.P, γ_toData, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    rfl
  rw [Data.term, hQ, hP, exp_natCast_mul_W hℓ hℓn hrel, τ]
  simp only [map_mul]
  ring

theorem f_natCast (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l =
      (∏ r, ℓ r ^ m r) * σ (A.ξ S p m₀ m l) := by
  simp only [Data.f, term_natCast hℓ hℓn hrel, ξ, map_sum, map_mul, map_intCast,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem f_natCast_eq_zero_iff (hℓ0 : ∀ r, ℓ r ≠ 0) (S : Finset (Idx N)) (p : Idx N → ℤ)
    (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l = 0 ↔ A.ξ S p m₀ m l = 0 := by
  rw [f_natCast hℓ hℓn hrel, mul_eq_zero, map_eq_zero]
  exact or_iff_right (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hℓ0 r))

end AlgData

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/ValuesGen.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N) {ι : Type*} (S : Finset ι)
  (p : ι → ℤ) (F : ι → Polynomial K) (lam : ι → (Fin N → ℕ) × ℕ)

noncomputable def τG (i : ι) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  (QP ((lam i).2 * A.β₀) (F i) m₀).eval (l : K) * (∏ r, A.γ (0, lam i) r ^ m r) *
    ((∏ r, A.α r ^ (l * (lam i).1 r)) * A.αn ^ (l * (lam i).2))

noncomputable def ξG (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  ∑ i ∈ S, (p i : K) * A.τG F lam i m₀ m l

variable {A} {σ : K →+* ℂ} {ℓ : Fin N → ℂ} {ℓn : ℂ}

lemma W_eq_gen (lam' : (Fin N → ℕ) × ℕ) :
    (A.toData σ ℓ).W (0, lam') =
      ∑ r, (lam'.1 r : ℂ) * ℓ r + lam'.2 * (σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) := by
  simp only [Data.W, Data.c, Data.γ, toData, add_mul, Finset.sum_add_distrib, mul_add,
    Finset.mul_sum]
  have : ∀ r, (lam'.2 : ℂ) * σ (A.β r) * ℓ r = lam'.2 * (σ (A.β r) * ℓ r) := fun r ↦ by ring
  simp only [this]
  ring

lemma norm_W_le_of_logs {L : ℕ} {Bℓ : ℝ} (hℓc : ∀ r, ‖ℓ r‖ ≤ Bℓ)
    (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ) {lam' : (Fin N → ℕ) × ℕ}
    (hlam : (∀ r, lam'.1 r ≤ L) ∧ lam'.2 ≤ L) :
    ‖(A.toData σ ℓ).W (0, lam')‖ ≤ (N + 1) * L * Bℓ := by
  have hB0 : 0 ≤ Bℓ := (norm_nonneg _).trans hlt
  rw [W_eq_gen]
  refine (norm_add_le _ _).trans ?_
  have hs : ‖∑ r, (lam'.1 r : ℂ) * ℓ r‖ ≤ N * (L * Bℓ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖(lam'.1 r : ℂ) * ℓ r‖ ≤ ∑ _r : Fin N, (L : ℝ) * Bℓ := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul (by exact_mod_cast hlam.1 r) (hℓc r) (norm_nonneg _)
            (Nat.cast_nonneg _)
      _ = N * (L * Bℓ) := by simp
  have hn : ‖(lam'.2 : ℂ) * (σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)‖ ≤ L * Bℓ := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast hlam.2) hlt (norm_nonneg _) (Nat.cast_nonneg _)
  nlinarith

variable (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
include hℓ hℓn

lemma exp_natCast_mul_W_gen (lam' : (Fin N → ℕ) × ℕ) (l : ℕ) :
    Complex.exp ((l : ℂ) * (A.toData σ ℓ).W (0, lam')) =
      σ ((∏ r, A.α r ^ (l * lam'.1 r)) * A.αn ^ (l * lam'.2)) *
        Complex.exp ((l : ℂ) * lam'.2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) := by
  rw [W_eq_gen, map_mul, map_prod, map_pow, ← hℓn]
  have hα : ∀ r, σ (A.α r) ^ (l * lam'.1 r) = Complex.exp ((l : ℂ) * (lam'.1 r * ℓ r)) := by
    intro r
    rw [← hℓ r, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hαn : Complex.exp ℓn ^ (l * lam'.2) = Complex.exp ((l : ℂ) * (lam'.2 * ℓn)) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  simp only [map_pow, hα, hαn, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [← Finset.mul_sum]
  ring

omit hℓ hℓn in
lemma QP_eval_natCast (lam' : (Fin N → ℕ) × ℕ) (Fi : Polynomial K) (m₀ l : ℕ) :
    (QP ((A.toData σ ℓ).c (0, lam')) (Fi.map σ) m₀).eval (l : ℂ) =
      σ ((QP (lam'.2 * A.β₀) Fi m₀).eval (l : K)) := by
  have hc : (A.toData σ ℓ).c (0, lam') = σ (lam'.2 * A.β₀) := by simp [Data.c, toData]
  rw [hc, ← QP_map, ← map_natCast σ l, eval_map_apply]

omit S p in

theorem termG_natCast_eq (i : ι) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).termG (fun i ↦ (F i).map σ) lam i m₀ m l =
      (∏ r, ℓ r ^ m r) * σ (A.τG F lam i m₀ m l) *
        Complex.exp ((l : ℂ) * (lam i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) := by
  have hP : (A.toData σ ℓ).P (0, lam i) m = σ (∏ r, A.γ (0, lam i) r ^ m r) * ∏ r, ℓ r ^ m r := by
    simp only [Data.P, γ_toData, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    rfl
  rw [Data.termG, QP_eval_natCast, hP, exp_natCast_mul_W_gen hℓ hℓn, τG]
  simp only [map_mul]
  ring

theorem fG_natCast_eq (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).fG S (fun i ↦ (p i : ℂ)) (fun i ↦ (F i).map σ) lam m₀ m l =
      (∏ r, ℓ r ^ m r) * σ (A.ξG S p F lam m₀ m l) +
        ∑ i ∈ S, (p i : ℂ) * ((∏ r, ℓ r ^ m r) * σ (A.τG F lam i m₀ m l)) *
          (Complex.exp ((l : ℂ) * (lam i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) - 1) := by
  have hterm := fun i (_ : i ∈ S) ↦ termG_natCast_eq F lam hℓ hℓn i m₀ m l
  rw [Data.fG, Finset.sum_congr rfl fun i hi ↦ by rw [hterm i hi], ξG, map_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_intCast]
  ring

theorem norm_fG_natCast_sub_le (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ)
    (hz : ∀ i ∈ S, ‖(l : ℂ) * (lam i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)‖ ≤ 1) :
    ‖(A.toData σ ℓ).fG S (fun i ↦ (p i : ℂ)) (fun i ↦ (F i).map σ) lam m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG S p F lam m₀ m l)‖ ≤
      ∑ i ∈ S, ‖(p i : ℂ)‖ * ‖(∏ r, ℓ r ^ m r) * σ (A.τG F lam i m₀ m l)‖ *
        (2 * ‖(l : ℂ) * (lam i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)‖) := by
  rw [fG_natCast_eq S p F lam hℓ hℓn, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_mul]
  gcongr
  exact Complex.norm_exp_sub_one_le (hz i hi)

end Matveev.Baker.AlgData

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/QFormula.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial

namespace Matveev.Baker

variable {R : Type*} [CommRing R]

theorem Q_eq_sum (c : R) (k m : ℕ) :
    Q c k m = ∑ μ ∈ Finset.range (m + 1),
      C (((m.choose μ * k.descFactorial μ : ℕ) : R) * c ^ (m - μ)) * X ^ (k - μ) := by
  induction m with
  | zero => simp [Q]
  | succ m ih =>
    rw [Q, ih, derivative_sum, Finset.mul_sum]
    simp only [derivative_C_mul_X_pow]

    have h1 : ∀ μ ∈ Finset.range (m + 1),
        C ((((m + 1).choose (μ + 1) * k.descFactorial (μ + 1) : ℕ) : R) * c ^ (m + 1 - (μ + 1)))
            * X ^ (k - (μ + 1)) =
          C ((((m.choose μ * k.descFactorial μ : ℕ) : R) * c ^ (m - μ)) * ((k - μ : ℕ) : R))
            * X ^ (k - μ - 1) +
          C (((m.choose (μ + 1) * k.descFactorial (μ + 1) : ℕ) : R) * c ^ (m - μ))
            * X ^ (k - (μ + 1)) := by
      intro μ _
      rw [show k - μ - 1 = k - (μ + 1) by omega, Nat.choose_succ_succ', Nat.add_sub_add_right,
        ← add_mul, ← C_add]
      congr 2
      rw [Nat.descFactorial_succ]
      push_cast
      ring
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_congr rfl h1, Finset.sum_add_distrib, add_assoc]
    congr 1

    conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    conv_lhs => rw [Finset.sum_range_succ']
    simp only [zero_mul, Nat.cast_zero, map_zero, Nat.choose_zero_right,
      Nat.descFactorial_zero, Nat.sub_zero, mul_one, Nat.cast_one, one_mul, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμ' : μ < m := Finset.mem_range.mp hμ
      rw [show m - μ = m - (μ + 1) + 1 by omega, pow_succ, ← mul_assoc, ← C_mul]
      congr 2
      ring
    · rw [← mul_assoc, ← C_mul, pow_succ, mul_comm c]

theorem eval_Q (c x : R) (k m : ℕ) : (Q c k m).eval x =
    ∑ μ ∈ Finset.range (m + 1),
      ((m.choose μ * k.descFactorial μ : ℕ) : R) * c ^ (m - μ) * x ^ (k - μ) := by
  simp [Q_eq_sum, eval_finsetSum]

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Extraction.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial

namespace Matveev.Baker

theorem norm_coeff_prod_X_sub_C_le (s : Multiset ℂ) (n : ℕ) :
    ‖((s.map fun a ↦ X - C a).prod).coeff n‖ ≤ (s.map fun a ↦ 1 + ‖a‖).prod := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    have hprod : 0 ≤ (s.map fun a ↦ 1 + ‖a‖).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx; positivity
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, sub_mul,
      coeff_sub, coeff_C_mul]
    cases n with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      nlinarith [ih 0, norm_nonneg a, norm_nonneg ((s.map fun a ↦ X - C a).prod.coeff 0)]
    | succ n =>
      rw [coeff_X_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [ih n, ih (n + 1), norm_nonneg a]

theorem eval_iterate_derivative_prod_X_sub_C_eq_zero (s : Multiset ℂ) {a : ℂ} {m : ℕ}
    (hm : m < s.count a) : (derivative^[m] ((s.map fun b ↦ X - C b).prod)).eval a = 0 := by
  classical
  refine isRoot_iterate_derivative_of_lt_rootMultiplicity ?_
  rwa [← count_roots, roots_multiset_prod_X_sub_C]

theorem eval_iterate_derivative_X_sub_C_pow_mul (a : ℂ) (m : ℕ) :
    ∀ g : ℂ[X], (derivative^[m] ((X - C a) ^ m * g)).eval a = m.factorial * g.eval a := by
  induction m with
  | zero => intro g; simp
  | succ m ih =>
    intro g
    have hd : derivative ((X - C a) ^ (m + 1) * g) =
        (X - C a) ^ m * (C ((m + 1 : ℕ) : ℂ) * g + (X - C a) * derivative g) := by
      rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
        mul_one, Nat.add_sub_cancel]
      ring
    rw [Function.iterate_succ_apply, hd, ih]
    simp [Nat.factorial_succ]
    ring

theorem eval_Q_zero (c : ℂ) (k n : ℕ) :
    (Q c k n).eval 0 = (derivative^[k] (X ^ n : ℂ[X])).eval c := by
  rw [eval_Q, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_pow, eval_X, eval_natCast]
  rcases le_or_gt k n with hkn | hkn
  · rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self,
        Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; ring
    · intro μ _ hμ
      rcases lt_or_gt_of_ne hμ with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkn, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hμ' : μ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    rw [zero_pow (by omega), mul_zero]

theorem iteratedDeriv_sum_pow_mul_exp {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ)
    (c : ι → ℂ) : ∀ n, iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) =
      fun z ↦ ∑ i ∈ S, p i * ((Q (c i) (k i) n).eval z * Complex.exp (z * c i)) := by
  intro n
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    funext z
    simp [Q]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h : ∀ i ∈ S, HasDerivAt (fun z ↦ p i * ((Q (c i) (k i) n).eval z * Complex.exp (z * c i)))
        (p i * ((Q (c i) (k i) (n + 1)).eval z * Complex.exp (z * c i))) z := fun i _ ↦ by
      have h1 := (Q (c i) (k i) n).hasDerivAt z
      have h2 : HasDerivAt (fun z ↦ Complex.exp (z * c i))
          (Complex.exp (z * c i) * (1 * c i)) z := ((hasDerivAt_id z).mul_const (c i)).cexp
      refine ((h1.mul h2).const_mul (p i)).congr_deriv ?_
      simp only [Q, eval_add, eval_mul, eval_C]
      ring
    exact (HasDerivAt.fun_sum h).deriv

theorem sum_coeff_iteratedDeriv {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ)
    (c : ι → ℂ) (W : ℂ[X]) :
    ∑ n ∈ Finset.range (W.natDegree + 1), W.coeff n *
        iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) 0 =
      ∑ i ∈ S, p i * (derivative^[k i] W).eval (c i) := by
  simp only [iteratedDeriv_sum_pow_mul_exp, zero_mul, Complex.exp_zero, mul_one, eval_Q_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [W.as_sum_range_C_mul_X_pow]
  rw [iterate_derivative_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C]
  ring

def extractRoots (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) : Multiset ℂ :=
  Multiset.replicate k₀ c₀ + (k₀ + 1) • Ψ.val

noncomputable def extractPoly (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) : ℂ[X] :=
  ((extractRoots c₀ k₀ Ψ).map fun a ↦ X - C a).prod

lemma card_extractRoots (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    Multiset.card (extractRoots c₀ k₀ Ψ) = k₀ + (k₀ + 1) * Ψ.card := by
  simp [extractRoots]

lemma natDegree_extractPoly (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    (extractPoly c₀ k₀ Ψ).natDegree = k₀ + (k₀ + 1) * Ψ.card := by
  rw [extractPoly, natDegree_multiset_prod_X_sub_C_eq_card, card_extractRoots]

lemma count_extractRoots_of_mem {c₀ : ℂ} {k₀ : ℕ} {Ψ : Finset ℂ} {ψ : ℂ} (hψ : ψ ∈ Ψ)
    (hne : ψ ≠ c₀) : (extractRoots c₀ k₀ Ψ).count ψ = k₀ + 1 := by
  classical
  simp [extractRoots, Multiset.count_replicate, Ne.symm hne, Multiset.count_nsmul,
    Multiset.count_eq_one_of_mem Ψ.nodup hψ]

lemma count_extractRoots_self (c₀ : ℂ) (k₀ : ℕ) {Ψ : Finset ℂ} (hc₀ : c₀ ∉ Ψ) :
    (extractRoots c₀ k₀ Ψ).count c₀ = k₀ := by
  classical
  rw [extractRoots, Multiset.count_add, Multiset.count_replicate_self, Multiset.count_nsmul,
    Multiset.count_eq_zero_of_notMem (by simpa using hc₀), mul_zero, add_zero]

lemma extractPoly_eq (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    extractPoly c₀ k₀ Ψ = (X - C c₀) ^ k₀ * ((Ψ.val.map fun a ↦ X - C a).prod) ^ (k₀ + 1) := by
  simp [extractPoly, extractRoots, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem extraction {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ) (c : ι → ℂ) {i₀ : ι}
    (hi₀ : i₀ ∈ S) (hk : ∀ i ∈ S, p i ≠ 0 → k i ≤ k i₀)
    (hinj : ∀ i ∈ S, c i = c i₀ → k i = k i₀ → i = i₀) :
    let Ψ := (S.image c).erase (c i₀)
    ∑ n ∈ Finset.range ((extractPoly (c i₀) (k i₀) Ψ).natDegree + 1),
        (extractPoly (c i₀) (k i₀) Ψ).coeff n *
          iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) 0 =
      p i₀ * (k i₀).factorial * (∏ ψ ∈ Ψ, (c i₀ - ψ)) ^ (k i₀ + 1) := by
  classical
  intro Ψ
  have hc₀ : c i₀ ∉ Ψ := Finset.notMem_erase _ _
  rw [sum_coeff_iteratedDeriv, ← Finset.add_sum_erase S _ hi₀]
  have hrest : ∑ i ∈ S.erase i₀, p i * (derivative^[k i] (extractPoly (c i₀) (k i₀) Ψ)).eval (c i) =
      0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
    by_cases hp : p i = 0
    · rw [hp, zero_mul]
    have hki := hk i hiS hp
    rw [extractPoly, eval_iterate_derivative_prod_X_sub_C_eq_zero, mul_zero]
    by_cases hc : c i = c i₀
    · rw [hc, count_extractRoots_self _ _ hc₀]
      rcases lt_or_eq_of_le hki with h | h
      · exact h
      · exact absurd (hinj i hiS hc h) hne
    · rw [count_extractRoots_of_mem (Finset.mem_erase.mpr ⟨hc, Finset.mem_image_of_mem c hiS⟩) hc]
      omega
  rw [hrest, add_zero, extractPoly_eq, eval_iterate_derivative_X_sub_C_pow_mul, eval_pow,
    eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  rw [Finset.prod_eq_multiset_prod]
  ring

theorem norm_coeff_extractPoly_le {c₀ : ℂ} {k₀ : ℕ} {Ψ : Finset ℂ} {A : ℝ} (hc₀ : ‖c₀‖ ≤ A)
    (hΨ : ∀ ψ ∈ Ψ, ‖ψ‖ ≤ A) (n : ℕ) :
    ‖(extractPoly c₀ k₀ Ψ).coeff n‖ ≤ (1 + A) ^ (k₀ + (k₀ + 1) * Ψ.card) := by
  refine (norm_coeff_prod_X_sub_C_le _ n).trans ?_
  rw [← card_extractRoots c₀ k₀ Ψ]
  have key : ∀ s : Multiset ℂ, (∀ a ∈ s, ‖a‖ ≤ A) →
      (s.map fun a ↦ 1 + ‖a‖).prod ≤ (1 + A) ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro h
      have ha := h a (Multiset.mem_cons_self a s)
      have hs := ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
      have hA : 0 ≤ A := (norm_nonneg a).trans ha
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm]
      exact mul_le_mul hs (by linarith) (by positivity) (pow_nonneg (by linarith) _)
  refine key _ fun a ha ↦ ?_
  rw [extractRoots, Multiset.mem_add, Multiset.mem_nsmul] at ha
  rcases ha with ha | ⟨-, ha⟩
  · rw [Multiset.eq_of_mem_replicate ha]; exact hc₀
  · exact hΨ a ha

theorem Data.f_zero_zero {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ) :
    D.f S p 0 0 = fun z ↦ ∑ j ∈ S, p j * (z ^ j.1 * Complex.exp (z * D.W j)) := by
  funext z
  simp [Data.f, Data.term, Data.P, Q]

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/BinomialPoly.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial Finset

namespace Matveev

variable (R : Type*) [Field R]

noncomputable def binomPoly (k : ℕ) : R[X] :=
  C ((k.factorial : R)⁻¹) * ∏ i ∈ range k, (X + C ((i : R) + 1))

noncomputable def binomDelta (k l m : ℕ) (x : R) : R :=
  (hasseDeriv m (binomPoly R k ^ l)).eval x

variable {R}

lemma binomDelta_eq_coeff (k l m : ℕ) (x : R) :
    binomDelta R k l m x = (taylor x (binomPoly R k) ^ l).coeff m := by
  rw [binomDelta, ← taylor_coeff, taylor_pow]

lemma taylor_binomPoly (k : ℕ) (x : R) :
    taylor x (binomPoly R k) = C ((k.factorial : R)⁻¹) * ∏ i ∈ range k, (X + C (x + i + 1)) := by
  rw [binomPoly, taylor_mul, taylor_C]
  congr 1
  rw [← taylorAlgHom_apply, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [taylorAlgHom_apply, taylor_apply, add_comp, X_comp, C_comp, add_assoc, ← C_add]
  ring_nf

variable [CharZero R]

lemma inv_factorial_mul_prod (k x : ℕ) :
    ((k.factorial : R))⁻¹ * ∏ i ∈ range k, ((x : R) + i + 1) = ((x + k).choose k : R) := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose x k
  rw [Nat.ascFactorial_eq_prod_range] at h
  have h' : (∏ i ∈ range k, ((x : R) + i + 1)) = (k.factorial : R) * ((x + k).choose k : R) := by
    have := congrArg (fun n : ℕ ↦ (n : R)) h
    push_cast at this
    rw [← this]
    exact prod_congr rfl fun i _ ↦ by ring
  rw [h', ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

lemma eval_binomPoly_natCast (k x : ℕ) :
    (binomPoly R k).eval (x : R) = ((x + k).choose k : R) := by
  rw [binomPoly, eval_mul, eval_C, eval_prod, ← inv_factorial_mul_prod]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [eval_add, eval_X, eval_C]
  ring

omit [CharZero R] in

lemma pow_mul_coeff_prod_one_add (a : R) (s : Multiset R) (m : ℕ) :
    a ^ m * ((s.map fun c ↦ 1 + C c * X).prod).coeff m =
      ((s.map fun c ↦ 1 + C (a * c) * X).prod).coeff m := by
  induction s using Multiset.induction_on generalizing m with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs with h <;> simp [h]
  | cons c s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, add_mul, one_mul, coeff_add, mul_assoc,
      coeff_C_mul]
    cases m with
    | zero => simpa using ih 0
    | succ m =>
      rw [coeff_X_mul, coeff_X_mul, mul_add, ih, ← ih m, pow_succ]
      ring

noncomputable def binomNat (k l m x V : ℕ) : ℕ :=
  (x + k).choose k ^ l *
    ((∏ i ∈ range k, (1 + Polynomial.C (V / (x + i + 1)) * X : ℕ[X])) ^ l).coeff m

theorem pow_mul_binomDelta_eq_binomNat (k l m x V : ℕ) (hV : ∀ i < k, x + i + 1 ∣ V) :
    (V : R) ^ m * binomDelta R k l m x = binomNat k l m x V := by
  classical
  set s : Multiset R := (range k).val.map fun i : ℕ ↦ ((x : R) + i + 1)⁻¹ with hs
  have hne : ∀ i : ℕ, ((x : R) + i + 1) ≠ 0 := fun i ↦ by
    have : ((x + i + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    push_cast at this
    exact this

  have hfac : ∀ i : ℕ, X + C ((x : R) + i + 1) =
      C ((x : R) + i + 1) * (1 + C (((x : R) + i + 1)⁻¹) * X) := fun i ↦ by
    rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (hne i), C_1, one_mul, add_comm]
  have htaylor : taylor (x : R) (binomPoly R k) =
      C ((x + k).choose k : R) * (s.map fun c ↦ 1 + C c * X).prod := by
    rw [taylor_binomPoly, prod_congr rfl (fun i _ ↦ hfac i), prod_mul_distrib, ← map_prod,
      ← mul_assoc, ← C_mul, inv_factorial_mul_prod, hs, Multiset.map_map, ← prod_eq_multiset_prod]
    rfl

  have hu : ∀ i ∈ range k, (V : R) * ((x : R) + i + 1)⁻¹ = ((V / (x + i + 1) : ℕ) : R) :=
    fun i hi ↦ by
      rw [Nat.cast_div (hV i (mem_range.mp hi)) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
      push_cast
      ring
  rw [binomNat, binomDelta_eq_coeff, htaylor, mul_pow, ← C_pow, coeff_C_mul]
  have hmul : (s.map fun c ↦ 1 + C c * X).prod ^ l =
      ((l • s).map fun c ↦ 1 + C c * X).prod := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul]
  rw [hmul, mul_left_comm, pow_mul_coeff_prod_one_add]
  have hprod : ((l • s).map fun c ↦ 1 + C ((V : R) * c) * X).prod =
      (∏ i ∈ range k, (1 + C ((V / (x + i + 1) : ℕ) : R) * X)) ^ l := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul, hs, Multiset.map_map, prod_eq_multiset_prod]
    congr 2
    refine Multiset.map_congr rfl fun i hi ↦ ?_
    simp only [Function.comp_apply]
    rw [hu i (by simpa using hi)]
  have hmap : (∏ i ∈ range k, (1 + C ((V / (x + i + 1) : ℕ) : R) * X)) ^ l =
      Polynomial.map (Nat.castRingHom R)
        ((∏ i ∈ range k, (1 + Polynomial.C (V / (x + i + 1)) * X : ℕ[X])) ^ l) := by
    simp [Polynomial.map_prod]
  rw [hprod, hmap, coeff_map]
  push_cast
  rfl

theorem exists_pow_mul_binomDelta_eq (k l m x V : ℕ) (hV : ∀ i < k, x + i + 1 ∣ V) :
    ∃ n : ℕ, (V : R) ^ m * binomDelta R k l m x = n :=
  ⟨_, pow_mul_binomDelta_eq_binomNat k l m x V hV⟩

theorem norm_binomDelta_le (k l m : ℕ) (z : ℂ) :
    ‖binomDelta ℂ k l m z‖ ≤ 2 ^ ((⌈‖z‖⌉₊ + k + 1) * l) := by
  classical
  set Y := ⌈‖z‖⌉₊

  set t : Multiset ℂ := l • (range k).val.map fun i : ℕ ↦ -(z + i + 1) with ht
  have hpoly : taylor z (binomPoly ℂ k) ^ l =
      C (((k.factorial : ℂ))⁻¹ ^ l) * (t.map fun a ↦ X - C a).prod := by
    rw [taylor_binomPoly, mul_pow, C_pow, ht, Multiset.map_nsmul, Multiset.prod_nsmul,
      Multiset.map_map, ← prod_eq_multiset_prod]
    congr 2
    refine prod_congr rfl fun i _ ↦ ?_
    simp [sub_eq_add_neg]
  rw [binomDelta_eq_coeff, hpoly, coeff_C_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have hcoeff := Baker.norm_coeff_prod_X_sub_C_le t m
  have hprod : (t.map fun a ↦ 1 + ‖a‖).prod ≤ ((k.factorial : ℝ) * 2 ^ (Y + 1 + k)) ^ l := by
    rw [ht, Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_map, ← prod_eq_multiset_prod]
    refine pow_le_pow_left₀ (prod_nonneg fun _ _ ↦ by simp only [Function.comp_apply]; positivity)
      ?_ _
    have h1 : ∀ i ∈ range k, (Function.comp (fun a : ℂ ↦ 1 + ‖a‖) fun i : ℕ ↦ -(z + i + 1)) i ≤
        ((Y + 2 + i : ℕ) : ℝ) := fun i _ ↦ by
      simp only [Function.comp_apply, norm_neg]
      have hz : ‖z‖ ≤ Y := Nat.le_ceil _
      have := norm_add_le z ((i : ℂ) + 1)
      have h2 : ‖(i : ℂ) + 1‖ = i + 1 := by
        rw [show (i : ℂ) + 1 = ((i + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      push_cast
      rw [show z + (i : ℂ) + 1 = z + ((i : ℂ) + 1) by ring]
      linarith
    refine (prod_le_prod₀ (fun _ _ ↦ by simp only [Function.comp_apply]; positivity) h1).trans ?_
    have hasc := Nat.ascFactorial_eq_factorial_mul_choose (Y + 1) k
    rw [Nat.ascFactorial_eq_prod_range] at hasc
    have hch : ((Y + 1 + k).choose k : ℝ) ≤ 2 ^ (Y + 1 + k) := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    calc ∏ i ∈ range k, ((Y + 2 + i : ℕ) : ℝ) = (((Y + 1 + 1).ascFactorial k : ℕ) : ℝ) := by
          rw [Nat.ascFactorial_eq_prod_range]; push_cast; exact prod_congr rfl fun i _ ↦ by ring
      _ = (k.factorial : ℝ) * ((Y + 1 + k).choose k : ℝ) := by
          rw [Nat.ascFactorial_eq_factorial_mul_choose]; push_cast; ring
      _ ≤ (k.factorial : ℝ) * 2 ^ (Y + 1 + k) := by gcongr
  have hk : (0 : ℝ) < k.factorial := by positivity
  calc ((k.factorial : ℝ))⁻¹ ^ l * ‖((t.map fun a ↦ X - C a).prod).coeff m‖
      ≤ ((k.factorial : ℝ))⁻¹ ^ l * ((k.factorial : ℝ) * 2 ^ (Y + 1 + k)) ^ l := by
        gcongr; exact hcoeff.trans hprod
    _ = 2 ^ ((Y + k + 1) * l) := by
        rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul, ← pow_mul]
        congr 2
        ring

theorem binomNat_le (k l m x V : ℕ) (hV : ∀ i < k, x + i + 1 ∣ V) :
    (binomNat k l m x V : ℝ) ≤ (V : ℝ) ^ m * 2 ^ ((x + k + 1) * l) := by
  have h := pow_mul_binomDelta_eq_binomNat (R := ℂ) k l m x V hV
  have h2 := norm_binomDelta_le k l m (x : ℂ)
  rw [Complex.norm_natCast, Nat.ceil_natCast] at h2
  have h3 : ‖((binomNat k l m x V : ℕ) : ℂ)‖ = binomNat k l m x V := Complex.norm_natCast _
  rw [← h, norm_mul, norm_pow, Complex.norm_natCast] at h3
  rw [← h3]
  gcongr

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/BinomialLcm.lean
   Grouped dependencies and retained only relevant source text.
-/

open Nat Finset

namespace Matveev

lemma factorization_add_le (x k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) {p : ℕ} (hp : p.Prime) :
    (x + i).factorization p ≤ ((x + k).choose k).factorization p + p.log k := by
  set e := (x + i).factorization p
  set f := p.log k
  set b := max e (p.log (x + k)) + 1
  rw [factorization_choose' hp (show p.log (x + k) < b by omega)]
  suffices h : Ioc f e ⊆ (Ico 1 b).filter (fun j ↦ p ^ j ≤ k % p ^ j + x % p ^ j) by
    have := card_le_card h
    rw [Nat.card_Ioc] at this
    omega
  intro j hj
  rw [mem_Ioc] at hj
  rw [mem_filter, mem_Ico]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hP : 0 < p ^ j := pow_pos hp.pos j
  have hkP : k < p ^ j :=
    (lt_pow_succ_log_self hp.one_lt k).trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  have hdvd : p ^ j ∣ x + i := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hj.2
  rw [Nat.mod_eq_of_lt hkP]
  have hr : x % p ^ j < p ^ j := Nat.mod_lt _ hP
  have h2 : p ^ j ∣ x % p ^ j + i := by
    have := Nat.div_add_mod x (p ^ j)
    have h3 : x + i = p ^ j * (x / p ^ j) + (x % p ^ j + i) := by omega
    rw [h3] at hdvd
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hdvd
  obtain ⟨c, hc⟩ := h2
  rcases c with _ | _ | c
  · simp at hc; omega
  · simp at hc; omega
  · nlinarith

def binomCommonMultiple (x k : ℕ) : ℕ := (x + k).choose k * Nat.lcmUpto k

lemma binomCommonMultiple_pos (x k : ℕ) : 0 < binomCommonMultiple x k :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.lcmUpto_pos k)

theorem add_dvd_binomCommonMultiple (x k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    x + i ∣ binomCommonMultiple x k := by
  have h0 : (x + k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [binomCommonMultiple, ← Nat.factorization_le_iff_dvd (by omega)
    (mul_ne_zero h0 (Nat.lcmUpto_ne_zero k))]
  intro p
  rw [Nat.factorization_mul h0 (Nat.lcmUpto_ne_zero k), Finsupp.add_apply]
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto k hp]
    exact factorization_add_le x k i hi1 hik hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem log_binomCommonMultiple_le (x k : ℕ) (hk : 1 ≤ k) :
    Real.log (binomCommonMultiple x k) ≤ k * (Real.log ((x + k) / k) + 8) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hxk : (0 : ℝ) < x + k := by positivity

  have hchoose : (((x + k).choose k : ℕ) : ℝ) ≤ ((x + k) / k : ℝ) ^ k * Real.exp k := by
    have h1 : (((x + k).choose k : ℕ) : ℝ) ≤ ((x + k : ℕ) : ℝ) ^ k / k.factorial :=
      Nat.choose_le_pow_div k (x + k)
    have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k :=
      Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
    calc (((x + k).choose k : ℕ) : ℝ) ≤ ((x + k : ℕ) : ℝ) ^ k / k.factorial := h1
      _ = ((x + k) / k : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by
          push_cast
          rw [div_pow]
          field_simp
      _ ≤ ((x + k) / k : ℝ) ^ k * Real.exp k := by gcongr
  have hc0 : (0 : ℝ) < ((x + k).choose k : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hlogc : Real.log (((x + k).choose k : ℕ) : ℝ) ≤ k * Real.log ((x + k) / k) + k := by
    have := Real.log_le_log hc0 hchoose
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at this

  have hlcm : Real.log (Nat.lcmUpto k : ℝ) ≤ 7 * k := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    have h := Chebyshev.psi_le_const_mul_self (x := (k : ℝ)) hk0.le
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    nlinarith
  rw [binomCommonMultiple, Nat.cast_mul, Real.log_mul hc0.ne'
    (by exact_mod_cast (Nat.lcmUpto_pos k).ne')]
  linarith

theorem exists_binomCommonMultiple_pow_mul_binomDelta_eq (R : Type*) [Field R] [CharZero R]
    (k l m x : ℕ) :
    ∃ n : ℕ, (binomCommonMultiple x k : R) ^ m * binomDelta R k l m x = n :=
  exists_pow_mul_binomDelta_eq k l m x _ fun i hi ↦ by
    simpa [add_assoc] using add_dvd_binomCommonMultiple x k (i + 1) (by omega) (by omega)

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/ValuesBaker.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial Finset

namespace Matveev.Baker

variable {R : Type*} [Field R] [CharZero R]

noncomputable def bakerF (h a l : ℕ) : Polynomial R := taylor (a : R) (binomPoly R h ^ l)

omit [CharZero R] in

lemma eval_iterate_derivative_bakerF (h a l μ : ℕ) (x : R) :
    (derivative^[μ] (bakerF h a l : Polynomial R)).eval x =
      μ.factorial * binomDelta R h l μ (x + a) := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul, bakerF,
    ← taylor_coeff, taylor_taylor, taylor_coeff, binomDelta]

omit [CharZero R] in

lemma eval_QP_bakerF (c x : R) (h a l m : ℕ) :
    (QP c (bakerF h a l) m).eval x = ∑ μ ∈ range (m + 1),
      (m.choose μ : R) * c ^ (m - μ) * (μ.factorial * binomDelta R h l μ (x + a)) := by
  rw [QP_eq_sum, eval_finsetSum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [eval_mul, eval_C, eval_iterate_derivative_bakerF]

noncomputable def bakerCoeff (h a l m x V μ : ℕ) : ℕ :=
  m.choose μ * μ.factorial * V ^ (m - μ) * binomNat h l μ (x + a) V

theorem pow_mul_eval_QP_bakerF (c : R) (h a l m x V : ℕ) (hV : ∀ i < h, x + a + i + 1 ∣ V) :
    (V : R) ^ m * (QP c (bakerF h a l) m).eval (x : R) =
      ∑ μ ∈ range (m + 1), (bakerCoeff h a l m x V μ : R) * c ^ (m - μ) := by
  rw [eval_QP_bakerF, mul_sum]
  refine sum_congr rfl fun μ hμ ↦ ?_
  have hμ' : μ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hμ)
  have hV' : ∀ i < h, (x + a) + i + 1 ∣ V := fun i hi ↦ hV i hi
  have hnat := pow_mul_binomDelta_eq_binomNat (R := R) h l μ (x + a) V hV'
  have hpow : (V : R) ^ m = (V : R) ^ (m - μ) * (V : R) ^ μ := by
    rw [← pow_add, Nat.sub_add_cancel hμ']
  rw [bakerCoeff, hpow]
  push_cast at hnat ⊢
  rw [← hnat]
  ring

theorem bakerCoeff_le (h a l m x V μ : ℕ) (hμ : μ ≤ m) (hV : ∀ i < h, x + a + i + 1 ∣ V) :
    (bakerCoeff h a l m x V μ : ℝ) ≤ m.factorial * (V : ℝ) ^ m * 2 ^ ((x + a + h + 1) * l) := by
  have hb := binomNat_le h l μ (x + a) V fun i hi ↦ hV i hi
  have hch : ((m.choose μ * μ.factorial : ℕ) : ℝ) ≤ m.factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hμ
    have h2 : m.choose μ * μ.factorial ≤ m.factorial := by
      calc m.choose μ * μ.factorial ≤ m.choose μ * μ.factorial * (m - μ).factorial :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
        _ = m.factorial := h1
    exact_mod_cast h2
  have hpow : (V : ℝ) ^ (m - μ) * (V : ℝ) ^ μ = (V : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hμ]
  rw [bakerCoeff]
  push_cast at hch ⊢
  calc (m.choose μ : ℝ) * μ.factorial * (V : ℝ) ^ (m - μ) * (binomNat h l μ (x + a) V : ℝ)
      ≤ m.factorial * (V : ℝ) ^ (m - μ) * ((V : ℝ) ^ μ * 2 ^ ((x + a + h + 1) * l)) := by
        gcongr
    _ = m.factorial * (V : ℝ) ^ m * 2 ^ ((x + a + h + 1) * l) := by
        rw [← hpow]; ring

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Liouville.lean
   Grouped dependencies and retained only relevant source text.
-/

open NumberField Height Real

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

theorem log_norm_le_logHeight₁ (σ : K →+* ℂ) (x : K) : log ‖σ x‖ ≤ logHeight₁ x := by
  set w := InfinitePlace.mk σ
  have hw : w x = ‖σ x‖ := InfinitePlace.apply σ x
  calc log ‖σ x‖ ≤ log⁺ (w x) := by rw [← hw]; exact le_max_right _ _
    _ ≤ w.mult * log⁺ (w x) := le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
    _ ≤ ∑ v : InfinitePlace K, v.mult * log⁺ (v x) :=
        Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
          (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
    _ ≤ (∑ v : InfinitePlace K, v.mult * log⁺ (v x)) + ∑ᶠ v : FinitePlace K, log⁺ (v x) :=
        le_add_of_nonneg_right (finsum_nonneg fun _ ↦ posLog_nonneg)
    _ = logHeight₁ x := (NumberField.logHeight₁_eq x).symm

theorem neg_logHeight₁_le_log_norm (σ : K →+* ℂ) (x : K) :
    -logHeight₁ x ≤ log ‖σ x‖ := by
  have h := log_norm_le_logHeight₁ σ x⁻¹
  rw [map_inv₀, norm_inv, log_inv, logHeight₁_inv] at h
  linarith

theorem logHeight₁_prod_zpow_le {ι : Type*} (s : Finset ι) (α : ι → K) (b : ι → ℤ) :
    logHeight₁ (∏ i ∈ s, α i ^ b i) ≤ ∑ i ∈ s, (b i).natAbs * logHeight₁ (α i) := by
  refine (logHeight₁_prod_le s _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ ↦ logHeight₁_zpow (α i) (b i)

theorem trivial_lower_bound (σ : K →+* ℂ) {ι : Type*} (s : Finset ι) (α : ι → K) (b : ι → ℤ) :
    -(Module.finrank ℚ K * log 2 + ∑ i ∈ s, (b i).natAbs * logHeight₁ (α i))
      ≤ log ‖σ (∏ i ∈ s, α i ^ b i) - 1‖ := by
  set P := ∏ i ∈ s, α i ^ b i
  have hL := neg_logHeight₁_le_log_norm σ (P - 1)
  rw [map_sub, map_one] at hL
  have hadd : logHeight₁ (P - 1) ≤ totalWeight K * log 2 + logHeight₁ P := by
    have := logHeight₁_add_le P (-1)
    rwa [logHeight₁_neg, logHeight₁_one, add_zero, ← sub_eq_add_neg] at this
  rw [NumberField.totalWeight_eq_finrank] at hadd
  have hP := logHeight₁_prod_zpow_le s α b
  linarith

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/PolynomialHeight.lean
   Grouped dependencies and retained only relevant source text.
-/

open Height Real MvPolynomial Finset AdmissibleAbsValues NumberField

namespace Matveev

variable {ι : Type*} [Fintype ι]

def length (P : MvPolynomial ι ℤ) : ℕ := ∑ d ∈ P.support, (P.coeff d).natAbs

section Local

variable {K : Type*} [Field K]

lemma abv_intCast_le (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ c.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self n

lemma one_le_prod_max_pow (v : AbsoluteValue K ℝ) (x : ι → K) (e : ι → ℕ) :
    1 ≤ ∏ i, max (v (x i)) 1 ^ e i := by
  calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
        (fun i _ ↦ one_le_pow₀ (le_max_right _ _))

lemma abv_monomial_le (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) (x : ι → K)
    {d : ι →₀ ℕ} (hd : d ∈ P.support) :
    v (∏ i, x i ^ d i) ≤ ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rw [v.map_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun i _ ↦ ?_
  rw [v.map_pow]
  calc v (x i) ^ d i ≤ max (v (x i)) 1 ^ d i :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v (x i)) 1 ^ P.degreeOf i :=
        pow_le_pow_right₀ (le_max_right _ _) (monomial_le_degreeOf i hd)

lemma abv_aeval_le (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) (x : ι → K) :
    v (aeval x P) ≤ length P * ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rw [aeval_def, eval₂_eq', length, Nat.cast_sum, Finset.sum_mul]
  grw [AbsoluteValue.sum_le]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  exact mul_le_mul (abv_intCast_le v _) (abv_monomial_le v P x hd) (v.nonneg _)
    (Nat.cast_nonneg _)

lemma abv_aeval_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (P : MvPolynomial ι ℤ) (x : ι → K) :
    v (aeval x P) ≤ ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rcases eq_or_ne P 0 with rfl | hP
  · rw [map_zero, v.map_zero]
    exact zero_le_one.trans (one_le_prod_max_pow v x _)
  rw [aeval_def, eval₂_eq']
  obtain ⟨d, hd, hle⟩ := hv.finset_image_add_of_nonempty
    (fun d ↦ algebraMap ℤ K (P.coeff d) * ∏ i, x i ^ d i)
    (support_nonempty.mpr hP)
  refine hle.trans ?_
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  calc _ ≤ 1 * ∏ i, max (v (x i)) 1 ^ P.degreeOf i :=
        mul_le_mul (IsNonarchimedean.apply_intCast_le_one (by simp) v.map_one v.map_neg hv)
          (abv_monomial_le v P x hd) (v.nonneg _) zero_le_one
    _ = _ := one_mul _

end Local

section NumberField

variable {K : Type*} [Field K] [NumberField K]

lemma hasFiniteMulSupport_max_one (z : K) :
    (fun v : nonarchAbsVal (K := K) ↦ max (v.val z) 1).HasFiniteMulSupport := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Function.HasFiniteMulSupport]
  fun_prop (disch := assumption)

theorem mulHeight₁_aeval_le (P : MvPolynomial ι ℤ) (x : ι → K) :
    mulHeight₁ (aeval x P) ≤
      max (length P : ℝ) 1 ^ Module.finrank ℚ K * ∏ i, mulHeight₁ (x i) ^ P.degreeOf i := by
  set L : ℝ := max (length P : ℝ) 1 with hL_def
  have hL : 1 ≤ L := le_max_right _ _
  set y := aeval x P
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ i, max (v (x i)) 1 ^ P.degreeOf i with hM_def
  have hM : ∀ v, 1 ≤ M v := fun v ↦ one_le_prod_max_pow v x _

  simp only [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  ·
    have hloc : ∀ w : InfinitePlace K, max (w.val y) 1 ≤ L * M w.val := fun w ↦
      max_le ((abv_aeval_le w.val P x).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (hM _))))
        (one_le_mul_of_one_le_of_one_le hL (hM _))
    calc ∏ w : InfinitePlace K, max (w.val y) 1 ^ w.mult
        ≤ ∏ w : InfinitePlace K, (L * M w.val) ^ w.mult :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun w _ ↦ pow_le_pow_left₀ (by positivity) (hloc w) _
      _ = L ^ Module.finrank ℚ K *
            ∏ i, (∏ w : InfinitePlace K, max (w.val (x i)) 1 ^ w.mult) ^ P.degreeOf i := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          simp only [hM_def, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
  ·
    have hfin : ∀ i, (fun v : nonarchAbsVal (K := K) ↦
        max (v.val (x i)) 1 ^ P.degreeOf i).HasFiniteMulSupport := fun i ↦ by fun_prop
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), M v.val := by
          refine finprod_le_finprod₀ (hasFiniteMulSupport_max_one y) (fun _ ↦ by positivity) ?_
            fun v ↦ ?_
          · simp only [hM_def]
            fun_prop
          · exact max_le (abv_aeval_le_of_isNonarchimedean (isNonarchimedean _ v.prop) P x)
              (hM _)
      _ = ∏ i, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x i)) 1) ^ P.degreeOf i := by
          simp only [hM_def]
          rw [finprod_prod_comm _ _ fun i _ ↦ hfin i]
          exact Finset.prod_congr rfl fun i _ ↦
            (finprod_pow (hasFiniteMulSupport_max_one (x i)) _).symm

theorem logHeight₁_aeval_le (P : MvPolynomial ι ℤ) (x : ι → K) :
    logHeight₁ (aeval x P) ≤
      Module.finrank ℚ K * log (length P) + ∑ i, P.degreeOf i * logHeight₁ (x i) := by
  have hlog : log (max (length P : ℝ) 1) = log (length P) := by
    rcases Nat.eq_zero_or_pos (length P) with h | h
    · simp [h]
    · rw [max_eq_left (by exact_mod_cast Nat.succ_le_of_lt h)]
  have h := log_le_log (by positivity) (mulHeight₁_aeval_le P x)
  rw [log_mul (by positivity) (by positivity), log_pow, hlog, log_prod (fun i _ ↦ by positivity)]
    at h
  simpa only [logHeight₁_eq_log_mulHeight₁, log_pow] using h

theorem neg_le_log_norm_aeval (σ : K →+* ℂ) (P : MvPolynomial ι ℤ) (x : ι → K) :
    -(Module.finrank ℚ K * log (length P) + ∑ i, P.degreeOf i * logHeight₁ (x i))
      ≤ log ‖σ (aeval x P)‖ := by
  have h₁ := logHeight₁_aeval_le P x
  have h₂ := neg_logHeight₁_le_log_norm σ (aeval x P)
  linarith

end NumberField

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/ValuesPlaces.lean
   Grouped dependencies and retained only relevant source text.
-/

open Height Real Polynomial NumberField AdmissibleAbsValues

namespace Matveev

variable {K : Type*} [Field K]

structure IsSumBound (v : AbsoluteValue K ℝ) (κ : ℕ → ℝ) : Prop where
  mono : Monotone κ
  natCast_le : ∀ n : ℕ, v n ≤ κ n
  sum_le : ∀ {α : Type} (s : Finset α) (y : α → K) {B : ℝ}, 0 ≤ B →
    (∀ j ∈ s, v (y j) ≤ B) → v (∑ j ∈ s, y j) ≤ κ s.card * B

namespace IsSumBound

variable {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ}

lemma nonneg (h : IsSumBound v κ) (n : ℕ) : 0 ≤ κ n := (v.nonneg _).trans (h.natCast_le n)

lemma natCast (v : AbsoluteValue K ℝ) : IsSumBound v (fun n ↦ (n : ℝ)) where
  mono := fun _ _ h ↦ Nat.cast_le.mpr h
  natCast_le := v.apply_nat_le_self
  sum_le s y B _ hy := (v.sum_le s y).trans <| by
    simpa using Finset.sum_le_card_nsmul s (fun j ↦ v (y j)) B hy

lemma one (hv : IsNonarchimedean v) : IsSumBound v (fun _ ↦ 1) where
  mono := fun _ _ _ ↦ le_rfl
  natCast_le n := IsNonarchimedean.apply_natCast_le_one (by simp) v.map_one hv
  sum_le s y B hB hy := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    obtain ⟨d, hd, hle⟩ := hv.finset_image_add_of_nonempty y hs
    simpa using hle.trans (hy d hd)

end IsSumBound

section Places

variable {ι : Type*} [Fintype ι] [NumberField K]

theorem mulHeight₁_le_of_abv_le {y : K} (x : ι → K) (e : ι → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ w : InfinitePlace K, w.val y ≤ C * ∏ i, max (w.val (x i)) 1 ^ e i)
    (hnon : ∀ v : nonarchAbsVal (K := K), v.val y ≤ ∏ i, max (v.val (x i)) 1 ^ e i) :
    mulHeight₁ y ≤ C ^ Module.finrank ℚ K * ∏ i, mulHeight₁ (x i) ^ e i := by
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ i, max (v (x i)) 1 ^ e i with hM_def
  have hM : ∀ v, 1 ≤ M v := fun v ↦ one_le_prod_max_pow v x _
  simp only [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  ·
    have hloc : ∀ w : InfinitePlace K, max (w.val y) 1 ≤ C * M w.val := fun w ↦
      max_le (harch w) (one_le_mul_of_one_le_of_one_le hC (hM _))
    calc ∏ w : InfinitePlace K, max (w.val y) 1 ^ w.mult
        ≤ ∏ w : InfinitePlace K, (C * M w.val) ^ w.mult :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun w _ ↦ pow_le_pow_left₀ (by positivity) (hloc w) _
      _ = C ^ Module.finrank ℚ K *
            ∏ i, (∏ w : InfinitePlace K, max (w.val (x i)) 1 ^ w.mult) ^ e i := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          simp only [hM_def, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
  ·
    have hfin : ∀ i, (fun v : nonarchAbsVal (K := K) ↦
        max (v.val (x i)) 1 ^ e i).HasFiniteMulSupport := fun i ↦ by fun_prop
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), M v.val := by
          refine finprod_le_finprod₀ (hasFiniteMulSupport_max_one y) (fun _ ↦ by positivity) ?_
            fun v ↦ max_le (hnon v) (hM _)
          simp only [hM_def]
          fun_prop
      _ = ∏ i, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x i)) 1) ^ e i := by
          simp only [hM_def]
          rw [finprod_prod_comm _ _ fun i _ ↦ hfin i]
          exact Finset.prod_congr rfl fun i _ ↦
            (finprod_pow (hasFiniteMulSupport_max_one (x i)) _).symm

theorem logHeight₁_le_of_abv_le {y : K} (x : ι → K) (e : ι → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ w : InfinitePlace K, w.val y ≤ C * ∏ i, max (w.val (x i)) 1 ^ e i)
    (hnon : ∀ v : nonarchAbsVal (K := K), v.val y ≤ ∏ i, max (v.val (x i)) 1 ^ e i) :
    logHeight₁ y ≤ Module.finrank ℚ K * log C + ∑ i, (e i : ℝ) * logHeight₁ (x i) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have h := log_le_log (by positivity) (mulHeight₁_le_of_abv_le x e hC harch hnon)
  rw [log_mul (pow_pos hC0 _).ne' (by positivity), log_pow, log_prod (fun i _ ↦ by positivity)]
    at h
  simpa only [logHeight₁_eq_log_mulHeight₁, log_pow] using h

end Places

namespace Baker.AlgData

variable {N : ℕ} (A : AlgData K N)

def vars : Option (Fin N) ⊕ Option (Fin N) → K
  | .inl (some r) => A.α r
  | .inl none => A.αn
  | .inr (some r) => A.β r
  | .inr none => A.β₀

def expo (L l m₀ : ℕ) (m : Fin N → ℕ) : Option (Fin N) ⊕ Option (Fin N) → ℕ
  | .inl _ => l * L
  | .inr (some r) => m r
  | .inr none => m₀

def qBound (L l m₀ : ℕ) : ℕ := 2 ^ m₀ * L ^ m₀ * (l + 1) ^ L

variable {A} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hκ : IsSumBound v κ)
include hκ

lemma abv_γ_le {L : ℕ} {j : Idx N} (hj : (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L) (r : Fin N) :
    v (A.γ j r) ≤ κ 2 * (κ L * max (v (A.β r)) 1) := by
  have h := hκ.sum_le Finset.univ ![(j.2.1 r : K), j.2.2 * A.β r]
    (B := κ L * max (v (A.β r)) 1) (mul_nonneg (hκ.nonneg _) (by positivity)) ?_
  · simpa [Fin.sum_univ_two, γ] using h
  intro i _
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    calc v (j.2.1 r : K) ≤ κ L := (hκ.natCast_le _).trans (hκ.mono (hj.1 r))
      _ ≤ κ L * max (v (A.β r)) 1 := le_mul_of_one_le_right (hκ.nonneg _) (le_max_right _ _)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, v.map_mul]
    exact mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hj.2)) (le_max_left _ _) (v.nonneg _)
      (hκ.nonneg _)

lemma abv_eval_Q_le {L l m₀ : ℕ} {j : Idx N} (hj : j.1 ≤ L ∧ j.2.2 ≤ L) :
    v ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) ≤
      κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) := by
  rw [eval_Q]
  have h := hκ.sum_le (Finset.range (m₀ + 1))
    (fun μ ↦ ((m₀.choose μ * j.1.descFactorial μ : ℕ) : K) * (j.2.2 * A.β₀) ^ (m₀ - μ) *
      (l : K) ^ (j.1 - μ))
    (B := κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) (mul_nonneg (hκ.nonneg _) (by positivity)) ?_
  · simpa using h
  intro μ hμ
  rw [Finset.mem_range] at hμ
  have hN : m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) ≤
      qBound L l m₀ := by
    unfold qBound
    have h1 : m₀.choose μ ≤ 2 ^ m₀ := Nat.choose_le_two_pow m₀ μ
    have h2 : j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) ≤ L ^ m₀ := by
      calc j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) ≤ L ^ μ * L ^ (m₀ - μ) :=
            Nat.mul_le_mul ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hj.1 _))
              (Nat.pow_le_pow_left hj.2 _)
        _ = L ^ m₀ := by rw [← pow_add]; congr 1; omega
    have h3 : l ^ (j.1 - μ) ≤ (l + 1) ^ L :=
      (Nat.pow_le_pow_left (Nat.le_succ l) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos l) (by omega))
    calc m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ)
        = m₀.choose μ * (j.1.descFactorial μ * j.2.2 ^ (m₀ - μ)) * l ^ (j.1 - μ) := by ring
      _ ≤ 2 ^ m₀ * L ^ m₀ * (l + 1) ^ L := by gcongr
  have heq : ((m₀.choose μ * j.1.descFactorial μ : ℕ) : K) * (j.2.2 * A.β₀) ^ (m₀ - μ) *
      (l : K) ^ (j.1 - μ) =
      ((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) : ℕ) : K) *
        A.β₀ ^ (m₀ - μ) := by
    push_cast; ring
  rw [heq, v.map_mul, v.map_pow]
  refine mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hN)) ?_ (by positivity) (hκ.nonneg _)
  calc v A.β₀ ^ (m₀ - μ) ≤ max (v A.β₀) 1 ^ (m₀ - μ) :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v A.β₀) 1 ^ m₀ := pow_le_pow_right₀ (le_max_right _ _) (by omega)

omit hκ in
lemma abv_intCast_le (hκ : IsSumBound v κ) (z : ℤ) :
    v (z : K) ≤ κ z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z <;> simpa using hκ.natCast_le n

omit hκ in

lemma prod_vars_expo (L l m₀ : ℕ) (m : Fin N → ℕ) :
    ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i =
      (max (v A.αn) 1 ^ (l * L) * ∏ r, max (v (A.α r)) 1 ^ (l * L)) *
        (max (v A.β₀) 1 ^ m₀ * ∏ r, max (v (A.β r)) 1 ^ m r) := by
  simp [Fintype.prod_sum_type, Fintype.prod_option, vars, expo]

lemma abv_τ_le {L l m₀ : ℕ} (m : Fin N → ℕ) {j : Idx N}
    (hj : j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L) :
    v (A.τ j m₀ m l) ≤ κ (m₀ + 1) * κ (qBound L l m₀) * (κ 2 * κ L) ^ (∑ r, m r) *
      ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i := by
  have hQ := abv_eval_Q_le (A := A) (l := l) (m₀ := m₀) hκ ⟨hj.1, hj.2.2⟩
  have hγ : v (∏ r, A.γ j r ^ m r) ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r := by
    rw [v.map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun r _ ↦ by
      rw [v.map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (abv_γ_le hκ ⟨hj.2.1, hj.2.2⟩ r) _
  have hpow : ∀ (x : K) (e : ℕ), e ≤ L → v (x ^ (l * e)) ≤ max (v x) 1 ^ (l * L) := fun x e he ↦ by
    rw [v.map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (Nat.mul_le_mul_left l he))
  have hα : v ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) ≤
      (∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L) := by
    rw [v.map_mul, v.map_prod]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun r _ ↦ hpow _ _ (hj.2.1 r))
      (hpow _ _ hj.2.2) (v.nonneg _) (by positivity)
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  have hQnn : 0 ≤ κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) :=
    mul_nonneg (h0 _) (mul_nonneg (h0 _) (pow_nonneg (hmax _) _))
  have hΓnn : 0 ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r :=
    Finset.prod_nonneg fun r _ ↦ pow_nonneg (mul_nonneg (h0 _) (mul_nonneg (h0 _) (hmax _))) _
  calc v (A.τ j m₀ m l)
      ≤ (κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀)) *
          (∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r) *
          ((∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L)) := by
        unfold τ
        rw [v.map_mul, v.map_mul]
        exact mul_le_mul (mul_le_mul hQ hγ (v.nonneg _) hQnn) hα (v.nonneg _)
          (mul_nonneg hQnn hΓnn)
    _ = _ := by
        rw [prod_vars_expo]
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        ring

theorem abv_ξ_le (S : Finset (Idx N)) (p : Idx N → ℤ) {L l m₀ P : ℕ} (m : Fin N → ℕ)
    (hS : ∀ j ∈ S, j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L)
    (hp : ∀ j ∈ S, (p j).natAbs ≤ P) :
    v (A.ξ S p m₀ m l) ≤ κ S.card * (κ P * (κ (m₀ + 1) * κ (qBound L l m₀) *
      (κ 2 * κ L) ^ (∑ r, m r) * ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i)) := by
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  refine hκ.sum_le S _ (mul_nonneg (h0 _) (mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _))
    (pow_nonneg (mul_nonneg (h0 _) (h0 _)) _))
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hmax _) _))) fun j hj ↦ ?_
  rw [v.map_mul]
  exact mul_le_mul ((abv_intCast_le hκ _).trans (hκ.mono (hp j hj))) (abv_τ_le hκ m (hS j hj))
    (v.nonneg _) (h0 _)

omit hκ

variable [NumberField K]

lemma sum_expo_logHeight₁ (L l m₀ : ℕ) (m : Fin N → ℕ) :
    ∑ i, (expo L l m₀ m i : ℝ) * logHeight₁ (A.vars i) =
      ((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r)) := by
  simp [Fintype.sum_sum_type, Fintype.sum_option, vars, expo, Finset.mul_sum, mul_add]

theorem logHeight₁_ξ_le_places (S : Finset (Idx N)) (p : Idx N → ℤ) {L l m₀ P : ℕ}
    (m : Fin N → ℕ) (hS : ∀ j ∈ S, j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L)
    (hp : ∀ j ∈ S, (p j).natAbs ≤ P) :
    logHeight₁ (A.ξ S p m₀ m l) ≤
      Module.finrank ℚ K * log (max ((S.card * P * (m₀ + 1) * qBound L l m₀ *
        (2 * L) ^ (∑ r, m r) : ℕ) : ℝ) 1) +
      (((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r))) := by
  rw [← sum_expo_logHeight₁]
  refine logHeight₁_le_of_abv_le A.vars (expo L l m₀ m) (le_max_right _ _) (fun w ↦ ?_)
    fun v ↦ ?_
  · refine (abv_ξ_le (IsSumBound.natCast w.val) S p m hS hp).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (le_max_left _ _))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
    push_cast
    ring
  · simpa using abv_ξ_le (IsSumBound.one (isNonarchimedean _ v.prop)) S p m hS hp (A := A)

end Baker.AlgData

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/UpperBound.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial

namespace Matveev.Baker

theorem norm_eval_Q_le (c x : ℂ) (k m : ℕ) {R : ℝ} (hx : ‖x‖ ≤ R) :
    ‖(Q c k m).eval x‖ ≤ ∑ μ ∈ Finset.range (m + 1),
      ((m.choose μ * k.descFactorial μ : ℕ) : ℝ) * ‖c‖ ^ (m - μ) * R ^ (k - μ) := by
  rw [eval_Q]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
  gcongr

namespace Data

variable {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ)

theorem norm_f_le (m₀ : ℕ) (m : Fin N → ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D.f S p m₀ m z‖ ≤ ∑ j ∈ S, ‖p j‖ *
      (∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)) *
      ‖D.P j m‖ * Real.exp (R * ‖D.W j‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [term, norm_mul, norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  have hexp : ‖Complex.exp (z * D.W j)‖ ≤ Real.exp (R * ‖D.W j‖) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by
      rw [norm_mul]; gcongr))
  have hQ := norm_eval_Q_le (D.c j) z j.1 m₀ hz
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
  gcongr

end Data

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/SizeBox.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real

namespace Matveev.Baker

def box (N L : ℕ) : Finset (Idx N) :=
  Finset.range (L + 1) ×ˢ (Fintype.piFinset fun _ : Fin N ↦ Finset.range (L + 1)) ×ˢ
    Finset.range (L + 1)

lemma mem_box {N L : ℕ} {j : Idx N} :
    j ∈ box N L ↔ j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L := by
  simp [box]

lemma card_box (N L : ℕ) : (box N L).card = (L + 1) ^ (N + 2) := by
  simp [box, Finset.card_product, Fintype.card_piFinset]
  ring

namespace Data

variable {N : ℕ} (D : Data N) {L : ℕ} {B : ℝ}

section Bounds

variable (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B) (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B)
  {j : Idx N} (hj : j ∈ box N L)
include hB hj

omit hB in
include hβ₀ in
lemma norm_c_le : ‖D.c j‖ ≤ (L + 1) * B := by
  have h := (mem_box.mp hj).2.2
  rw [c, norm_mul, Complex.norm_natCast]
  gcongr
  · exact_mod_cast h.trans (Nat.le_succ L)

include hβ in
lemma norm_γ_le (r : Fin N) : ‖D.γ j r‖ ≤ 2 * (L + 1) * B := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have h1' : ((j.2.1 r : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast (h1 r).trans (Nat.le_succ L)
  have h2' : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
  calc ‖D.γ j r‖ ≤ ‖((j.2.1 r : ℕ) : ℂ)‖ + ‖((j.2.2 : ℕ) : ℂ) * D.β r‖ := norm_add_le _ _
    _ ≤ (L + 1) + (L + 1) * B := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        gcongr
        exact hβ r
    _ ≤ 2 * (L + 1) * B := by nlinarith

include hβ hℓ in
lemma norm_P_le {T : ℕ} (m : Fin N → ℕ) (hm : ∑ r, m r ≤ T) :
    ‖D.P j m‖ ≤ (2 * (L + 1) * B ^ 2) ^ T := by
  have hbase : 1 ≤ 2 * ((L : ℝ) + 1) * B ^ 2 := by
    have : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  rw [P, norm_prod]
  calc ∏ r, ‖(D.γ j r * D.ℓ r) ^ m r‖ ≤ ∏ r, (2 * (L + 1) * B ^ 2) ^ m r := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_
        rw [norm_pow, norm_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc ‖D.γ j r‖ * ‖D.ℓ r‖ ≤ (2 * (L + 1) * B) * B :=
              mul_le_mul (norm_γ_le D hB hβ hj r) (hℓ r) (norm_nonneg _)
                (mul_nonneg (by positivity) (by linarith))
          _ = 2 * (L + 1) * B ^ 2 := by ring
    _ = (2 * (L + 1) * B ^ 2) ^ ∑ r, m r := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_right₀ hbase hm

include hβ hβ₀ hℓ in
lemma norm_W_le : ‖D.W j‖ ≤ 2 * (N + 1) * (L + 1) * B ^ 2 := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hc := norm_c_le D hβ₀ hj
  have hsum : ‖∑ r, D.γ j r * D.ℓ r‖ ≤ N * (2 * (L + 1) * B ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖D.γ j r * D.ℓ r‖ ≤ ∑ _r : Fin N, 2 * (L + 1) * B ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul]
          have := norm_γ_le D hB hβ hj r
          calc ‖D.γ j r‖ * ‖D.ℓ r‖ ≤ (2 * (L + 1) * B) * B := by gcongr; exact hℓ r
            _ = 2 * (L + 1) * B ^ 2 := by ring
      _ = N * (2 * (L + 1) * B ^ 2) := by simp
  calc ‖D.W j‖ ≤ ‖D.c j‖ + ‖∑ r, D.γ j r * D.ℓ r‖ := norm_add_le _ _
    _ ≤ (L + 1) * B + N * (2 * (L + 1) * B ^ 2) := add_le_add hc hsum
    _ ≤ 2 * (N + 1) * (L + 1) * B ^ 2 := by
        have h1 : B ≤ 2 * B ^ 2 := by nlinarith
        have h2 : (L + 1) * B ≤ (L + 1) * (2 * B ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith

include hβ₀ in

lemma Qbar_le {T m₀ : ℕ} (hm₀ : m₀ ≤ T) {R : ℝ} (hR : 1 ≤ R) :
    ∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) ≤
      (T + 1) * (2 * (L + 1) * B) ^ T * R ^ L := by
  have hj1 := (mem_box.mp hj).1
  have hc := norm_c_le D hβ₀ hj
  have hLB : 1 ≤ ((L : ℝ) + 1) * B := one_le_mul_of_one_le_of_one_le (by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith) hB
  have hterm : ∀ μ ∈ Finset.range (m₀ + 1),
      ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) ≤
        (2 * (L + 1) * B) ^ T * R ^ L := by
    intro μ hμ
    rw [Finset.mem_range] at hμ
    have hch : ((m₀.choose μ : ℕ) : ℝ) ≤ 2 ^ m₀ := by exact_mod_cast Nat.choose_le_two_pow m₀ μ
    have hdesc : ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L + 1) * B) ^ μ := by
      calc ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ μ := by
            exact_mod_cast (Nat.descFactorial_le_pow _ _).trans
              (Nat.pow_le_pow_left (hj1.trans (Nat.le_succ L)) _)
        _ ≤ ((L + 1) * B) ^ μ := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hB
    have hX : (1 : ℝ) ≤ 2 * ((L + 1) * B) := by linarith
    calc ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)
        ≤ 2 ^ m₀ * ((L + 1) * B) ^ μ * ((L + 1) * B) ^ (m₀ - μ) * R ^ L := by
          rw [Nat.cast_mul]
          gcongr
          omega
      _ = (2 * ((L + 1) * B)) ^ m₀ * R ^ L := by
          rw [mul_assoc (2 ^ m₀), ← pow_add, Nat.add_sub_cancel' (by omega), ← mul_pow]
      _ ≤ (2 * ((L + 1) * B)) ^ T * R ^ L := by
          gcongr
      _ = (2 * (L + 1) * B) ^ T * R ^ L := by ring
  calc _ ≤ ∑ _μ ∈ Finset.range (m₀ + 1), (2 * (L + 1) * B) ^ T * R ^ L := Finset.sum_le_sum hterm
    _ = ((m₀ : ℝ) + 1) * ((2 * (L + 1) * B) ^ T * R ^ L) := by simp
    _ ≤ ((T : ℝ) + 1) * ((2 * (L + 1) * B) ^ T * R ^ L) := by
        gcongr
    _ = _ := by ring

end Bounds

theorem norm_f_box_le_exp {B P X R : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) (p : Idx N → ℂ) (hP : 0 < P)
    (hp : ∀ j ∈ box N L, ‖p j‖ ≤ P) {T m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hR : 1 ≤ R) (hLX : (L : ℝ) + 1 ≤ X) (hTX : (T : ℝ) + 1 ≤ X) (hRX : R ≤ X) {z : ℂ}
    (hz : ‖z‖ ≤ R) :
    ‖D.f (box N L) p m₀ m z‖ ≤
      exp ((N + 3 + 2 * T + L) * log (4 * B ^ 2 * X) + log P +
        2 * (N + 1) * (L + 1) * B ^ 2 * R) := by
  have hB0 : 0 ≤ B := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hX1 : 1 ≤ X := by linarith
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set E := 4 * B ^ 2 * X with hE
  have hE0 : 0 < E := by positivity
  have hLE : (L : ℝ) + 1 ≤ E := by nlinarith
  have hTE : (T : ℝ) + 1 ≤ E := by nlinarith
  have hRE : R ≤ E := by nlinarith
  have h2E : 2 * ((L : ℝ) + 1) * B ≤ E := by nlinarith
  have h2E' : 2 * ((L : ℝ) + 1) * B ^ 2 ≤ E := by nlinarith
  set Wb := 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 with hWb
  set Bd := P * ((T + 1) * (2 * (L + 1) * B) ^ T * R ^ L) * (2 * (L + 1) * B ^ 2) ^ T *
    exp (Wb * R) with hBd
  have hterm : ∀ j ∈ box N L, ‖p j‖ * (∑ μ ∈ Finset.range (m₀ + 1),
      ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)) *
      ‖D.P j m‖ * exp (R * ‖D.W j‖) ≤ Bd := by
    intro j hj
    have h1 := hp j hj
    have h2 := Qbar_le D hB hβ₀ hj (T := T) (m₀ := m₀) (by omega) hR
    have h3 := norm_P_le D hB hβ hℓ hj m (T := T) (by omega)
    have h4 := norm_W_le D hB hβ hβ₀ hℓ hj
    have hQ0 : 0 ≤ ∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) :=
      Finset.sum_nonneg fun μ _ ↦ mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
    have hexp : exp (R * ‖D.W j‖) ≤ exp (Wb * R) := by
      rw [exp_le_exp, mul_comm]
      exact mul_le_mul_of_nonneg_right h4 (by linarith)
    rw [hBd]
    gcongr
  calc ‖D.f (box N L) p m₀ m z‖ ≤ _ := D.norm_f_le (box N L) p m₀ m hz
    _ ≤ ∑ _j ∈ box N L, Bd := Finset.sum_le_sum hterm
    _ = ((L : ℝ) + 1) ^ (N + 2) * Bd := by
        rw [Finset.sum_const, card_box, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ E ^ (N + 2) * (P * (E * E ^ T * E ^ L) * E ^ T * exp (Wb * R)) := by
        rw [hBd]
        gcongr
    _ = E ^ (N + 3 + 2 * T + L) * P * exp (Wb * R) := by ring
    _ = _ := by
        have hpow : E ^ (N + 3 + 2 * T + L) = exp (((N + 3 + 2 * T + L : ℕ) : ℝ) * log E) := by
          rw [exp_nat_mul, exp_log hE0]
        rw [exp_add, exp_add, exp_log hP, hpow]
        push_cast
        ring_nf

end Data

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/ValuesBakerPlaces.lean
   Grouped dependencies and retained only relevant source text.
-/

open Height Real Polynomial NumberField Finset AdmissibleAbsValues

namespace Matveev.Baker

abbrev Idx3 (N : ℕ) := ℕ × Idx N

noncomputable def F3 (K : Type*) [Field K] {N : ℕ} (h : ℕ) (i : Idx3 N) : Polynomial K :=
  bakerF h i.1 (i.2.1 + 1)

def lam3 {N : ℕ} (i : Idx3 N) : (Fin N → ℕ) × ℕ := i.2.2

def box3 (N La L : ℕ) : Finset (Idx3 N) := range (La + 1) ×ˢ box N L

lemma mem_box3 {N La L : ℕ} {i : Idx3 N} : i ∈ box3 N La L ↔ i.1 ≤ La ∧ i.2 ∈ box N L := by
  simp [box3]

lemma card_box3 (N La L : ℕ) : (box3 N La L).card = (La + 1) * (L + 1) ^ (N + 2) := by
  rw [box3, card_product, card_range, card_box]

noncomputable def bakerQB (La L h l m₀ V : ℕ) : ℕ :=
  m₀.factorial * V ^ m₀ * 2 ^ ((l + La + h + 1) * (L + 1)) * (L + 1) ^ m₀

namespace AlgData

variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N}
  {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hκ : IsSumBound v κ)
include hκ

section CharZero

variable [CharZero K]

lemma abv_QP3_le {La L h l m₀ V : ℕ} {i : Idx3 N} (hi : i ∈ box3 N La L)
    (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    v ((V : K) ^ m₀ * (QP ((lam3 i).2 * A.β₀) (F3 K h i) m₀).eval (l : K)) ≤
      κ (m₀ + 1) * (κ (bakerQB La L h l m₀ V) * max (v A.β₀) 1 ^ m₀) := by
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  obtain ⟨hlam0, -, hlamn⟩ := mem_box.mp hi2
  rw [F3, pow_mul_eval_QP_bakerF _ h i.1 (i.2.1 + 1) m₀ l V hV]
  have hmax : 0 ≤ max (v A.β₀) 1 := zero_le_one.trans (le_max_right _ _)
  have h := hκ.sum_le (range (m₀ + 1))
    (fun μ ↦ (bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ : K) * ((lam3 i).2 * A.β₀) ^ (m₀ - μ))
    (B := κ (bakerQB La L h l m₀ V) * max (v A.β₀) 1 ^ m₀)
    (mul_nonneg (hκ.nonneg _) (pow_nonneg hmax _)) ?_
  · simpa using h
  intro μ hμ
  have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (mem_range.mp hμ)

  have hN : bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) ≤
      bakerQB La L h l m₀ V := by
    have h1 : bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ ≤
        m₀.factorial * V ^ m₀ * 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) := by
      exact_mod_cast bakerCoeff_le h i.1 (i.2.1 + 1) m₀ l V μ hμ' hV
    have h2 : 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) ≤ 2 ^ ((l + La + h + 1) * (L + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))
    have h3 : (lam3 i).2 ^ (m₀ - μ) ≤ (L + 1) ^ m₀ :=
      (Nat.pow_le_pow_left (by simp only [lam3]; omega) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
    unfold bakerQB
    calc bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ)
        ≤ m₀.factorial * V ^ m₀ * 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) * (L + 1) ^ m₀ :=
          Nat.mul_le_mul h1 h3
      _ ≤ _ := by gcongr
  have heq : (bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ : K) * ((lam3 i).2 * A.β₀) ^ (m₀ - μ) =
      ((bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) : ℕ) : K) *
        A.β₀ ^ (m₀ - μ) := by
    push_cast; ring
  rw [heq, v.map_mul, v.map_pow]
  refine mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hN)) ?_ (pow_nonneg (v.nonneg _) _)
    (hκ.nonneg _)
  calc v A.β₀ ^ (m₀ - μ) ≤ max (v A.β₀) 1 ^ (m₀ - μ) :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v A.β₀) 1 ^ m₀ := pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le _ _)

lemma abv_τ3_le {La L h l m₀ V : ℕ} (m : Fin N → ℕ) {i : Idx3 N} (hi : i ∈ box3 N La L)
    (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    v ((V : K) ^ m₀ * A.τG (F3 K h) lam3 i m₀ m l) ≤
      κ (m₀ + 1) * κ (bakerQB La L h l m₀ V) * (κ 2 * κ L) ^ (∑ r, m r) *
        ∏ x, max (v (A.vars x)) 1 ^ expo L l m₀ m x := by
  obtain ⟨-, hi2⟩ := mem_box3.mp hi
  obtain ⟨-, hlamr, hlamn⟩ := mem_box.mp hi2
  have hQ := abv_QP3_le (A := A) hκ hi hV (m₀ := m₀)
  have hj : (∀ r, ((0 : ℕ), lam3 i).2.1 r ≤ L) ∧ ((0 : ℕ), lam3 i).2.2 ≤ L := ⟨hlamr, hlamn⟩
  have hγ : v (∏ r, A.γ (0, lam3 i) r ^ m r) ≤
      ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r := by
    rw [v.map_prod]
    exact prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun r _ ↦ by
      rw [v.map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (abv_γ_le hκ hj r) _
  have hpow : ∀ (x : K) (e : ℕ), e ≤ L → v (x ^ (l * e)) ≤ max (v x) 1 ^ (l * L) :=
    fun x e he ↦ by
      rw [v.map_pow]
      exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (Nat.mul_le_mul_left l he))
  have hα : v ((∏ r, A.α r ^ (l * (lam3 i).1 r)) * A.αn ^ (l * (lam3 i).2)) ≤
      (∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L) := by
    rw [v.map_mul, v.map_prod]
    exact mul_le_mul (prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun r _ ↦ hpow _ _ (hlamr r))
      (hpow _ _ hlamn) (v.nonneg _) (by positivity)
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  have hQnn : 0 ≤ κ (m₀ + 1) * (κ (bakerQB La L h l m₀ V) * max (v A.β₀) 1 ^ m₀) :=
    mul_nonneg (h0 _) (mul_nonneg (h0 _) (pow_nonneg (hmax _) _))
  have hΓnn : 0 ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r :=
    prod_nonneg fun r _ ↦ pow_nonneg (mul_nonneg (h0 _) (mul_nonneg (h0 _) (hmax _))) _
  have hsplit : (V : K) ^ m₀ * A.τG (F3 K h) lam3 i m₀ m l =
      ((V : K) ^ m₀ * (QP ((lam3 i).2 * A.β₀) (F3 K h i) m₀).eval (l : K)) *
        (∏ r, A.γ (0, lam3 i) r ^ m r) *
        ((∏ r, A.α r ^ (l * (lam3 i).1 r)) * A.αn ^ (l * (lam3 i).2)) := by
    rw [τG]; ring
  calc v ((V : K) ^ m₀ * A.τG (F3 K h) lam3 i m₀ m l)
      ≤ (κ (m₀ + 1) * (κ (bakerQB La L h l m₀ V) * max (v A.β₀) 1 ^ m₀)) *
          (∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r) *
          ((∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L)) := by
        rw [hsplit, v.map_mul, v.map_mul]
        exact mul_le_mul (mul_le_mul hQ hγ (v.nonneg _) hQnn) hα (v.nonneg _)
          (mul_nonneg hQnn hΓnn)
    _ = _ := by
        rw [prod_vars_expo]
        simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
        ring

theorem abv_ξ3_le (p : Idx3 N → ℤ) {La L h l m₀ V P : ℕ} (m : Fin N → ℕ)
    (hV : ∀ a ≤ La, ∀ j < h, l + a + j + 1 ∣ V) (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P) :
    v ((V : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) ≤
      κ (box3 N La L).card * (κ P * (κ (m₀ + 1) * κ (bakerQB La L h l m₀ V) *
        (κ 2 * κ L) ^ (∑ r, m r) * ∏ x, max (v (A.vars x)) 1 ^ expo L l m₀ m x)) := by
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  rw [ξG, mul_sum]
  refine hκ.sum_le _ _ (mul_nonneg (h0 _) (mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _))
    (pow_nonneg (mul_nonneg (h0 _) (h0 _)) _))
    (prod_nonneg fun x _ ↦ pow_nonneg (hmax _) _))) fun i hi ↦ ?_
  rw [mul_left_comm, v.map_mul]
  exact mul_le_mul ((abv_intCast_le hκ _).trans (hκ.mono (hp i hi)))
    (abv_τ3_le hκ m hi (hV i.1 (mem_box3.mp hi).1)) (v.nonneg _) (h0 _)

end CharZero

omit hκ

variable [NumberField K]

theorem logHeight₁_ξ3_le_places (p : Idx3 N → ℤ) {La L h l m₀ V P : ℕ} (m : Fin N → ℕ)
    (hV : ∀ a ≤ La, ∀ j < h, l + a + j + 1 ∣ V) (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P) :
    logHeight₁ ((V : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) ≤
      Module.finrank ℚ K * log (max (((box3 N La L).card * P * (m₀ + 1) *
        bakerQB La L h l m₀ V * (2 * L) ^ (∑ r, m r) : ℕ) : ℝ) 1) +
      (((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r))) := by
  rw [← sum_expo_logHeight₁]
  refine logHeight₁_le_of_abv_le A.vars (expo L l m₀ m) (le_max_right _ _) (fun w ↦ ?_)
    fun v ↦ ?_
  · refine (abv_ξ3_le (IsSumBound.natCast w.val) p m hV hp).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (le_max_left _ _))
      (prod_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
    push_cast
    ring
  · simpa using abv_ξ3_le (IsSumBound.one (isNonarchimedean _ v.prop)) p m hV hp (A := A)

theorem log_norm_ξ3_ge (σ : K →+* ℂ) (p : Idx3 N → ℤ) {La L h l m₀ V : ℕ} (m : Fin N → ℕ)
    (hV1 : 1 ≤ V) :
    -(logHeight₁ ((V : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) + m₀ * log V) ≤
      log ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ := by
  set ξ := A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l
  have hL := neg_logHeight₁_le_log_norm σ ((V : K) ^ m₀ * ξ)
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV1
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast] at hL
  rcases eq_or_ne ‖σ ξ‖ 0 with h0 | h0
  · rw [h0, log_zero]
    have : 0 ≤ logHeight₁ ((V : K) ^ m₀ * ξ) := zero_le_logHeight₁ _
    have : 0 ≤ (m₀ : ℝ) * log V :=
      mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hV1))
    linarith
  rw [log_mul (pow_pos hV0 _).ne' h0, log_pow] at hL
  linarith

end AlgData

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/IntegralTerms.lean
   Grouped dependencies and retained only relevant source text.
-/

open NumberField Polynomial

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N)

def scale (δ L l m₀ : ℕ) (m : Fin N → ℕ) : ℕ := δ ^ (m₀ + ∑ r, m r + (N + 1) * (l * L))

noncomputable def Qd (δ l m₀ : ℕ) (j : Idx N) : K :=
  ∑ μ ∈ Finset.range (m₀ + 1),
    ((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) * δ ^ μ : ℕ) : K) *
      ((δ : K) * A.β₀) ^ (m₀ - μ)

noncomputable def Γd (δ : ℕ) (m : Fin N → ℕ) (j : Idx N) : K :=
  ∏ r, (((δ * j.2.1 r : ℕ) : K) + (j.2.2 : K) * ((δ : K) * A.β r)) ^ m r

noncomputable def Ad (δ L l : ℕ) (j : Idx N) : K :=
  (∏ r, ((δ ^ (l * (L - j.2.1 r)) : ℕ) : K) * ((δ : K) * A.α r) ^ (l * j.2.1 r)) *
    (((δ ^ (l * (L - j.2.2)) : ℕ) : K) * ((δ : K) * A.αn) ^ (l * j.2.2))

lemma pow_mul_pow_eq (δ : ℕ) (x : K) {L j : ℕ} (hj : j ≤ L) (l : ℕ) :
    (δ : K) ^ (l * L) * x ^ (l * j) = ((δ ^ (l * (L - j)) : ℕ) : K) * ((δ : K) * x) ^ (l * j) := by
  rw [mul_pow, ← mul_assoc, Nat.cast_pow, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj]

lemma pow_mul_eval_Q (δ l m₀ : ℕ) (j : Idx N) :
    (δ : K) ^ m₀ * (Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) = A.Qd δ l m₀ j := by
  rw [eval_Q, Finset.mul_sum, Qd]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
  have hδ : (δ : K) ^ m₀ = (δ : K) ^ μ * (δ : K) ^ (m₀ - μ) := by
    rw [← pow_add, Nat.add_sub_cancel' hμ']
  rw [hδ]
  push_cast
  ring

lemma pow_mul_prod_γ (δ : ℕ) (m : Fin N → ℕ) (j : Idx N) :
    (δ : K) ^ (∑ r, m r) * ∏ r, A.γ j r ^ m r = A.Γd δ m j := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Γd]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← mul_pow, γ]
  push_cast
  ring

lemma pow_mul_prod_α {δ L : ℕ} (l : ℕ) {j : Idx N} (hj : j ∈ box N L) :
    (δ : K) ^ ((N + 1) * (l * L)) * ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) =
      A.Ad δ L l j := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hsplit : (δ : K) ^ ((N + 1) * (l * L)) =
      (∏ _r : Fin N, (δ : K) ^ (l * L)) * (δ : K) ^ (l * L) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hsplit, Ad, ← pow_mul_pow_eq δ A.αn h2 l]
  rw [show ∀ a b c d : K, a * b * (c * d) = (a * c) * (b * d) from fun _ _ _ _ ↦ by ring,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun r _ ↦ pow_mul_pow_eq δ (A.α r) (h1 r) l

theorem scale_mul_τ (δ : ℕ) {L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {j : Idx N}
    (hj : j ∈ box N L) :
    (scale δ L l m₀ m : K) * A.τ j m₀ m l = A.Qd δ l m₀ j * A.Γd δ m j * A.Ad δ L l j := by
  rw [← A.pow_mul_eval_Q, ← A.pow_mul_prod_γ, ← A.pow_mul_prod_α l hj, scale, τ, Nat.cast_pow,
    pow_add, pow_add]
  ring

section Integral

variable {δ : ℕ} (hα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (hαn : IsIntegral ℤ ((δ : K) * A.αn))
  (hβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (hβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
include hα hαn hβ hβ₀

theorem isIntegral_scale_mul_τ {L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {j : Idx N}
    (hj : j ∈ box N L) : IsIntegral ℤ ((scale δ L l m₀ m : K) * A.τ j m₀ m l) := by
  rw [A.scale_mul_τ δ l m₀ m hj]
  refine ((IsIntegral.sum _ fun μ _ ↦ (isIntegral_natCast _).mul (hβ₀.pow _)).mul
    (IsIntegral.prod _ fun r _ ↦ ((isIntegral_natCast _).add
      ((isIntegral_natCast _).mul (hβ r))).pow _)).mul ?_
  exact (IsIntegral.prod _ fun r _ ↦ (isIntegral_natCast _).mul ((hα r).pow _)).mul
    ((isIntegral_natCast _).mul (hαn.pow _))

end Integral

section House

variable [NumberField K]

omit [NumberField K] in
lemma natCast_eq_intCast (n : ℕ) : (n : K) = ((n : ℤ) : K) := (Int.cast_natCast n).symm

lemma house_natCast (n : ℕ) : house (n : K) = n := by
  rw [natCast_eq_intCast, house_intCast]
  simp

lemma house_natCast_mul (n : ℕ) (x : K) : house ((n : K) * x) = n * house x := house_nat_mul x n

omit A in

lemma house_prod_le' {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  simpa [house, map_prod] using Finset.norm_prod_le s (fun i ↦ canonicalEmbedding K (f i))

variable {δ : ℕ} {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
  (hα : ∀ r, house ((δ : K) * A.α r) ≤ G) (hαn : house ((δ : K) * A.αn) ≤ G)
  (hβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (hβ₀ : house ((δ : K) * A.β₀) ≤ G)
  {L : ℕ} {j : Idx N} (hj : j ∈ box N L)
include hG hj

include hδG hβ₀ in
lemma house_Qd_le (l m₀ : ℕ) :
    house (A.Qd δ l m₀ j) ≤ (m₀ + 1) * ((2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L) := by
  obtain ⟨h0, -, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  refine (house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ μ ∈ Finset.range (m₀ + 1),
      house (((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) * δ ^ μ : ℕ)
        : K) * ((δ : K) * A.β₀) ^ (m₀ - μ)) ≤ (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L := by
    intro μ hμ
    have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    rw [house_natCast_mul, house_pow]
    push_cast
    have hL1 : ((j.1 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h0.trans (Nat.le_succ L)
    have hL2 : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
    have hch : ((m₀.choose μ : ℕ) : ℝ) ≤ 2 ^ m₀ := by exact_mod_cast Nat.choose_le_two_pow m₀ μ
    have hdesc : ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ μ := by
      calc ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((j.1 : ℕ) : ℝ) ^ μ := by
            exact_mod_cast Nat.descFactorial_le_pow _ _
        _ ≤ _ := by gcongr
    have hl : ((l : ℝ)) ^ (j.1 - μ) ≤ ((l : ℝ) + 1) ^ L := by
      calc ((l : ℝ)) ^ (j.1 - μ) ≤ ((l : ℝ) + 1) ^ (j.1 - μ) := by gcongr; linarith
        _ ≤ ((l : ℝ) + 1) ^ L := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
            (by omega)
    have hh := house_nonneg ((δ : K) * A.β₀)
    have hh' := pow_nonneg hh (m₀ - μ)
    have e1 : ((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ) = ((L : ℝ) + 1) ^ m₀ := by
      rw [← pow_add, Nat.add_sub_cancel' hμ']
    have e2 : G ^ μ * G ^ (m₀ - μ) = G ^ m₀ := by rw [← pow_add, Nat.add_sub_cancel' hμ']
    calc (m₀.choose μ : ℝ) * (j.1.descFactorial μ : ℝ) * (j.2.2 : ℝ) ^ (m₀ - μ) *
          (l : ℝ) ^ (j.1 - μ) * (δ : ℝ) ^ μ * house ((δ : K) * A.β₀) ^ (m₀ - μ)
        ≤ 2 ^ m₀ * ((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ) * ((l : ℝ) + 1) ^ L * G ^ μ *
            G ^ (m₀ - μ) := by
          gcongr
      _ = 2 ^ m₀ * (((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ)) * ((l : ℝ) + 1) ^ L *
            (G ^ μ * G ^ (m₀ - μ)) := by ring
      _ = (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L := by
          rw [e1, e2, mul_pow, mul_pow]
          ring
  calc ∑ μ ∈ Finset.range (m₀ + 1), house _ ≤
        ∑ _μ ∈ Finset.range (m₀ + 1), (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L :=
        Finset.sum_le_sum hterm
    _ = _ := by simp

include hδG hβ in
lemma house_Γd_le (m : Fin N → ℕ) :
    house (A.Γd δ m j) ≤ (2 * (L + 1) * G) ^ (∑ r, m r) := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  rw [Γd, ← Finset.prod_pow_eq_pow_sum]
  refine (house_prod_le' _ _).trans (Finset.prod_le_prod₀ (fun _ _ ↦ house_nonneg _)
    fun r _ ↦ ?_)
  rw [house_pow]
  refine pow_le_pow_left₀ (house_nonneg _) ?_ _
  have hL1 : ((j.2.1 r : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast (h1 r).trans (Nat.le_succ L)
  have hL2 : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
  calc house (((δ * j.2.1 r : ℕ) : K) + (j.2.2 : K) * ((δ : K) * A.β r))
      ≤ house ((δ * j.2.1 r : ℕ) : K) + house ((j.2.2 : K) * ((δ : K) * A.β r)) :=
        house_add_le _ _
    _ = (δ : ℝ) * j.2.1 r + j.2.2 * house ((δ : K) * A.β r) := by
        rw [house_natCast, house_natCast_mul]; push_cast; ring
    _ ≤ G * (L + 1) + (L + 1) * G := by
        have hb := hβ r
        have hh := house_nonneg ((δ : K) * A.β r)
        gcongr
    _ = 2 * (L + 1) * G := by ring

include hδG hα hαn in
lemma house_Ad_le (l : ℕ) : house (A.Ad δ L l j) ≤ G ^ ((N + 1) * (l * L)) := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  have hfac : ∀ (x : K) (e : ℕ), e ≤ L → house ((δ : K) * x) ≤ G →
      house (((δ ^ (l * (L - e)) : ℕ) : K) * ((δ : K) * x) ^ (l * e)) ≤ G ^ (l * L) := by
    intro x e he hx
    rw [house_natCast_mul, house_pow]
    push_cast
    have hh := house_nonneg ((δ : K) * x)
    have hh' := pow_nonneg hh (l * e)
    calc (δ : ℝ) ^ (l * (L - e)) * house ((δ : K) * x) ^ (l * e)
        ≤ G ^ (l * (L - e)) * G ^ (l * e) := by
          gcongr
      _ = G ^ (l * L) := by rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel he]
  rw [Ad]
  refine (house_mul_le _ _).trans ?_
  calc house (∏ r, ((δ ^ (l * (L - j.2.1 r)) : ℕ) : K) * ((δ : K) * A.α r) ^ (l * j.2.1 r)) *
        house (((δ ^ (l * (L - j.2.2)) : ℕ) : K) * ((δ : K) * A.αn) ^ (l * j.2.2))
      ≤ (∏ _r : Fin N, G ^ (l * L)) * G ^ (l * L) := by
        refine mul_le_mul ((house_prod_le' _ _).trans (Finset.prod_le_prod₀
          (fun _ _ ↦ house_nonneg _) fun r _ ↦ hfac _ _ (h1 r) (hα r))) (hfac _ _ h2 hαn)
          (house_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hG0 _)
    _ = G ^ ((N + 1) * (l * L)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
        congr 1
        ring

include hδG hα hαn hβ hβ₀ in

theorem house_scale_mul_τ_le (l m₀ : ℕ) (m : Fin N → ℕ) :
    house ((scale δ L l m₀ m : K) * A.τ j m₀ m l) ≤
      (m₀ + 1) * ((2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L) * (2 * (L + 1) * G) ^ (∑ r, m r) *
        G ^ ((N + 1) * (l * L)) := by
  rw [A.scale_mul_τ δ l m₀ m hj]
  refine (house_mul_le _ _).trans ?_
  refine mul_le_mul ((house_mul_le _ _).trans ?_) (A.house_Ad_le hG hδG hα hαn hj l)
    (house_nonneg _) (by positivity)
  exact mul_le_mul (A.house_Qd_le hG hδG hβ₀ hj l m₀) (A.house_Γd_le hG hδG hβ hj m)
    (house_nonneg _) (by positivity)

end House

end Matveev.Baker.AlgData

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/OrderOfVanishing.lean
   Grouped dependencies and retained only relevant source text.
-/

namespace Matveev

theorem natCast_le_analyticOrderAt_iff_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f z ↔ ∀ k < n, iteratedDeriv k f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf

theorem natCast_le_analyticOrderAt_of_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) {n : ℕ} (h : ∀ k < n, iteratedDeriv k f z = 0) :
    (n : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv hf n).mpr h

theorem natCast_le_analyticOrderAt_iff_iteratedDeriv' {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (z : ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f z ↔ ∀ k < n, iteratedDeriv k f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv (hf.analyticAt z) n

theorem natCast_le_analyticOrderAt_of_iteratedDeriv' {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {z : ℂ} {n : ℕ} (h : ∀ k < n, iteratedDeriv k f z = 0) :
    (n : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv' hf z n).mpr h

theorem natCast_le_analyticOrderAt_on {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set ℂ} {m : ℂ → ℕ} (h : ∀ z ∈ s, ∀ k < m z, iteratedDeriv k f z = 0) :
    ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z := fun z hz ↦
  natCast_le_analyticOrderAt_of_iteratedDeriv' hf (h z hz)

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Schwarz.lean
   Grouped dependencies and retained only relevant source text.
-/

open Metric Real MeromorphicOn

namespace Matveev

lemma sum_le_finsum_divisor {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hfc : f c ≠ 0)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ∑ z ∈ s, (m z : ℤ) ≤ ∑ᶠ u, divisor f (closedBall c r) u := by
  classical
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hne : ∀ z ∈ closedBall c r, analyticOrderAt f z ≠ ⊤ := fun z hz ↦
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected hc hz
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hfc)]; exact ENat.zero_ne_top)
  have hdiv : ∀ z ∈ s, (m z : ℤ) ≤ divisor f (closedBall c r) z := fun z hz ↦ by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hne z (hs z hz))
    rw [hf.divisor_apply (hs z hz), ← hk]
    have hmk : m z ≤ k := by exact_mod_cast hk ▸ hm z hz
    simpa using (Nat.cast_le (α := ℤ)).mpr hmk
  have hfin := (divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  rw [finsum_eq_sum_of_support_subset _ (s := s ∪ hfin.toFinset)
    (fun u hu ↦ by simp [hu])]
  calc ∑ z ∈ s, (m z : ℤ) ≤ ∑ z ∈ s, divisor f (closedBall c r) z := Finset.sum_le_sum hdiv
    _ ≤ ∑ z ∈ s ∪ hfin.toFinset, divisor f (closedBall c r) z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun u _ _ ↦ by simpa using hf.divisor_nonneg u

theorem norm_le_of_zeros {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ‖f c‖ ≤ M * (r / R) ^ (∑ z ∈ s, m z) := by
  have hR : 0 < R := hr.trans hrR
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  rcases eq_or_ne (f c) 0 with hfc | hfc
  · rw [hfc, norm_zero]
    positivity
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR.le)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M) (f := f)
    (abs_pos.mpr hr.ne') (by rw [abs_of_pos hr, abs_of_pos hR]; exact hrR) hM
    (by rwa [abs_of_pos hR]) hfc (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at hJ
  have hsub := sum_le_finsum_divisor hr hfr hfc s hs m hm
  have hcast : ((∑ z ∈ s, m z : ℕ) : ℝ) ≤ ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) := by
    exact_mod_cast hsub
  have hpos : 0 < log (R / r) := log_pos ((one_lt_div hr).mpr hrR)
  have hfcpos : 0 < ‖f c‖ := norm_pos_iff.mpr hfc
  have hN : ((∑ z ∈ s, m z : ℕ) : ℝ) * log (R / r) ≤ log M - log ‖f c‖ := by
    rw [← log_div hM0.ne' hfcpos.ne']
    exact (le_div_iff₀ hpos).mp (hcast.trans hJ)
  have hrev : log (r / R) = -log (R / r) := by rw [← log_inv, inv_div]
  rw [← log_le_log_iff hfcpos (by positivity), log_mul hM0.ne' (by positivity), log_pow, hrev]
  linarith

theorem norm_le_of_zeros' {f : ℂ → ℂ} {c w : ℂ} {ρ R M : ℝ} (hρ : 0 < ρ) (hρR : 3 * ρ < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hbound : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) (hw : w ∈ closedBall c ρ)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c ρ) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ‖f w‖ ≤ M * (2 * ρ / (R - ρ)) ^ (∑ z ∈ s, m z) := by
  have hwc : dist w c ≤ ρ := mem_closedBall.mp hw

  have hsubset : closedBall w (R - ρ) ⊆ closedBall c R := fun z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z w c]
  refine norm_le_of_zeros (c := w) (by linarith) (by linarith) hM (hf.mono hsubset)
    (fun z hz ↦ hbound z (hsubset (sphere_subset_closedBall hz))) s (fun z hz ↦ ?_) m hm
  have hzc : dist z c ≤ ρ := mem_closedBall.mp (hs z hz)
  rw [mem_closedBall]
  linarith [dist_triangle z c w, dist_comm w c]

end Matveev

end
