import Conjectures.Goldbach.PolynomialTripleCollisions.AbcObstruction
import Conjectures.Goldbach.PolynomialTripleCollisions.AbcWitt
import Conjectures.Goldbach.PolynomialTripleCollisions.AbcZero
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationGauge
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationPolynomial
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1.
The original files are identified below. Modified for version 4.36.0 by
combining sections, updating proof steps, and using explicit expressions
and standard instances. See the distributed license for details.
-/

-- Source lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerCriterion.lean
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open OAI.NumberTheory.Transcendence.Arith

def clearedJacobian {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (Z : MvPolynomial I R) (N : I → MvPolynomial I R) : MvPolynomial I R :=
  Matrix.det (Matrix.of fun i j =>
    Z * MvPolynomial.pderiv j (N i) - N i * MvPolynomial.pderiv j Z)

def IntegerJacobianBound : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] [DecidableEq A] [Nontrivial A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z ≠ 0 → (∀ a i, N a i ≠ 0) → (∀ a, clearedJacobian Z (N a) ≠ 0) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (P : MvPolynomial I ℤ) (H₀ : ℝ), P ≠ 0 ∧
    ∀ (x : I → ℤ) (y : A → I → ℤ),
      MvPolynomial.eval x P ≠ 0 →
      (∀ i, x i ≠ 0) →
      (∀ a i, y a i ≠ 0) →
      MvPolynomial.eval x Z ≠ 0 →
      (∀ a, MvPolynomial.eval x (clearedJacobian Z (N a)) ≠ 0) →
      (∀ a i, MvPolynomial.eval x (N a i) = MvPolynomial.eval x Z * y a i) →
      ∀ H : ℝ, H₀ ≤ H →
      (∀ i, |(x i : ℝ)| ≤ Real.exp H) →
      (∀ a i, |(y a i : ℝ)| ≤ Real.exp H) →
      ∀ c : Place ℚ → A,
      Gauge.mean (fun v : Place ℚ =>
        Real.log (v.abv (MvPolynomial.eval x (clearedJacobian Z (N (c v))))) -
        Gauge.arch v (∑ i, Real.log |(y (c v) i : ℝ)|)) ≤ ε * H

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/ObstructionCriterion.lean
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

variable {σ α : Type}

def charge [Fintype σ] (q : α → MvPolynomial σ ℤ) (c : α → σ → ℝ)
    (x : σ → ℤ) (a : α) (v : Place ℚ) : ℝ :=
  log (v.abv (eval x (q a) : ℚ)) + Gauge.arch v (∑ i, c a i * log (x i))

variable {m p : ℕ} [Fact p.Prime]

def Reps [DecidableEq σ] (pts : Set (σ → ℤ)) (q : α → MvPolynomial σ ℤ) (c : α → σ → ℝ)
    (D : ℕ) (δ : ℝ) (Ψ : WP σ (m+1) (ZMod p)) : Prop :=
  ∀ a, ∃ R : WP σ (m+1) (ZMod p),
    (∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (c a i * D) R) ∧
    ∀ x ∈ pts, Jet (fun i => (x i : W p (m+1) (ZMod p))) (δ * D)
      (aeval (fun i => X (i, 0)) (q a) ^ D * R) Ψ

def ArithmeticObstruction : Prop :=
  ∀ {σ α τ : Type} [Fintype σ] [DecidableEq σ] [Fintype α] [Nontrivial α] [Fintype τ]
    (pr : τ → σ) (_ : Function.Injective pr)
    (pts : ℕ → Set (σ → ℤ)) (q : α → MvPolynomial σ ℤ) (c : α → σ → ℝ),
    (∀ a i, 0 ≤ c a i) →
    ∀ (m : ℕ) (δ B : ℝ), 10^6 ≤ m+1 → 0 < δ → 0 < B →
    (∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ m
      ∃ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧
        Reps (pts p) q c D δ (rename (Prod.map pr id) Ψ)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧ ∃ H₀ : ℝ,
      ∀ H ≥ H₀, ∀ x : σ → ℤ, (∀ᶠ p in atTop, p.Prime → x ∈ pts p) →
        (∀ i, |(x i : ℝ)| ≤ exp H) → eval (x ∘ pr) g ≠ 0 →
        (∀ a, eval x (q a) ≠ 0) →
        ∀ a : Place ℚ → α, -ε * H ≤ Gauge.mean fun v => charge q c x (a v) v

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/DigitScales.lean
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

structure Plan (σ α : Type) where
  q : α → MvPolynomial σ ℤ
  K : α → ℝ
  K_nn : ∀ a, 0 ≤ K a

namespace Plan
variable {σ α : Type} (g : Plan σ α)

def price (z : σ → ℤ) (r : ℝ) (a : α) (v : Place ℚ) : ℝ :=
  log (v.abv (eval z (g.q a) : ℚ)) + Gauge.arch v (r * g.K a)

structure Point (u k h : ℝ) (z : σ → ℤ) (r : ℝ) : Prop where
  floor : 1 ≤ u * h
  small : ∀ i, |(z i : ℝ)| ≤ exp (2 * h / k)
  nn : 0 ≤ r
  width : r ≤ h
  bound : ∀ i, |(z i : ℝ)| + 1 ≤ exp r
  width_deg : ∀ a, r * (g.q a).totalDegree ≤ h
  width_budget : ∀ a, r * g.K a ≤ h
  q_ne : ∀ a, eval z (g.q a) ≠ 0
  q_bound : ∀ a, ‖translate z (g.q a)‖ ≤ exp h
  saved : ∃ a : Place ℚ → α,
    (Gauge.mean fun v => g.price z r (a v) v) ≤ -(50 * u) * h

def Covered (s : ℕ) [NeZero s] (E u : ℝ) (pts : Set (σ → ℤ)) : Prop :=
  ∀ sel : Finset (σ → ℤ), (sel : Set (σ → ℤ)) ⊆ pts →
    ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ (s - 1)
      let zw (z : σ → ℤ) (i : σ) : W p s (ZMod p) := z i
      ∃ Ψ : WP σ s (ZMod p),
        (∀ z ∈ sel, ¬ Low (wt p) (u * D) (shift (zw z) Ψ)) ∧
        ∀ a, ∃ R : WP σ s (ZMod p),
          Deg (wt p) (g.K a * D) R ∧ Deg (energy p) (E * D) R ∧
          ∀ z ∈ sel, Jet (zw z) (2 * u * D)
            (aeval (fun i => X (i, 0)) (g.q a) ^ D * R) Ψ

end Plan

def Obstruction : Prop :=
  ∀ {α : Type} [Fintype α] [Nontrivial α]
    (s : ℕ) [NeZero s] (E u : ℝ), 10^6 ≤ s → 0 ≤ E → 0 < u → u ≤ 1/100 →
    ∀ᶠ k : ℝ in atTop,
      ∀ {σ : Type} [Fintype σ] [Nonempty σ] (g : Plan σ α) (pts : Set (σ → ℤ)),
        g.Covered s E u pts → ∀ᶠ h : ℝ in atTop, ∀ z ∈ pts, ∀ r, ¬ g.Point u k h z r

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerProbes.lean
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ α : Type}

def J (u : ℝ) (T : ℕ) : ℕ := ⌊2 * u * T⌋₊

namespace Plan

variable (g : Plan σ α)

def L (T j : ℕ) (a : α) : ℕ := ⌈g.K a * T + 2 * j * (g.q a).totalDegree⌉₊ + j

abbrev Row (T j : ℕ) := (a : α) × Mon σ (g.L T j a)

def S [DecidableEq α] (T j : ℕ) (z : σ → ℤ) (a : α) : Matrix (g.Row T j) (Mon σ j) ℤ :=
  Matrix.of fun b m => if b.1 = a then
    coeff m.val (translate z (g.q a ^ (T - 2*j) * monomial b.2.val 1)) else 0

end Plan

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal

private abbrev scale (h : ℝ) : RingSeminorm (MvPolynomial σ ℤ) :=
  l1 (SeminormedRing.toRingSeminorm ℤ) (fun _ => NNReal.mk (exp (-h)) (exp_pos _).le)

private theorem scale_le_norm {h : ℝ} (hh : 0 ≤ h) (P : MvPolynomial σ ℤ) :
    scale h P ≤ ‖P‖ := by
  rw [norm_eq_l1, ← mul_one (l1 _ 1 P)]
  refine l1_le_of_radiusWeight_le _ fun d _ => ?_
  rw [radiusWeight_const]
  exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hh))

private theorem after_shrink {h : ℝ} (hh : 0 ≤ h) (P : MvPolynomial σ ℤ)
    (hp : constantCoeff P ≠ 0) (hbig : ‖P‖ ≤ exp h) :
    scale h P ≤ 2 * ‖constantCoeff P‖ := by
  classical
  have h0 : 0 ∈ P.support := mem_support_iff.mpr hp
  have hb : 1 ≤ ‖constantCoeff P‖ := by
    rw [Int.norm_eq_abs]
    exact_mod_cast (Int.one_le_abs hp)
  rw [two_mul, scale, l1_apply, ← Finset.add_sum_erase _ _ h0, radiusWeight_zero, mul_one]
  refine add_le_add le_rfl (le_trans ?_ hb)
  calc
    _ ≤ ∑ d ∈ P.support.erase 0, ‖coeff d P‖ * exp (-h) := by
      refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (norm_nonneg (coeff d P))
      rw [radiusWeight_const]
      exact pow_le_of_le_one (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hh))
        (mt d.degree_eq_zero_iff.mp (Finset.mem_erase.mp hd).1)
    _ ≤ ‖P‖ * exp (-h) := by
      rw [← Finset.sum_mul, norm_eq_sum]
      exact mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; positivity))
        (exp_pos _).le
    _ ≤ exp h * exp (-h) := by gcongr
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

private theorem scale_coeff_le {h : ℝ} (hh : 0 ≤ h) {B : ℝ} {j : ℕ} (m : Mon σ j)
    {P : MvPolynomial σ ℤ} (hP : scale h P ≤ exp B) :
    ‖coeff m.val P‖ ≤ exp (B + j * h) := by
  have h1 := le_trans (coeff_weight_le_l1 _ _ m.val P) hP
  rw [radiusWeight_const, NNReal.coe_mk, ← exp_nat_mul] at h1
  refine (mul_le_mul_iff_left₀ (exp_pos _)).mp (h1.trans ?_)
  rw [← exp_add]
  apply exp_le_exp.mpr
  linear_combination h * ((Nat.cast_le (α := ℝ)).mpr m.le)

theorem norm_translate_le {r : ℝ} (hr : 0 ≤ r) {z : σ → ℤ}
    (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp r) (P : MvPolynomial σ ℤ) :
    ‖translate z P‖ ≤ ‖P‖ * exp (P.totalDegree * r) := by
  rw [exp_nat_mul]
  have hb (i : σ) : ‖C (z i) + X i‖ ≤ exp r := by
    refine (norm_add_le ..).trans ?_
    rw [norm_X, norm_C, Int.norm_eq_abs]
    exact hz i
  exact norm_bind₁_le_pow (one_le_exp hr) hb P

namespace Plan.Point

variable {g : Plan σ α} {u k h r : ℝ} {z : σ → ℤ} (pt : g.Point u k h z r)
include pt

theorem h_nn : 0 ≤ h := pt.nn.trans pt.width

theorem log_le (a : α) : log (eval z (g.q a)) ≤ h := by
  rw [← Real.log_abs, ← Int.norm_eq_abs, ← constantCoeff_translate, constantCoeff_eq]
  have hn := pt.q_ne a
  rw [← constantCoeff_translate, constantCoeff_eq] at hn
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hn)).mpr
    ((norm_coeff_le ..).trans (pt.q_bound a))

private theorem scale_power (b : ℕ) (hb : b ≠ 0) (a : α) :
    scale h ((translate z (g.q a)) ^ b) ≤ exp (b * (1 + log (eval z (g.q a)))) := by
  rw [exp_nat_mul]
  refine (map_pow_le_pow _ _ hb).trans (pow_le_pow_left₀ (apply_nonneg ..) ?_ b)
  have hn := pt.q_ne a
  rw [← constantCoeff_translate] at hn
  refine (after_shrink pt.h_nn _ hn (pt.q_bound a)).trans ?_
  rw [exp_add, ← Real.log_abs, ← Int.norm_eq_abs, ← constantCoeff_translate,
    Real.exp_log (norm_pos_iff.mpr hn)]
  gcongr
  exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp _)

private theorem scale_monomial {d : ℕ} (i : Mon σ d) :
    scale h (translate z (monomial i.val 1)) ≤ exp (d * r) := by
  refine (scale_le_norm pt.h_nn _).trans ((norm_translate_le pt.nn pt.bound _).trans ?_)
  rw [norm_monomial, norm_one, one_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((totalDegree_monomial_le ..).trans i.le)) pt.nn)

private theorem arch_book {T j : ℕ} (hj : 1 ≤ j) (hjT : (j : ℝ) ≤ 2 * u * T)
    (a : α) :
    let t := log (eval z (g.q a))
    ((T : ℝ) - 2*j) * (1+t) + g.L T j a * r + j*h ≤
      ((T : ℝ) - 3*j) * (t + r * g.K a) + 19*u*T*h := by
  intro t
  have hh := pt.h_nn
  have hr := pt.nn
  have hw := pt.width
  have hK := g.K_nn a
  have hj' : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have ht : t ≤ h := pt.log_le a
  unfold L
  rw [Nat.cast_add]
  let B := g.K a * T + 2 * j * (g.q a).totalDegree
  have hB : 0 ≤ B := by unfold B; positivity
  have hceil := (Nat.ceil_lt_add_one hB).le
  unfold B at hceil
  linear_combination
    r * hceil + (j : ℝ) * ht + 3 * (j : ℝ) * pt.width_budget a + 2 * (j : ℝ) * pt.width_deg a +
    hw + h * hj' + (j : ℝ) * hw +
    9 * h * hjT + (T : ℝ) * pt.floor +
    (2 * (Nat.cast_nonneg (α := ℝ) j))

private theorem norm_S [DecidableEq α] {T j : ℕ} (hj : 1 ≤ j)
    (hjT : (j : ℝ) ≤ 2 * u * T) (hjt : 3*j ≤ T)
    (a : α) (b : g.Row T j) (m : Mon σ j) :
    ‖g.S T j z a b m‖ ≤ exp (((T : ℝ) - 3*j) *
      (log (eval z (g.q a)) + r * g.K a) + 19*u*T*h) := by
  rcases b with ⟨a', i⟩
  rw [S, Matrix.of_apply]
  by_cases h' : a' = a
  swap
  · rw [ite_eq_right (by exact h'), norm_zero]
    exact (exp_pos _).le
  subst a'
  rw [ite_eq_left rfl]
  refine le_trans ?_ (exp_le_exp.mpr (pt.arch_book hj hjT a))
  apply scale_coeff_le pt.h_nn m
  rw [map_mul, map_pow, Real.exp_add,
    show (T : ℝ) - 2*j = ((T - 2*j : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; rfl]
  exact (map_mul_le_mul _ _ _).trans
    (mul_le_mul (pt.scale_power _ (by omega) a) (pt.scale_monomial i)
      (apply_nonneg ..) (exp_pos _).le)

omit pt in
private theorem dvd_S [DecidableEq α] (g : Plan σ α) (T j : ℕ) (z : σ → ℤ)
    (a : α) (b : g.Row T j) (m : Mon σ j) :
    eval z (g.q a) ^ (T - 3*j) ∣ g.S T j z a b m := by
  rw [S, Matrix.of_apply]
  split
  · rw [map_mul, map_pow]
    rw [show T - 3*j = T - 2*j - j by omega]
    simpa only [Finset.prod_singleton, constantCoeff_translate] using
      OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul ({()} : Finset Unit) (fun _ => translate z (g.q a))
        (fun _ => T - 2*j) (translate z (monomial b.2.val 1)) m.val m.le
  · exact dvd_zero _

omit pt in
private theorem inf_int (v : Place ℚ) (hv : v.IsInf) (x : ℤ) : v.abv (x : ℚ) = ‖x‖ := by
  cases v with
  | inf w => exact w.map_intCast _
  | fin v => exact (Place.not_isInf_fin _ hv).elim

private theorem cost [DecidableEq α] {T j : ℕ} (hj : 1 ≤ j)
    (hjT : (j : ℝ) ≤ 2 * u * T) (hjt : 3*j ≤ T)
    (a : α) (v : Place ℚ) (b : g.Row T j) (m : Mon σ j) :
    v.abv (g.S T j z a b m : ℚ) ≤ exp (((T : ℝ) - 3*j) * g.price z r a v +
      Gauge.arch v (19*u*T*h)) := by
  by_cases hv : v.IsInf
  · rw [price, inf_int v hv, Gauge.arch_eq (v := v) hv, Gauge.arch_eq (v := v) hv,
      inf_int v hv, Int.norm_eq_abs (eval z _), Real.log_abs]
    exact pt.norm_S hj hjT hjt a b m
  rw [price, Gauge.arch_eq_zero (v := v) hv, Gauge.arch_eq_zero (v := v) hv, add_zero, add_zero,
    show (T : ℝ) - 3*j = ((T - 3*j : ℕ) : ℝ) by rw [Nat.cast_sub hjt]; push_cast; rfl,
    Real.exp_nat_mul]
  obtain ⟨d, hd⟩ := dvd_S g T j z a b m
  rw [hd, Int.cast_mul, Int.cast_pow, map_mul, map_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (v.abv.nonneg _) _)
    ((v.isNonarchimedean hv).apply_intCast_le_one (by simp) (by simp) (by simp))).trans
    (pow_le_pow_left₀ (v.abv.nonneg _) (Real.le_exp_log _) _)

end Plan.Point

theorem light_select [Finite α] {f : α → Place ℚ → ℝ}
    (hf : ∀ a, Gauge.Light (f a)) (a : Place ℚ → α) :
    Gauge.Light (fun v => f (a v) v) := by
  have h (a) : (Function.support (f a)).Finite := hf a
  change (Function.support (fun v => f (a v) v)).Finite
  exact (Set.finite_iUnion h).subset (fun v hv => Set.mem_iUnion.mpr ⟨a v, hv⟩)

theorem J_le {u : ℝ} (hu : 0 ≤ u) (T : ℕ) : (J u T : ℝ) ≤ 2*u*T :=
  Nat.floor_le (by positivity)

theorem three_J_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) (T : ℕ) :
    (3 : ℝ) * J u T ≤ T/2 := by
  linear_combination
    3 * J_le hu T + 6 * (T : ℝ) * hu' + 44/100 * (Nat.cast_nonneg (α := ℝ) T)

theorem three_J_le_nat {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) (T : ℕ) :
    3 * J u T ≤ T := by
  exact_mod_cast (three_J_le hu hu' T).trans (half_le_self (by positivity))

namespace Plan

theorem light_price [Finite α] (g : Plan σ α) (z : σ → ℤ)
    (r : ℝ) (a : Place ℚ → α) :
    Gauge.Light (fun v => g.price z r (a v) v) :=
  light_select (f := g.price z r) (fun _ =>
    ((Gauge.hasMean_log _).add (Gauge.hasMean_arch _)).light) a

namespace Point
variable {g : Plan σ α} {u k h r : ℝ} {z : σ → ℤ} (pt : g.Point u k h z r)
include pt

theorem upper [DecidableEq α] (hu : 0 < u) (hu' : u ≤ 1/100)
    (T : ℕ) (hj : 1 ≤ J u T)
    (a : α) (v : Place ℚ) (b : g.Row T (J u T)) (m : Mon σ (J u T)) :
    v.abv (g.S T (J u T) z a b m : ℚ) ≤ exp (Gauge.arch v (3*(T*h))) := by
  by_cases hv : v.IsInf
  · rw [inf_int v hv, Gauge.arch_eq (v := v) hv]
    refine (pt.norm_S hj (J_le hu.le T) (three_J_le_nat hu.le hu' T) a b m).trans
      (exp_le_exp.mpr ?_)
    have ht : (0 : ℝ) ≤ T - 3 * (J u T : ℝ) := sub_nonneg.mpr
      (by exact_mod_cast three_J_le_nat hu.le hu' T)
    have hh := pt.h_nn
    have hu'' : u ≤ 1/19 := by linarith only [hu']
    linear_combination
      ((T : ℝ)-3*(J u T : ℝ)) * pt.log_le a +
      ((T : ℝ)-3*(J u T : ℝ)) * pt.width_budget a +
      (19 * (T : ℝ) * h) * hu'' +
      6 * h * (Nat.cast_nonneg (α := ℝ) (J u T))
  rw [Gauge.arch_eq_zero (v := v) hv, exp_zero]
  exact (v.isNonarchimedean hv).apply_intCast_le_one (by simp) (by simp) (by simp)

theorem saving [Finite α] [DecidableEq α] (hu : 0 < u) (hu' : u ≤ 1/100)
    (T : ℕ) (hj : 1 ≤ J u T) :
    ∃ f : Place ℚ → ℝ, Gauge.Light f ∧ Gauge.mean f ≤ -u * (T*h) ∧
      ∀ v, ∃ a, ∀ b m,
        v.abv (g.S T (J u T) z a b m : ℚ) ≤ exp (f v) := by
  obtain ⟨a, ha⟩ := pt.saved
  have mean := ((g.light_price z r a).hasMean.const_mul ((T : ℝ) - 3*J u T)).add
    (Gauge.hasMean_arch (19*u*T*h))
  refine ⟨_, mean.light, ?_, fun v =>
    ⟨a v, pt.cost hj (J_le hu.le T) (three_J_le_nat hu.le hu' T) _ _⟩⟩
  rw [mean.eq]
  have ht : (0 : ℝ) ≤ T - 3 * (J u T : ℝ) := sub_nonneg.mpr
    (by exact_mod_cast three_J_le_nat hu.le hu' T)
  have hh := pt.h_nn
  linear_combination
    ((T : ℝ)-3*(J u T : ℝ)) * ha +
    (50*u*h) * three_J_le hu.le hu' T + (5*u*h) * (Nat.cast_nonneg (α := ℝ) T)

end Point
end Plan
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/WittRetraction.lean
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type} {p s : ℕ} [Fact p.Prime]

private def jetIdeal (z : σ → W p s (ZMod p)) (b : ℝ) : Ideal (WP σ s (ZMod p)) := {
  carrier := {g | Jet z b g 0}
  zero_mem' := Jet.refl _, add_mem' {g h} hg hh := by
    change Jet _ _ _ _
    simpa only [add_zero] using Jet.add hg hh
  smul_mem' r _ hg := by
    change Jet _ _ _ _
    simpa only [smul_eq_mul, mul_zero] using Jet.mul_left hg r
}

private lemma jet_test {z : σ → W p s (ZMod p)} {b : ℝ} {F G : (WP σ s (ZMod p))}
    (h : ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x : σ → W p s T),
      (∀ g₁ g₂ : (WP σ s (ZMod p)), Jet z b g₁ g₂ → waeval x g₁ = waeval x g₂) →
      waeval x F = waeval x G) : Jet z b F G := by
  let T := (WP σ s (ZMod p)) ⧸ jetIdeal z b
  let π : (WP σ s (ZMod p)) →ₐ[(ZMod p)] T := Ideal.Quotient.mkₐ (ZMod p) _
  have hπ {f g} : π f = π g ↔ Jet z b f g :=
    Ideal.Quotient.eq.trans Jet.sub_zero_iff
  apply hπ.mp
  cases subsingleton_or_nontrivial T
  · exact Subsingleton.elim ..
  have := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) T) p (Fact.out : p.Prime).ne_zero
  rw [algHom_eq_waeval p π, algHom_eq_waeval p π G]
  exact h T _ fun g₁ g₂ hg => by rw [← algHom_eq_waeval, ← algHom_eq_waeval]; exact hπ.mpr hg

private def wtNat (p : ℕ) (m : σ × Fin s →₀ ℕ) : ℕ :=
  Finsupp.weight (fun i => p ^ i.2.val) m

omit [Fact p.Prime] in
private lemma cast_wtNat (m : σ × Fin s →₀ ℕ) :
    (wtNat p m : ℝ) = Finsupp.weight (wt p) m := by
  unfold wt; simp [wtNat, ← weight_natCast]

private lemma scale {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (m : σ × Fin s →₀ ℕ) (a : T) (y : σ → W p s T) :
    waeval (fun i => W.teich a * y i) (monomial m (1 : (ZMod p))) =
      a ^ wtNat p m * waeval y (monomial m (1 : (ZMod p))) := by
  rw [waeval_monomial, waeval_monomial, map_one, one_mul, one_mul]
  simp only [W.slot_teich_mul, mul_pow, Finset.prod_mul_distrib, Finsupp.prod, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  simp [wtNat, Finsupp.weight_apply, Finsupp.sum, mul_comm]

private def cut (f : (WP σ s (ZMod p))) (d : (WP σ s (ZMod p))) (e : σ → W p s (WP σ s (ZMod p))) (b : ℝ) : (WP σ s (ZMod p)) :=
  ∑ m ∈ invSupport p f, if wtNat p m ≤ ⌊b⌋₊ then
    invDeriv p m f * (d ^ (⌊b⌋₊ - wtNat p m) * waeval e (monomial m (1 : (ZMod p))))
    else 0

private lemma deg_cut {v : σ → ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {f d : (WP σ s (ZMod p))} {e : σ → W p s (WP σ s (ZMod p))} (b : ℝ) {B C : ℝ}
    (hf : Deg (scaledWt p v) B f)
    (hd : Deg (wt p) C d) (he : ∀ i, WDeg (wt p) C (e i)) :
    Deg (scaledWt p v) (B + ⌊b⌋₊ * C) (cut f d e b) := by
  refine Deg.sum fun m _ => ?_
  split
  · rename_i hm
    apply Deg.mul
    · exact (hf.invDeriv_scaled m).mono (sub_le_self _
        (weight_nonneg (scaledWt_nonneg p hv0) m))
    apply Deg.mono_weight (w := wt p) (h := fun i =>
      mul_le_of_le_one_left (wt_nonneg p _) (hv1 i.1))
    have hmono : Deg (scaledWt p (fun _ => C)) (C * wtNat p m) (monomial m (1 : (ZMod p))) :=
      Deg.monomial (by rw [cast_wtNat, ← weight_smul]; exact le_rfl)
    refine ((hd.pow _).mul (hmono.waeval_scaled he)).mono ?_
    rw [Nat.cast_sub hm]
    exact le_of_eq (by ring)
  · exact Deg.zero

private lemma eval_cut (f d : (WP σ s (ZMod p))) (e : σ → W p s (WP σ s (ZMod p))) (b : ℝ) {z : σ → W p s (ZMod p)}
    (he : ∀ i, WLow (wt p) 1 (W.map (shift z) (e i)))
    {T : Type} [CommRing T] [Algebra (ZMod p) T] (x : σ → W p s T)
    (hx : ∀ g₁ g₂ : (WP σ s (ZMod p)), Jet z b g₁ g₂ → waeval x g₁ = waeval x g₂)
    {a : T} (ha : waeval x d * a = 1) :
    waeval x (cut f d e b) =
      waeval x d ^ ⌊b⌋₊ *
        waeval (x + fun i => W.teich a * W.map (waeval x) (e i)) f := by
  rw [cut, map_sum, waeval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [scale, ← algHom_waeval]
  split
  · rename_i hm
    have h : waeval x d ^ ⌊b⌋₊ * a ^ wtNat p m = waeval x d ^ (⌊b⌋₊ - wtNat p m) := by
      nth_rw 1 [← Nat.sub_add_cancel hm]; rw [pow_add, mul_assoc, ← mul_pow, ha, one_pow, mul_one]
    rw [map_mul, map_mul, map_pow, ← h]; ac_rfl
  · rename_i hm
    have hw : b < Finsupp.weight (wt p) m := by
      rw [← cast_wtNat]
      exact lt_of_not_ge fun h => hm (Nat.le_floor h)
    have hj : Jet z b (waeval e (monomial m (1 : (ZMod p)))) 0 := by
      rw [Jet, sub_zero, algHom_waeval]
      exact ((Low.monomial le_rfl).waeval_wt he).high hw
    rw [hx _ 0 hj, map_zero, mul_zero, mul_zero, mul_zero]

lemma zmap {T S F : Type} [CommRing T] [CommRing S] [FunLike F T S]
    [RingHomClass F T S] (φ : F) (x : σ → T) (g : MvPolynomial σ ℤ) :
    φ (aeval x g) = aeval (fun i => φ (x i)) g := by
  refine (map_aeval x (φ : T →+* S) g).trans ?_
  rw [Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ S)]
  rfl

private lemma expandZ (g : MvPolynomial σ ℤ) :
    expandW (map (algebraMap ℤ (W p s (ZMod p))) g) = aeval wx g := by
  rw [expandW, eval₂Hom_map_hom, aeval_eq_eval₂Hom]
  rw [Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ _)]

private lemma deg_expandZ {g : MvPolynomial σ ℤ} {C : ℝ} (h : Deg 1 C g) :
    WDeg (wt p) C (aeval wx g : W p s (WP σ s (ZMod p))) := by
  rw [← expandZ]
  exact (h.map _).expandW

private lemma low_expandZ {g : MvPolynomial σ ℤ} {z : σ → W p s (ZMod p)}
    (h : aeval z g = 0) :
    WLow (wt p) 1 (W.map (shift z) (aeval wx g : W p s (WP σ s (ZMod p)))) := by
  rw [← expandZ]
  exact WLow.expandW_shift ((eval_map ..).trans h)

variable [NeZero s]

variable (p s) in

def basePoly : MvPolynomial σ ℤ →ₐ[ℤ] (WP σ s (ZMod p)) :=
  aeval fun i => X (i, 0)

private lemma basePoly_def (g : MvPolynomial σ ℤ) :
    basePoly p s g = W.base (p := p) (aeval wx g) := by
  rw [zmap]; simp_rw [base_wx]; rfl

lemma waeval_basePoly {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (x : σ → W p s T) (g : MvPolynomial σ ℤ) :
    waeval x (basePoly p s g) = W.base (aeval x g) := by
  rw [basePoly_def, ← W.base_map, zmap]
  simp

lemma deg_basePoly {g : MvPolynomial σ ℤ} {C : ℝ}
    (h : Deg 1 C g) : Deg (wt p) C (basePoly p s g) := by
  rw [basePoly_def]
  exact (deg_expandZ h).slot_zero

private lemma exists_multiplier {Z : MvPolynomial σ ℤ} {C : ℝ} (h : Deg 1 C Z) :
    ∃ w : W p s (WP σ s (ZMod p)),
      WDeg (wt p) (((s : ℝ) - 1) * C) w ∧ aeval wx Z * w = W.teich (basePoly p s Z ^ s) := by
  let d : W p s (WP σ s (ZMod p)) := W.teich (basePoly p s Z)
  let r := d - aeval wx Z
  refine ⟨∑ i ∈ Finset.range s, d ^ i * r ^ (s - 1 - i), WDeg.sum ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hd : WDeg (wt p) C d := WDeg.teich (deg_basePoly h)
    refine ((hd.pow i).mul ((hd.sub (deg_expandZ h)).pow _)).mono ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    exact le_of_eq (by ring)
  · have hr : r ^ s = 0 := W.pow_s_eq_zero (by simp [r, d, basePoly_def])
    rw [show aeval wx Z = d - r from (sub_sub_cancel ..).symm, mul_comm,
      geom_sum₂_mul, hr, sub_zero, map_pow]

theorem retract {C : ℝ} {Z : MvPolynomial σ ℤ} {E : σ → MvPolynomial σ ℤ}
    (hZ : Deg 1 C Z) (hE : ∀ i, Deg 1 C (E i))
    {f Q G : (WP σ s (ZMod p))}
    (hfg : ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x y : σ → W p s T),
      IsUnit (W.base (aeval x Z)) → (∀ i, aeval x Z * y i = aeval x (E i)) →
      waeval x Q * waeval (x + y) f = waeval x G)
    (b : ℝ) :
    ∃ R : (WP σ s (ZMod p)),
      (∀ v : σ → ℝ, 0 ≤ v → v ≤ 1 → ∀ B : ℝ, Deg (scaledWt p v) B f →
        Deg (scaledWt p v) (B + ⌊b⌋₊ * (s * C)) R) ∧
      ∀ z : σ → W p s (ZMod p), IsUnit (W.base (aeval z Z)) → (∀ i, aeval z (E i) = 0) →
        Jet z b (Q * R) (basePoly p s Z ^ (s * ⌊b⌋₊) * G) := by
  obtain ⟨w, hw, hzw⟩ := exists_multiplier (p := p) (s := s) hZ
  let d := basePoly p s Z ^ s
  let e := fun i => w * aeval wx (E i)
  refine ⟨cut f d e b, fun v v₀ v₁ B hf =>
    deg_cut v₀ v₁ b hf ((deg_basePoly hZ).pow s) (fun i =>
      (hw.mul (deg_expandZ (hE i))).mono (le_of_eq (by ring))), ?_⟩
  intro z hz hEz
  have he (i) : WLow (wt p) 1 (W.map (shift z) (e i)) := by
    dsimp only [e]
    rw [map_mul, ← zero_add (1 : ℝ)]
    exact (WLow.any (wt_nonneg p)).mul (low_expandZ (hEz i))
  apply jet_test
  intro T _ _ _ x hx
  rw [← waeval_basePoly] at hz
  have hu : IsUnit (waeval x (basePoly p s Z)) := by
    obtain ⟨g, -, hg⟩ := exists_jet_inverse hz b
    exact isUnit_iff_exists_inv.mpr ⟨waeval x g, by rw [← map_mul, hx _ _ hg, map_one]⟩
  have hud : IsUnit (waeval x d) := by unfold d; rw [map_pow]; exact hu.pow _
  rw [waeval_basePoly] at hu
  obtain ⟨a, ha⟩ := hud.exists_right_inv
  rw [map_mul, eval_cut f d e b he x hx ha, pow_mul, map_mul, map_pow _ d,
    mul_left_comm]
  rw [hfg T x _ hu]
  intro i
  have heq : aeval wx Z * e i = W.teich d * aeval wx (E i) := by
    unfold e; rw [← mul_assoc, hzw]
  apply_fun W.map (waeval x) at heq
  simp only [map_mul, zmap, map_waeval_wx, W.map_teich] at heq
  rw [mul_left_comm, heq, ← mul_assoc, ← map_mul, mul_comm a, ha, map_one, one_mul]

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end
