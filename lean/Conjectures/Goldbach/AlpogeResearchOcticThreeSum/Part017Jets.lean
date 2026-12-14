import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Derivation.Basic
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part005Orders

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.RingTheory.Derivation.Iterate
section

/-! # The product rule for iterated derivations -/

noncomputable section

namespace OAI.RingTheory.Derivation

open Finset Module

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- The `n`-fold iterate of a derivation as a linear endomorphism. -/
def iteratedDerivation (δ : Derivation K R R) (n : ℕ) : End K R :=
  δ.toLinearMap ^ n

section
variable (δ : Derivation K R R)

@[simp] theorem iteratedDerivation_zero (x : R) : iteratedDerivation δ 0 x = x := rfl

@[simp] theorem iteratedDerivation_one (x : R) : iteratedDerivation δ 1 x = δ x := rfl

theorem iteratedDerivation_succ (i : ℕ) (x : R) : iteratedDerivation δ (i+1) x = iteratedDerivation δ i (δ x) := rfl

theorem iteratedDerivation_iter (n : ℕ) (x : R) : iteratedDerivation δ n x = δ^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (δ x)

theorem iteratedDerivation_succ' (i : ℕ) (x : R) : iteratedDerivation δ (i+1) x = δ (iteratedDerivation δ i x) := by
  rw [iteratedDerivation_iter, iteratedDerivation_iter]
  exact Function.iterate_succ_apply' _ _ _

/-- The higher Leibniz rule. -/
theorem iteratedDerivation_mul (n : ℕ) (x y : R) :
    iteratedDerivation δ n (x*y) = ∑ ij ∈ antidiagonal n,
      n.choose ij.1 * (iteratedDerivation δ ij.1 x * iteratedDerivation δ ij.2 y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivation_succ, δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y, map_add, ih, ih,
      sum_antidiagonal_choose_succ_mul (fun i j => iteratedDerivation δ i x * iteratedDerivation δ j y) n]
    simp only [iteratedDerivation_succ]
    congr 1
    apply sum_congr rfl
    intro ij hij
    rw [← mem_antidiagonal.mp hij, Nat.choose_symm_add]

end

end OAI.RingTheory.Derivation

end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Wronskian
section

/-!
# Homogeneity of a differential Wronskian

Small lemma for use on genus-one curves. Reusing the `iteratedDerivation` and `iteratedDerivation_mul` API from
`OAI.RingTheory.Derivation.Iterate`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

open OAI.RingTheory.Derivation

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  (δ : Derivation k R R)
  {m : ℕ}

/-- Wronskian with first row the functions themselves. -/
def wr (f : Fin m → R) : R :=
  (Matrix.of fun i j : Fin m => iteratedDerivation δ i (f j)).det

open Finset in
theorem wr_scale (f : Fin m → R) (u : R) :
    wr δ (fun j => u * f j) = u ^ m * wr δ f := by
  let T := Matrix.of fun i j : Fin m =>
    (i.val.choose j.val : R) * iteratedDerivation δ (i.val - j.val) u
  have det : T.det = u ^ m := by
    rw [T.det_of_isLowerTriangular]
    · simp [T]
    · intro i j h
      simp [T, Nat.choose_eq_zero_of_lt (show i.val < j.val from h)]
  unfold wr
  rw [← det, ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, T]
  rw [mul_comm u, iteratedDerivation_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun n =>
      (i.val.choose n : R) * iteratedDerivation δ (i.val - n) u * iteratedDerivation δ n (f j))]
  refine Eq.trans ?_ (sum_subset (range_mono i.isLt) ?_)
  · apply sum_congr rfl
    intro n _
    rw [mul_assoc, mul_comm (iteratedDerivation δ n _)]
  · intro n _ hn
    rw [mem_range, not_lt] at hn
    simp [Nat.choose_eq_zero_of_lt (show i.val < n from hn)]

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Jets
section

/-!
# Local derivatives and jets

A derivation regular at a place and lowering order on some function
is a nonvanishing vector field there. Thus, for regular functions,
vanishing of jet evaluations forces high order.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

/-- A vector field regular and nonvanishing at P.
The nonvanishing is expressed here via a function whose order drops. -/
structure Live (δ : Derivation K F F) (P : Place F) : Prop where
  reg {z} : P.Reg z → P.Reg (δ z)
  drop : ∃ z, δ z ≠ 0 ∧ P.ord (δ z) < P.ord z

namespace Live

variable {δ : Derivation K F F} {P : Place F} {z t : F}

private theorem log_id (δ : Derivation K F F) {u : F}
    (ht : t ≠ 0) (hu : u ≠ 0) (n : ℤ) :
    t * δ (t^n * u) / (t^n * u) = (algebraMap K F) n * δ t + (δ u * u⁻¹) * t := by
  rw [δ.leibniz, δ.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, zpow_sub₀ ht, zpow_one, map_intCast]
  have := zpow_ne_zero n ht
  field_simp
  ring

variable [PlaceTheory] [IsCurve F]

theorem of_unit (reg : ∀ {z}, P.Reg z → P.Reg (δ z))
    (hz : P.Reg z) (unit : P.res (δ z) ≠ 0) : Live δ P := by
  obtain ⟨ne, ord⟩ := P.res_ne_zero_iff.mp unit
  refine ⟨reg, z - (algebraMap K F) (P.res z), ?_⟩
  rw [map_sub, δ.map_algebraMap, sub_zero, ord]
  refine ⟨ne, ?_⟩
  rcases P.van_sub_res hz with eq | pos
  · have := congrArg δ eq
    rw [map_sub, δ.map_algebraMap, sub_zero, map_zero] at this
    exact absurd this ne
  · exact pos

private theorem log_res (h : Live δ P) (ht : P.ord t = 1) (hz : z ≠ 0) :
    P.Reg (t * δ z / z) ∧ P.res (t * δ z / z) = (P.ord z : K) * P.res (δ t) := by
  have vt : P.Van t := .inr (by omega)
  have t0 := P.ne_zero_of_ord_ne (by omega : P.ord t ≠ 0)
  generalize hn : P.ord z = n
  let u := z / t^n
  have tn := zpow_ne_zero n t0
  have u0 := div_ne_zero hz tn
  have ou : P.ord u = 0 := by
    rw [show u = _ / _ from rfl, P.ord_div hz tn, P.ord_zpow, hn, ht, mul_one, sub_self]
  have vu := P.van_mul (P.reg_mul (h.reg ou.ge) (P.reg_inv_iff.mpr ou.le)) vt
  have rt := h.reg (P.reg_of_van vt)
  have rc := P.reg_algebraMap n
  rw [show z = t^n * u by exact (mul_div_cancel₀ z tn).symm, log_id δ t0 u0]
  refine ⟨P.reg_add (P.reg_mul rc rt) (P.reg_of_van vu), ?_⟩
  rw [P.res_add (P.reg_mul rc rt) (P.reg_of_van vu),
    (P.res_eq_zero_iff (P.reg_of_van vu)).mpr vu, add_zero,
    P.res_mul rc rt, P.res_algebraMap]

private theorem speed (h : Live δ P) (ht : P.ord t = 1) : P.res (δ t) ≠ 0 := by
  have t0 := P.ne_zero_of_ord_ne (by omega : P.ord t ≠ 0)
  obtain ⟨z, ne, lt⟩ := h.drop
  have z0 : z ≠ 0 := by rintro rfl; simp at ne
  obtain ⟨reg, eq⟩ := h.log_res ht z0
  intro zero
  rw [zero, mul_zero, P.res_eq_zero_iff reg, P.van_iff (div_ne_zero (mul_ne_zero t0 ne) z0),
    P.ord_div (mul_ne_zero t0 ne) z0, P.ord_mul t0 ne] at eq
  omega

private theorem order (h : Live δ P) (hz : P.ord z ≠ 0) :
    δ z ≠ 0 ∧ P.ord (δ z) = P.ord z - 1 := by
  have z0 := P.ne_zero_of_ord_ne hz
  obtain ⟨t, t0, ht⟩ := P.exists_ord_eq 1
  have ne : P.res (t * δ z / z) ≠ 0 := by
    rw [(h.log_res ht z0).2]
    exact mul_ne_zero (by exact_mod_cast hz) (h.speed ht)
  have d : δ z ≠ 0 := by intro e; simp [e] at ne
  have eq := (P.res_ne_zero_iff.mp ne).2
  rw [P.ord_div (mul_ne_zero t0 d) z0, P.ord_mul t0 d] at eq
  exact ⟨d, by omega⟩

open OAI.RingTheory.Derivation

omit [PlaceTheory] [IsCurve F] in
theorem reg_iteratedDerivation (h : Live δ P) (hz : P.Reg z) (i : ℕ) : P.Reg (iteratedDerivation δ i z) := by
  induction i with
  | zero => exact hz
  | succ i ih => rw [iteratedDerivation_succ']; exact h.reg ih

/-- If all the first m jet evaluations vanish, the order is at least m. -/
theorem vanishing (h : Live δ P) (hz : P.Reg z) (ne : z ≠ 0)
    {m : ℕ} (jet : ∀ i < m, P.res (iteratedDerivation δ i z) = 0) : m ≤ P.ord z := by
  induction m generalizing z with
  | zero => rw [Nat.cast_zero]; exact hz
  | succ m ih =>
    have pos := jet 0 (by omega)
    rw [iteratedDerivation_zero, P.res_eq_zero_iff hz, P.van_iff ne] at pos
    obtain ⟨d, eq⟩ := h.order pos.ne'
    have := ih (h.reg hz) d (fun i hi => jet (i+1) (by omega))
    omega

end Live
end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

end
end
