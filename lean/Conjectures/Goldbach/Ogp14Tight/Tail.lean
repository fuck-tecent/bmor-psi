import Mathlib
import Conjectures.Goldbach.Ogp14Tight.Bridge

open scoped Classical
open Filter Topology Finset FiniteLevel SieveBalance SieveIndex IdealCount Artin
open OAI.NumberTheory.Transcendence Arith Local
open Artin.DivisionAux
noncomputable section
namespace Tight

variable {r : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)

lemma bound_index {X : ℝ} (hx : 0 ≤ X) {p : ℕ} (hp : p ∈ primesTo ⌊X⌋₊) :
    (index P p:ℝ) ≤ 3*X := by
  have h : (p:ℝ) ≤ X := (Nat.cast_le.mpr
    (mem_Icc.mp (mem_filter.mp hp).1).2).trans (Nat.floor_le hx)
  exact (show (index P p:ℝ) ≤ 3*p by exact_mod_cast index_le P p).trans (by gcongr)

def upper (X Z : ℝ) :=
  total (fun p => if Z < (index P p:ℝ) then (index P p:ℝ)/Z else 0) X

variable [(Rational W).IsElliptic]

lemma is_exc {p : ℕ} {Z : ℝ} (hz : 0 < Z) (hi : Z < (index P p:ℝ)) :
    exceptional P Z p := by
  unfold index at hi
  split at hi
  · rename_i h
    let : Fact p.Prime := ⟨h.1⟩
    obtain ⟨hd,hv,_⟩ := clean P ⟨p,h.1⟩ h.2
    refine ⟨h.1,hd,reduced P p,fun i => (reduces_iff ..).mpr ⟨hv i,rfl⟩,?_⟩
    rw [AddSubgroup.index_eq_card]
    exact hi
  · simp at hi
    linarith

lemma lower_step (X Z : ℝ) (hz : 0 < Z) :
    upper P X Z ≤ 2 * count (exceptional P Z) X + 2 * upper P X (2*Z) := by
  unfold upper total
  rw [Cutoff.as_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  by_cases h : Z < (index P p:ℝ)
  · rw [ite_eq_left h,ite_eq_left (is_exc P hz h)]
    split
    · have hh : 2 * ((index P p:ℝ)/(2*Z)) = (index P p:ℝ)/Z := by field_simp
      linarith
    · rename_i he
      rw [div_le_iff₀ hz]
      linarith
  · rw [ite_eq_right h]
    split_ifs <;> positivity

lemma upper_bound (hr : 0 < r) (hi : Free P) :
    ∃ K : ℝ, 0 < K ∧ ∀ X Z : ℝ, 0 < X → 0 < Z →
      upper P X Z ≤ K * (X/Z)^(1+2/(r:ℝ)) := by
  obtain ⟨H,hH,h⟩ := Tail.tail P hr hi
  let q : ℝ := 1+2/(r:ℝ)
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  have hq : (2:ℝ) < 2^q := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num)
      (show (1:ℝ) < q by unfold q; exact lt_add_of_pos_right _ (by positivity))
  let K := 2*H*2^q/(2^q-2)
  have hk : 0 < K := div_pos (by positivity) (by linarith)
  have eq : 2*H+2*K/2^q = K := by
    have t : K * (2^q-2) = 2*H*2^q := div_mul_cancel₀ _ (by linarith)
    rw [← eq_sub_iff_add_eq',div_eq_iff (by positivity : (2:ℝ)^q ≠ 0)]
    linarith
  refine ⟨K,hk,fun X Z hx hz => ?_⟩
  obtain ⟨k,hk'⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 2 by norm_num)).atTop_mul_const hz).eventually
      (eventually_ge_atTop (3*X))).exists
  change 3*X ≤ 2^k*Z at hk'
  have empty (t : ℝ) (ht : 3*X ≤ t) : upper P X t = 0 := by
    unfold upper total
    apply sum_eq_zero
    intro p hp
    exact ite_eq_right (not_lt.mpr ((bound_index P hx.le hp).trans ht))
  change upper P X Z ≤ K * (X/Z)^q
  induction k generalizing Z with
  | zero =>
    rw [pow_zero,one_mul] at hk'
    rw [empty _ hk']
    positivity
  | succ k ih =>
    rcases le_total (3*X) Z with he|he
    · rw [empty _ he]; positivity
    rw [pow_succ,mul_assoc] at hk'
    have h1 := h X Z hz he
    have h2 := ih (2*Z) (by positivity) hk'
    refine (lower_step P X Z hz).trans ((add_le_add
      (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_)
    change 2 * (H * (X/Z)^q) + 2 * (K * (X/(2*Z))^q) = K * (X/Z)^q
    rw [show X/(2*Z) = X/Z/2 by ring,Real.div_rpow (by positivity : 0 ≤ X/Z) (by norm_num : (0:ℝ) ≤ 2)]
    linear_combination (X/Z)^q * eq
