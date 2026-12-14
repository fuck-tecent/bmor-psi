import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

namespace Sphere

open scoped BigOperators
open Finset Filter

noncomputable section

def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

def twin (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def C2 : ℝ := ∏' p : ℕ, twin p

def S (n : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem S_eq_two_C2_singular (n : ℕ) : S n = 2 * C2 * CentralSelberg.singular n := by
  unfold S CentralSelberg.singular
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  have hne : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-! ### Elementary harmonic and reciprocal-square bounds -/

theorem sum_inv_sq_Icc_le (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 := by
  cases N with
  | zero => simp
  | succ m =>
    have hrec : ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 - 1 / (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero => norm_num
        | succ r =>
          have hI : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : r + 2 ∉ Finset.Icc 1 (r + 1) := by simp
          rw [hI, Finset.sum_insert hnot]
          have hih := ih (by omega)
          have hstep : (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2 ≤
              1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) := by
            push_cast
            have h1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
            have h2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
            rw [div_sub_div _ _ h1.ne' h2.ne']
            rw [div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
            nlinarith
          linarith
    have h1 := hrec (m + 1) (by omega)
    have hpos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith

theorem sum_inv_sub_one_sq_Ioc_le {z N : ℕ} (hz : 2 ≤ z) :
    (∑ k ∈ Finset.Ioc z N, (1 : ℝ) / (((k : ℝ) - 1) ^ 2)) ≤ 2 / (z : ℝ) := by
  by_cases hle : N ≤ z
  · have hemp : Finset.Ioc z N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hlt : z < N := by omega
    have htel : ∀ M : ℕ, z ≤ M →
        (∑ k ∈ Finset.Ioc z M, (1 : ℝ) / (((k : ℝ) - 1) ^ 2)) ≤
          1 / ((z : ℝ) - 1) - 1 / ((M : ℝ) - 1) := by
      intro M hM
      induction M with
      | zero => omega
      | succ m ih =>
        by_cases hzm : z = m + 1
        · subst hzm
          simp
        · have hle' : z ≤ m := by omega
          have hI : Finset.Ioc z (m + 1) = insert (m + 1) (Finset.Ioc z m) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Ioc z m := by simp
          rw [hI, Finset.sum_insert hnot]
          have hih := ih hle'
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hz.trans hle')
          have ha : (0 : ℝ) < (m : ℝ) - 1 := by linarith
          have hb : (0 : ℝ) < (m : ℝ) := by linarith
          have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) - 1) ^ 2 ≤
              1 / ((m : ℝ) - 1) - 1 / (((m + 1 : ℕ) : ℝ) - 1) := by
            push_cast
            rw [show (m : ℝ) + 1 - 1 = (m : ℝ) by ring]
            rw [div_sub_div _ _ ha.ne' hb.ne']
            rw [div_le_div_iff₀ (sq_pos_of_pos hb) (mul_pos ha hb)]
            nlinarith
          linarith
    have h1 := htel N (le_of_lt hlt)
    have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_le_of_lt hz hlt)
    have hNpos : (0 : ℝ) < 1 / ((N : ℝ) - 1) := one_div_pos.mpr (by linarith)
    have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hcmp : 1 / ((z : ℝ) - 1) ≤ 2 / (z : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    linarith

/-! ### Twin-prime constant C2 and Euler tail estimate -/

theorem twin_pos (p : ℕ) : 0 < twin p := by
  unfold twin
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hlt : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by norm_num)]
      linarith
    linarith
  · norm_num

theorem twin_le_one (p : ℕ) : twin p ≤ 1 := by
  unfold twin
  split_ifs with h
  · have hpos : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

theorem exp_neg_two_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hpos : 0 < 1 + 2 * x := by linarith
  have hexp : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hexp]
  have h2 : (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ hpos h1
  have h3 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_le_comm₀ hpos (by linarith)]
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact h2.trans h3

theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have hexp : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [hexp]
  have h2 : (Real.exp (-x))⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ hpos h1
  have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_comm₀ hpos (by linarith)]
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact h2.trans h3

theorem neg_log_twin_le (p : ℕ) :
    0 ≤ -Real.log (twin p) ∧
      -Real.log (twin p) ≤ if 3 ≤ p then 2 / ((p : ℝ) - 1) ^ 2 else 0 := by
  constructor
  · linarith [Real.log_nonpos (twin_pos p).le (twin_le_one p)]
  · unfold twin
    split_ifs with h1 h2
    · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
      have hx0 : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by positivity
      have hx1 : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by norm_num)]
        nlinarith
      have hexp := exp_neg_two_le_one_sub hx0 hx1
      have hlog := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog
      have hmul : -2 * (1 / ((p : ℝ) - 1) ^ 2) = -(2 / ((p : ℝ) - 1) ^ 2) := by ring
      linarith
    · omega
    · simp; positivity
    · simp

theorem summable_log_twin : Summable (fun p : ℕ => Real.log (twin p)) := by
  have hdom : Summable (fun p : ℕ => if 3 ≤ p then (2 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0) := by
    refine summable_of_sum_le (fun p => by split_ifs <;> positivity) (c := 2) ?_
    intro s
    let N := s.sup id + 3
    calc
      ∑ p ∈ s, (if 3 ≤ p then (2 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0)
        ≤ ∑ p ∈ Finset.Ioc 2 N, (2 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro p hp
          obtain ⟨hps, hp3⟩ := Finset.mem_filter.mp hp
          have hle : p ≤ s.sup id := Finset.le_sup (f := id) hps
          exact Finset.mem_Ioc.mpr ⟨by omega, by dsimp [N]; omega⟩
      _ = 2 * ∑ p ∈ Finset.Ioc 2 N, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 2 * (2 / (2 : ℝ)) := by
          gcongr
          exact sum_inv_sub_one_sq_Ioc_le (by norm_num)
      _ = 2 := by norm_num
  have hneg : Summable (fun p : ℕ => -Real.log (twin p)) :=
    Summable.of_nonneg_of_le (fun p => (neg_log_twin_le p).1) (fun p => (neg_log_twin_le p).2) hdom
  simpa using hneg.neg

theorem hasProd_twin : HasProd twin (Real.exp (∑' p : ℕ, Real.log (twin p))) := by
  have hsum : HasSum (fun p : ℕ => Real.log (twin p)) (∑' p : ℕ, Real.log (twin p)) :=
    summable_log_twin.hasSum
  rw [HasSum] at hsum
  rw [HasProd]
  have ht := (Real.continuous_exp.tendsto _).comp hsum
  refine ht.congr fun s => ?_
  simp only [Function.comp_apply, Real.exp_sum]
  exact Finset.prod_congr rfl fun p _ => Real.exp_log (twin_pos p)

theorem C2_eq_exp_tsum : C2 = Real.exp (∑' p : ℕ, Real.log (twin p)) :=
  hasProd_twin.tprod_eq

theorem C2_pos : 0 < C2 := by
  rw [C2_eq_exp_tsum]
  exact Real.exp_pos _

theorem C2_le_one : C2 ≤ 1 := by
  rw [C2_eq_exp_tsum]
  apply Real.exp_le_one_iff.mpr
  have hnonpos : ∀ p : ℕ, Real.log (twin p) ≤ 0 := fun p =>
    Real.log_nonpos (twin_pos p).le (twin_le_one p)
  exact tsum_nonpos hnonpos


abbrev D := CentralSelberg.singular
lemma D1 (m : ℕ) : 1 ≤ D m := CentralSelberg.singular_one_le _
lemma D0 (m : ℕ) : 0 ≤ D m := zero_le_one.trans (D1 _)
lemma S0 (m : ℕ) : 0 ≤ S m := by
  rw [S_eq_two_C2_singular]
  exact mul_nonneg (mul_nonneg (by norm_num) C2_pos.le) (D0 _)
lemma SD (m : ℕ) : S m ≤ 2 * D m := by
  rw [S_eq_two_C2_singular]
  gcongr
  · exact D0 _
  · exact mul_le_of_le_one_right (by norm_num) C2_le_one
end
end Sphere
