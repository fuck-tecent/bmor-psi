import Conjectures.Goldbach.MarscarponeOriginBv35UniformPrimeCount.Mesh
import Conjectures.Goldbach.MarscarponeOriginBv35UniformPrimeCount.Tail

namespace OriginBV
open Finset Real SwitchSqrt

/- Adapted from SwitchThroughSquareRoot.Range1. -/
lemma sum_inv_totient_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient m : ℝ) ≤
      (2 * Real.log (N : ℝ) + 1) * (Real.log (N : ℝ) + 1) := by
  calc ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient m : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 N, (2 * Real.log (N : ℝ) + 1) * ((1 : ℝ) / (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have htot := div_totient_le_two_log_add_one m hm1
        have hlog : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log hmpos (by exact_mod_cast hmN)
        have h1 : (m : ℝ) / (Nat.totient m : ℝ) ≤ 2 * Real.log (N : ℝ) + 1 := by linarith
        calc (1 : ℝ) / (Nat.totient m : ℝ)
            = ((m : ℝ) / (Nat.totient m : ℝ)) * ((1 : ℝ) / (m : ℝ)) := by field_simp [hmpos.ne']
          _ ≤ (2 * Real.log (N : ℝ) + 1) * ((1 : ℝ) / (m : ℝ)) := by gcongr
    _ = (2 * Real.log (N : ℝ) + 1) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * Real.log (N : ℝ) + 1) * (Real.log (N : ℝ) + 1) := by
        have hpos : 0 ≤ 2 * Real.log (N : ℝ) + 1 := by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
          linarith
        exact mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one N hN) hpos

lemma totient_budget {X H : ℕ} {A : ℝ} (hX : 1 ≤ (X : ℝ)) (hl : 1 ≤ log (X : ℝ))
    (hH : (H : ℝ) ≤ 2 * X / log (X : ℝ) ^ (A + 2)) :
    ∑ q ∈ Icc 1 (cutoff X), H * (1 / (q.totient : ℝ)) ≤
      12 * X / log (X : ℝ) ^ A := by
  have hc : 1 ≤ cutoff X := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hX (by norm_num))
  have hc' : (cutoff X : ℝ) ≤ X :=
    (Nat.floor_le (by positivity : 0 ≤ (X : ℝ) ^ (3 / 5 : ℝ))).trans
      (Real.rpow_le_self_of_one_le hX (by norm_num))
  have hcp : 1 ≤ (cutoff X : ℝ) := by exact_mod_cast hc
  have hl' := log_le_log (zero_lt_one.trans_le hcp) hc'
  have h0 := log_nonneg hcp
  have hlp : 0 < log (X : ℝ) := by linarith
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inv_totient_Icc_le _ hc) (Nat.cast_nonneg H)).trans ?_
  calc
    _ ≤ 2 * X / log (X : ℝ) ^ (A + 2) * (3 * log (X : ℝ) * (2 * log (X : ℝ))) := by
      apply mul_le_mul hH _ (by positivity) (by positivity)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add hlp, Real.rpow_two]; field_simp; ring

lemma mesh_budget {X H N : ℕ} {A C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hl : 1 ≤ log (X : ℝ)) (hN : (N : ℝ) ≤ log (X : ℝ) ^ (A + 2) + 1)
    (B : ℕ → ℕ → ℝ) (hb : ∀ j, Point (node X H j) (B j))
    (hs : ∀ j, ∑ q ∈ Icc 1 (cutoff (node X H j)), B j q ≤
      C * node X H j / log (node X H j : ℝ) ^ (A + (A + 2))) (hx : 0 < (X : ℝ)) :
    (∑ q ∈ Icc 1 (cutoff X), ∑ j ∈ range (N + 2), B j q) ≤
      8 * C * X / log (X : ℝ) ^ A := by
  have hlp : 0 < log (X : ℝ) := by linarith
  have hL : 1 ≤ log (X : ℝ) ^ (A + 2) := Real.one_le_rpow hl (by positivity)
  have hn : ((N + 2 : ℕ) : ℝ) ≤ 4 * log (X : ℝ) ^ (A + 2) := by push_cast; linarith
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range (N + 2), C * (2 * X) / log (X : ℝ) ^ (A + (A + 2)) := by
      refine sum_le_sum fun j _ => ?_
      have hsub := Icc_subset_Icc_right (a := 1) (cutoff_mono (node_bounds X H j).1)
      refine (sum_le_sum_of_subset_of_nonneg hsub
        (fun q hq _ => point_nonneg (hb j) hq)).trans ((hs j).trans ?_)
      have hu : (node X H j : ℝ) ≤ 2 * X := by exact_mod_cast (node_bounds X H j).2
      have hd : log (X : ℝ) ≤ log (node X H j : ℝ) :=
        log_le_log hx (by exact_mod_cast (node_bounds X H j).1)
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hu hC.le)
        (by positivity) (Real.rpow_le_rpow hlp.le hd (by positivity))
    _ ≤ 4 * log (X : ℝ) ^ (A + 2) * (C * (2 * X) / log (X : ℝ) ^ (A + (A + 2))) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [Real.rpow_add hlp A (A + 2)]; field_simp; ring

lemma steps {X : ℕ} {A : ℝ} (hX : 1 ≤ (X : ℝ)) (hl : 1 ≤ log (X : ℝ))
    (hL : log (X : ℝ) ^ (A + 2) ≤ scale X) :
    ∃ N H : ℕ, (N : ℝ) ≤ log (X : ℝ) ^ (A + 2) + 1 ∧ 0 < (H : ℝ) ∧
      (X : ℝ) ≤ N * (H : ℝ) ∧ (H : ℝ) ≤ 2 * X / log (X : ℝ) ^ (A + 2) := by
  let L := log (X : ℝ) ^ (A + 2)
  have hp : 0 < log (X : ℝ) := by linarith
  have hLp : 0 < L := by unfold L; positivity
  have hu : L ≤ (X : ℝ) := hL.trans (Real.rpow_le_self_of_one_le hX (by norm_num))
  have h : 1 ≤ (X : ℝ) / L := (one_le_div hLp).mpr hu
  have hh := Nat.le_ceil ((X : ℝ) / L)
  refine ⟨⌈L⌉₊, ⌈(X : ℝ) / L⌉₊, (Nat.ceil_lt_add_one hLp.le).le,
    zero_lt_one.trans_le (h.trans hh), ?_, ?_⟩
  · exact (le_of_eq (mul_div_cancel₀ (X : ℝ) hLp.ne').symm).trans
      (mul_le_mul (Nat.le_ceil L) hh (by positivity) (by positivity))
  · refine (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans ?_
    change _ ≤ 2 * X / L
    rw [mul_div_assoc]
    linarith

end OriginBV
