import Mathlib

namespace Conjectures.Goldbach.U2ProgressionRecovery_aux
open Finset

noncomputable def tail (g : ℕ → ℂ) (H q : ℕ) (hq : 0 < q) (i : ℕ) : ℂ :=
  if i < H then g i + tail g H q hq (i+q) else 0
termination_by H-i
decreasing_by omega

theorem reprTail (g : ℕ → ℂ) (H q : ℕ) (hq : 0 < q) (i : ℕ) :
    ∃ k : ℕ, (k > 0 → i+(k-1)*q < H) ∧
      tail g H q hq i = ∑ j ∈ range k, g (i+j*q) := by
  rw [tail]
  split
  next hi =>
    obtain ⟨k,hk,he⟩ := reprTail g H q hq (i+q)
    refine ⟨k+1, ?_, ?_⟩
    · intro _
      cases k with
      | zero => simpa using hi
      | succ k =>
        specialize hk (by omega)
        simp only [Nat.add_sub_cancel, Nat.succ_mul] at *
        omega
    · rw [sum_range_succ', he, add_comm]
      simp only [zero_mul, add_zero, Nat.add_mul, one_mul, add_assoc, add_comm q]
  next => exact ⟨0, by simp⟩
termination_by H-i
decreasing_by omega

theorem phase (a : ℝ) (q : ℕ) (z : ℤ) (t : ℝ) :
    let e := fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * s)
    ‖e (a*(t+q)) - e (a*t)‖ ≤ 8 * |(q : ℝ)*a-z| := by
  intro e
  let r := 2 * Real.pi * ((q : ℝ)*a-z)
  have h : e (a*(t+q)) = e (a*t) * Complex.exp (Complex.I * (r : ℂ)) := by
    conv_rhs => rw [← mul_one (e (a*t) * _), ← Complex.exp_int_mul_two_pi_mul_I z]
    unfold e r
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hn : ‖e (a*t)‖ = 1 := by
    convert Complex.norm_exp_ofReal_mul_I (2*Real.pi*(a*t)) using 3
    push_cast
    ring
  rw [h, ← mul_sub_one, norm_mul, hn, one_mul]
  refine le_trans (Real.norm_exp_I_mul_ofReal_sub_one_le (x := r)) ?_
  rw [Real.norm_eq_abs]
  unfold r
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)
end Conjectures.Goldbach.U2ProgressionRecovery_aux
open Conjectures.Goldbach.U2ProgressionRecovery_aux Finset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.U2ProgressionRecovery : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t)
    ∃ Y₀ : ℕ, 2 ≤ Y₀ ∧ ∀ X Y : ℕ, Y₀ ≤ Y → 2^(Y^100 : ℕ) ≤ X →
    ∀ x H : ℕ, X ≤ x → x ≤ 2*X → 1 ≤ H → H ≤ X →
    ∀ (f : ℕ → ℂ) (α : ℝ), (∀ n, ‖f n‖ ≤ 1) →
    (X : ℝ) / Y ≤ ‖∑ n ∈ Finset.Ioc x (x+H), f n * e (α*n)‖ →
    (∃ q : ℕ, 1 ≤ q ∧ q ≤ Y^60 ∧ ∃ z : ℤ, |(q : ℝ)*α-z| ≤ (Y : ℝ)^60 / X) →
    ∃ u d k : ℕ, 1 ≤ u ∧ 0 < d ∧ 0 < k ∧ u+(k-1)*d ≤ 3*X ∧
      (3*X : ℝ) / (Y : ℝ)^130 ≤ ‖∑ j ∈ Finset.range k, f (u+j*d)‖) := by
  classical
  intro e
  refine ⟨2, le_rfl, ?_⟩
  intro X Y hy hx x H _ hxx _ hh f a _ hc hr
  obtain ⟨q,hq,hqy,z,hz⟩ := hr
  have x0 : 0 < X := lt_of_lt_of_le (by positivity) hx
  have y0 : 0 < Y := by omega
  let B := (3*X : ℝ) / (Y : ℝ)^130
  let g := fun i : ℕ => f (x+1+i)
  let w := fun i : ℕ => e (a * (x+1+i : ℕ))
  let F := tail g H q hq
  let A := fun i => F i * w i
  by_contra h
  have bound (i : ℕ) : ‖F i‖ ≤ B := by
    obtain ⟨k,hk,he⟩ := reprTail g H q hq i
    change ‖tail g H q hq i‖ ≤ B
    rw [he]
    by_cases hp : k = 0
    · simp [hp, B]; positivity
    apply le_of_not_gt
    intro ht
    apply h
    refine ⟨x+1+i,q,k,by omega,hq,by omega,?_,?_⟩
    · specialize hk (by omega)
      omega
    · simpa only [g, add_assoc] using ht.le
  have wn (i : ℕ) : ‖w i‖ = 1 := by
    unfold w e
    simp [Complex.norm_exp]
  have heq : Ioc x (x+H) = Ico (x+1) (x+H+1) := by
    ext; simp
  rw [heq, sum_Ico_eq_sum_range, show x+H+1-(x+1) = H by omega] at hc
  change (X : ℝ)/Y ≤ ‖∑ i ∈ range H, g i * w i‖ at hc
  have zero : ∑ i ∈ range q, A (H+i) = 0 := by
    apply sum_eq_zero
    intro i _
    unfold A F
    rw [tail, ite_eq_right (by omega), zero_mul]
  have shift := sum_range_add A H q
  rw [zero, add_zero, Nat.add_comm H q, sum_range_add] at shift
  let R := fun i => F (i+q) * (w (i+q) - w i)
  have eqn : ∑ i ∈ range H, g i * w i =
      (∑ i ∈ range q, A i) + ∑ i ∈ range H, R i := by
    have step : ∀ i ∈ range H, g i * w i = A i - A (q+i) + R i := by
      intro i hi
      have hf : F i = g i + F (i+q) := by
        unfold F
        rw [tail, ite_eq_left (mem_range.mp hi)]
      unfold A R
      rw [hf, Nat.add_comm q i]
      ring
    rw [sum_congr rfl step, sum_add_distrib, sum_sub_distrib, ← shift, add_sub_cancel_right]
  rw [eqn] at hc
  have ba : ‖∑ i ∈ range q, A i‖ ≤ (Y : ℝ)^60 * B := by
    calc
      _ ≤ ∑ _i ∈ range q, B := by
        apply norm_sum_le_of_le
        intro i _
        unfold A
        rw [norm_mul, wn, mul_one]
        exact bound i
      _ = (q : ℝ)*B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hqy) (by unfold B; positivity)
  have br : ‖∑ i ∈ range H, R i‖ ≤ B * (8 * (Y : ℝ)^60) := by
    calc
      _ ≤ ∑ _i ∈ range H, B * (8 * ((Y : ℝ)^60 / X)) := by
        apply norm_sum_le_of_le
        intro i _
        unfold R
        rw [norm_mul]
        apply mul_le_mul (bound _) _ (norm_nonneg _) (by unfold B; positivity)
        unfold w
        rw [← Nat.add_assoc, Nat.cast_add]
        exact (phase a q z _).trans (mul_le_mul_of_nonneg_left hz (by norm_num))
      _ = (H : ℝ) * (B * (8 * ((Y : ℝ)^60 / X))) := by simp
      _ ≤ (X : ℝ) * (B * (8 * ((Y : ℝ)^60 / X))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by unfold B; positivity)
      _ = _ := by field_simp
  have big : (27 : ℝ) < (Y : ℝ)^69 := by
    calc
      _ < (2 : ℝ)^69 := by norm_num
      _ ≤ _ := by gcongr; exact_mod_cast hy
  apply (not_lt_of_ge (hc.trans ((norm_add_le _ _).trans (add_le_add ba br))))
  calc
    _ = (X : ℝ)/Y * (27 / (Y : ℝ)^69) := by unfold B; field_simp; ring
    _ < _ := mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 big)
