import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace TriangleR091

private lemma count_sum {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) = ∑ i : ι, if p i then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

-- A length-n half-open interval is a union of n unit intervals.
private lemma blocks {M : ℕ} (γ : Fin M → ℝ) (B : ℝ)
    (h : ∀ u : ℝ, ((Finset.univ.filter (fun a => u ≤ γ a ∧ γ a < u+1)).card : ℝ) ≤ B)
    (u : ℝ) (n : ℕ) :
    (∑ a : Fin M, if u ≤ γ a ∧ γ a < u + (n : ℝ) then (1 : ℝ) else 0) ≤ n * B := by
  induction n with
  | zero =>
    have hn (a : Fin M) : ¬ (u ≤ γ a ∧ γ a < u) := fun h => h.2.not_ge h.1
    simp [hn]
  | succ n ih =>
    have hu := h (u + n)
    rw [count_sum] at hu
    rw [Nat.cast_succ, add_mul, one_mul]
    refine le_trans ?_ (add_le_add ih hu)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : u ≤ γ a ∧ γ a < u + ((n : ℝ) + 1)
    · rw [ite_eq_left ha]
      rcases lt_or_ge (γ a) (u + (n : ℝ)) with hlt | hge
      · rw [ite_eq_left ⟨ha.1, hlt⟩, ite_eq_right (fun h' => hlt.not_ge h'.1), add_zero]
      · rw [ite_eq_right (fun h' => hge.not_gt h'.2), ite_eq_left ⟨hge, by linarith [ha.2]⟩, zero_add]
    · rw [ite_eq_right ha]
      split_ifs <;> norm_num

private lemma middle_weight (x : ℝ) (hx : |x| ≤ 1 / 2) :
    (1 : ℝ) / 4 ≤ (if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0) := by
  rw [ite_eq_left (show |x| ≤ 1 by linarith)]
  have ha : |Real.pi * x / 2| ≤ Real.pi / 3 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le, Real.pi_pos]
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ha
  rw [Real.cos_abs, Real.cos_pi_div_three] at h
  nlinarith

private lemma pair_bound {M K : ℕ} {T B : ℝ} (γ : Fin M → ℝ)
    (hk : 1 ≤ (K : ℝ)) (hb : 0 ≤ B)
    (hr : ∀ a, T - 2 ≤ γ a ∧ γ a ≤ T + (K : ℝ) + 2)
    (h : ∀ u : ℝ, ((Finset.univ.filter (fun a => u ≤ γ a ∧ γ a < u+1)).card : ℝ) ≤ B) :
    ((Finset.univ.filter (fun p : Fin M × Fin M => |γ p.1 - γ p.2| ≤ 2)).card : ℝ)
        ≤ 30 * (K : ℝ) * B ^ 2 := by
  have total : (M : ℝ) ≤ 6 * K * B := by
    have allpts (i : Fin M) : T - 2 ≤ γ i ∧ γ i < T - 2 + ((K + 5 : ℕ) : ℝ) := by
      exact ⟨(hr i).1, by push_cast; linarith [(hr i).2]⟩
    have h0 := blocks γ B h (T - 2) (K + 5)
    simp only [ite_eq_left (allpts _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h0
    refine h0.trans (mul_le_mul_of_nonneg_right ?_ hb)
    push_cast
    linarith
  rw [count_sum, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Fin M, 5 * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h5 := blocks γ B h (γ i - 2) 5
      norm_num only [Nat.cast_ofNat] at h5
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) h5
      dsimp only
      by_cases hij : |γ i - γ j| ≤ 2
      · have hh := abs_le.mp hij
        rw [ite_eq_left hij, ite_eq_left (show γ i - 2 ≤ γ j ∧ γ j < γ i - 2 + 5 from
          ⟨by linarith [hh.2], by linarith [hh.1]⟩)]
      · rw [ite_eq_right hij]
        split <;> norm_num
    _ = (M : ℝ) * (5 * B) := by simp
    _ ≤ (6 * K * B) * (5 * B) := mul_le_mul_of_nonneg_right total (by positivity)
    _ = _ := by ring

end TriangleR091

open TriangleR091

set_option maxHeartbeats 600000 in
theorem Conjectures.TriangleLogSaving.R091 : (∀ (C1 c2 : ℝ), 0 < C1 → 0 < c2 →
  ∃ C3 c4 C5 : ℝ, 0 < C3 ∧ 0 < c4 ∧ 0 < C5 ∧
    ∀ (T : ℝ) (M : ℕ) (γ : Fin M → ℝ),
      10 ≤ T →
      let K : ℕ := ⌊Real.sqrt T⌋₊
      let g : ℝ → ℝ := fun t => if |t| ≤ 1 then (Real.cos (Real.pi * t / 2)) ^ 2 else 0
      let A : Fin K → ℝ := fun j => ∑ a : Fin M, g (γ a - (T + (j.1 : ℝ) + 1 / 2))
      (∀ a : Fin M, T - 2 ≤ γ a ∧ γ a ≤ T + (K : ℝ) + 2) →
      (∀ t : ℝ, ((Finset.univ.filter (fun a : Fin M => t ≤ γ a ∧ γ a < t + 1)).card : ℝ) ≤ C1 * Real.log T) →
      (c2 * (K : ℝ) * Real.log T ≤
        ((Finset.univ.filter (fun a : Fin M => T + 1 ≤ γ a ∧ γ a ≤ T + (K : ℝ) - 1)).card : ℝ)) →
      (∀ j : Fin K, A j ≤ C3 * Real.log T) ∧
      (c4 * (K : ℝ) * (Real.log T) ^ 2 ≤ ∑ j : Fin K, (A j) ^ 2) ∧
      ((∑ j : Fin K, (A j) ^ 2) ≤ C5 * (K : ℝ) * (Real.log T) ^ 2) ∧
      (((Finset.univ.filter (fun p : Fin M × Fin M => |γ p.1 - γ p.2| ≤ 2)).card : ℝ)
        ≤ C5 * (K : ℝ) * (Real.log T) ^ 2)) := by
  intro C1 c2 hC hc
  refine ⟨3 * C1, (c2 / 4) ^ 2, 30 * C1 ^ 2, by positivity, by positivity, by positivity, ?_⟩
  intro T M γ hT K g A hr hcount hmass
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have hk : 1 ≤ K := by
    apply Nat.le_floor
    apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  have hk' : 1 ≤ (K : ℝ) := by exact_mod_cast hk
  have hkp : 0 < (K : ℝ) := lt_of_lt_of_le zero_lt_one hk'
  let B := C1 * Real.log T
  have hb : 0 ≤ B := mul_nonneg hC.le hl.le
  have hg (x : ℝ) : 0 ≤ g x := by
    dsimp only [g]
    split <;> positivity
  have hn (j : Fin K) : 0 ≤ A j := Finset.sum_nonneg (fun _ _ => hg _)
  have upper (j : Fin K) : A j ≤ 3 * C1 * Real.log T := by
    let u := T + (j.1 : ℝ) + 1 / 2
    have h3 := blocks γ B hcount (u - 1) 3
    norm_num only [Nat.cast_ofNat] at h3
    rw [mul_assoc]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h3
    change g (γ i - u) ≤ _
    dsimp only [g]
    by_cases hi : |γ i - u| ≤ 1
    · have h := abs_le.mp hi
      rw [ite_eq_left hi, ite_eq_left (show u - 1 ≤ γ i ∧ γ i < u - 1 + 3 from
        ⟨by linarith [h.1], by linarith [h.2]⟩)]
      exact Real.cos_sq_le_one _
    · rw [ite_eq_right hi]
      split <;> norm_num
  refine ⟨upper, ?_, ?_, ?_⟩
  · -- An interior label contributes at least 1/4 to the cell containing it.
    have mass : c2 * K * Real.log T / 4 ≤ ∑ j : Fin K, A j := by
      dsimp only [A]
      rw [Finset.sum_comm]
      rw [count_sum] at hmass
      refine (div_le_div_of_nonneg_right hmass (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
      rw [div_eq_mul_inv, Finset.sum_mul]
      simp only [← div_eq_mul_inv]
      refine Finset.sum_le_sum fun i _ => ?_
      split
      next hi =>
        have hy : 0 ≤ γ i - T := by linarith [hi.1]
        have hj : ⌊γ i - T⌋₊ < K := (Nat.floor_lt hy).mpr (by linarith [hi.2])
        let j : Fin K := ⟨⌊γ i - T⌋₊, hj⟩
        have close : |γ i - (T + (j.1 : ℝ) + 1 / 2)| ≤ 1 / 2 := by
          dsimp only [j]
          rw [abs_le]
          constructor <;> linarith [Nat.floor_le hy, Nat.lt_floor_add_one (γ i - T)]
        exact (middle_weight _ close).trans
          (Finset.single_le_sum
            (f := fun k : Fin K => g (γ i - (T + (k.1 : ℝ) + 1 / 2)))
            (fun _ _ => hg _) (Finset.mem_univ j))
      next =>
        rw [zero_div]
        exact Finset.sum_nonneg (fun _ _ => hg _)
    have cs : (∑ j : Fin K, A j) ^ 2 ≤ (K : ℝ) * ∑ j : Fin K, (A j) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin K => (1 : ℝ)) A
    apply le_of_mul_le_mul_left _ hkp
    calc
      _ = (c2 * K * Real.log T / 4) ^ 2 := by ring
      _ ≤ (∑ j : Fin K, A j) ^ 2 := pow_le_pow_left₀ (by positivity) mass _
      _ ≤ _ := cs
  · calc
      _ ≤ ∑ _ : Fin K, (3 * C1 * Real.log T) ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hn j) (upper j) _
      _ = 9 * C1 ^ 2 * K * Real.log T ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := by gcongr; norm_num
  · exact (pair_bound γ hk' hb hr hcount).trans_eq (by dsimp [B]; ring)
