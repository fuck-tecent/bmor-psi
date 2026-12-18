import Mathlib
import Conjectures.OptimizationConstants.UnionClosedLowerThreshold.Core

-- Adapted from Jauser42, Apache-2.0

namespace C6aProof

open Finset Real

noncomputable def H {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  ∑ x : α, -P x * log (P x)

lemma H_le_log_card {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) (P : α → ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (hsupp : ∀ x, x ∉ B → P x = 0) (hB : B.Nonempty) :
    H P ≤ log (#B : ℝ) := by
  have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hstep : ∀ x ∈ B, -P x * log (P x) - P x * log (#B : ℝ) ≤ 1 / (#B : ℝ) - P x := by
    intro x _
    rcases (hP0 x).eq_or_lt with hxz | hxp
    · rw [← hxz]; simp
    · have hle := log_le_sub_one_of_pos (div_pos one_pos (mul_pos hBpos hxp))
      rw [log_div one_ne_zero (mul_pos hBpos hxp).ne', log_one, zero_sub, log_mul hBpos.ne' hxp.ne'] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hxp.le
      have : P x * (1 / ((#B : ℝ) * P x) - 1) = 1 / (#B : ℝ) - P x := by field_simp [hBpos.ne', hxp.ne']
      linarith
  have hsumB : ∑ x ∈ B, P x = 1 := by rw [← hP1]; exact sum_subset (subset_univ B) fun x _ hx => hsupp x hx
  have hHB : H P = ∑ x ∈ B, -P x * log (P x) := by
    unfold H; symm; exact sum_subset (subset_univ B) fun x _ hx => by simp [hsupp x hx]
  have htot := sum_le_sum hstep
  rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, hsumB] at htot
  have hcard : (#B : ℝ) * (1 / (#B : ℝ)) = 1 := by field_simp [hBpos.ne']
  rw [← hHB, one_mul, hcard] at htot; linarith

lemma H_unif {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) (hB : B.Nonempty) :
    H (fun x => if x ∈ B then (1 : ℝ) / (#B : ℝ) else 0) = log (#B : ℝ) := by
  have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  unfold H
  have hsplit : ∑ x : α, -(if x ∈ B then (1 : ℝ) / (#B : ℝ) else 0) * log (if x ∈ B then (1 : ℝ) / (#B : ℝ) else 0) =
      ∑ x ∈ B, -((1 : ℝ) / (#B : ℝ)) * log ((1 : ℝ) / (#B : ℝ)) := by
    rw [← sum_subset (subset_univ B) fun x _ hx => by simp [hx]]
    exact sum_congr rfl fun x hx => by simp [hx]
  rw [hsplit, sum_const, nsmul_eq_mul, one_div, log_inv]; field_simp [hBpos.ne']

lemma pair_entropy_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -a * log a - b * log b = -(a + b) * log (a + b) + (a + b) * h (a / (a + b)) := by
  rcases (add_nonneg ha hb).eq_or_lt with habz | habp
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, h_zero]
  · unfold h
    have h1 : 1 - a / (a + b) = b / (a + b) := by field_simp [habp.ne']; ring
    rw [h1]
    have hta : a * log (a / (a + b)) = a * log a - a * log (a + b) := by
      rcases ha.eq_or_lt with rfl | hap
      · simp
      · rw [log_div hap.ne' habp.ne']; ring
    have htb : b * log (b / (a + b)) = b * log b - b * log (a + b) := by
      rcases hb.eq_or_lt with rfl | hbp
      · simp
      · rw [log_div hbp.ne' habp.ne']; ring
    have hmul : (a + b) * (-(a / (a + b)) * log (a / (a + b)) - b / (a + b) * log (b / (a + b))) =
        -a * log (a / (a + b)) - b * log (b / (a + b)) := by field_simp [habp.ne']
    rw [hmul]; linarith

def consEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by ext <;> simp
  right_inv x := by funext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]

lemma cons_inj {n : ℕ} {a b : Bool} {u v : Fin n → Bool}
    (h : (Fin.cons a u : Fin (n + 1) → Bool) = Fin.cons b v) : a = b ∧ u = v :=
  ⟨by simpa using congrArg (fun f => f 0) h, by simpa using congrArg Fin.tail h⟩

lemma H_succ_eq {n : ℕ} (W : (Fin (n + 1) → Bool) → ℝ) (hW0 : ∀ x, 0 ≤ W x) :
    H W = H (fun x' => W (Fin.cons false x') + W (Fin.cons true x')) +
      ∑ x' : Fin n → Bool, (W (Fin.cons false x') + W (Fin.cons true x')) *
        h (W (Fin.cons true x') / (W (Fin.cons false x') + W (Fin.cons true x'))) := by
  unfold H; rw [← Equiv.sum_comp (consEquiv n)]
  simp only [consEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type_right, Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl fun x' _ => ?_
  have h1 := pair_entropy_eq (hW0 (Fin.cons true x')) (hW0 (Fin.cons false x'))
  rw [show W (Fin.cons true x') + W (Fin.cons false x') = W (Fin.cons false x') + W (Fin.cons true x') by ring] at h1
  linarith

def orVec {n : ℕ} (a b : Fin n → Bool) : Fin n → Bool := fun k => a k || b k

lemma orVec_cons {n : ℕ} (ba bb : Bool) (a b : Fin n → Bool) :
    orVec (Fin.cons ba a) (Fin.cons bb b) = Fin.cons (ba || bb) (orVec a b) := by
  funext i; refine Fin.cases ?_ ?_ i <;> simp [orVec]

lemma orVec_split {n : ℕ} (a b : Fin (n + 1) → Bool) :
    orVec a b = Fin.cons (a 0 || b 0) (orVec (Fin.tail a) (Fin.tail b)) := by
  have ha := ((consEquiv n).right_inv a).symm
  have hb := ((consEquiv n).right_inv b).symm
  conv_lhs => rw [ha, hb]
  exact orVec_cons (a 0) (b 0) (Fin.tail a) (Fin.tail b)

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ u : ι, a u) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ u : ι, a u ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1 : ℝ)) a

noncomputable def orDist {n : ℕ} (J : (Fin n → Bool) → (Fin n → Bool) → ℝ) (z : Fin n → Bool) : ℝ :=
  ∑ a, ∑ b, if orVec a b = z then J a b else 0

lemma orDist_nonneg {n : ℕ} {J : (Fin n → Bool) → (Fin n → Bool) → ℝ} (hJ : ∀ a b, 0 ≤ J a b) (z : Fin n → Bool) :
    0 ≤ orDist J z :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => by split_ifs <;> [exact hJ a b; exact le_rfl]

lemma orDist_sum {n : ℕ} {J : (Fin n → Bool) → (Fin n → Bool) → ℝ} (hsum : ∑ a, ∑ b, J a b = 1) :
    ∑ z, orDist J z = 1 := by
  simp only [orDist]; rw [sum_comm]
  have h1 : ∀ a, ∑ z, ∑ b, (if orVec a b = z then J a b else 0) = ∑ b, J a b := fun a => by
    rw [sum_comm]; simp
  simp_rw [h1]; exact hsum

lemma orDist_supp {n : ℕ} {B : Finset (Fin n → Bool)} (hBor : ∀ a ∈ B, ∀ b ∈ B, orVec a b ∈ B)
    {J : (Fin n → Bool) → (Fin n → Bool) → ℝ} (hJ : ∀ a b, (a ∉ B ∨ b ∉ B) → J a b = 0)
    (z : Fin n → Bool) (hz : z ∉ B) : orDist J z = 0 := by
  apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _
  split_ifs with hor
  · by_cases ha : a ∈ B
    · by_cases hb : b ∈ B
      · exact absurd (hor ▸ hBor a ha b hb) hz
      · exact hJ a b (Or.inr hb)
    · exact hJ a b (Or.inl ha)
  · rfl

private lemma sum_cons_split {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, g x = ∑ x', (g (Fin.cons false x') + g (Fin.cons true x')) := by
  rw [← Equiv.sum_comp (consEquiv n)]
  simp only [consEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type_right, Fintype.sum_bool]
  exact sum_congr rfl fun _ _ => add_comm _ _

lemma H_orDist_step {n : ℕ}
    (J : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℝ)
    (J₀ : (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (q : (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (hJ0 : ∀ a b, 0 ≤ J a b) (hJ₀0 : ∀ a' b', 0 ≤ J₀ a' b')
    (hq0 : ∀ a' b', 0 ≤ q a' b') (hq1 : ∀ a' b', q a' b' ≤ 1)
    (hmarg : ∀ a' b', ∑ ba : Bool, ∑ bb : Bool, J (Fin.cons ba a') (Fin.cons bb b') = J₀ a' b')
    (hff : ∀ a' b', J (Fin.cons false a') (Fin.cons false b') = J₀ a' b' * q a' b') :
    ∑ a', ∑ b', J₀ a' b' * h (q a' b') ≤ H (orDist J) - H (orDist J₀) := by
  have hmarg_z : ∀ z', orDist J (Fin.cons false z') + orDist J (Fin.cons true z') = orDist J₀ z' := by
    intro z'; simp only [orDist]; rw [← sum_add_distrib]
    have hinner : ∀ a : Fin (n + 1) → Bool,
        (∑ b, if orVec a b = Fin.cons false z' then J a b else 0) +
        (∑ b, if orVec a b = Fin.cons true z' then J a b else 0) =
        ∑ b, if orVec (Fin.tail a) (Fin.tail b) = z' then J a b else 0 := fun a => by
      rw [← sum_add_distrib]; refine sum_congr rfl fun b _ => ?_
      rw [orVec_split a b]
      by_cases ht : orVec (Fin.tail a) (Fin.tail b) = z'
      · rw [ht]; cases a 0 || b 0 <;> simp
      · have h1 : (Fin.cons (a 0 || b 0) (orVec (Fin.tail a) (Fin.tail b)) : Fin (n + 1) → Bool) ≠ Fin.cons false z' :=
          fun h => ht (cons_inj h).2
        have h2 : (Fin.cons (a 0 || b 0) (orVec (Fin.tail a) (Fin.tail b)) : Fin (n + 1) → Bool) ≠ Fin.cons true z' :=
          fun h => ht (cons_inj h).2
        simp [ht, h1, h2]
    simp_rw [hinner, sum_cons_split]; simp only [Fin.tail_cons]
    refine sum_congr rfl fun a' _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun b' _ => ?_
    split_ifs
    · have := hmarg a' b'; simp only [Fintype.sum_bool] at this; linarith
    · ring
  have hfalse_z : ∀ z', orDist J (Fin.cons false z') =
      ∑ a', ∑ b', if orVec a' b' = z' then J₀ a' b' * q a' b' else 0 := by
    intro z'; simp only [orDist]
    rw [sum_cons_split]; refine sum_congr rfl fun a' _ => ?_
    simp_rw [sum_cons_split, orVec_cons]
    rw [← sum_add_distrib]; refine sum_congr rfl fun b' _ => ?_
    have hne : (Fin.cons true (orVec a' b') : Fin (n + 1) → Bool) ≠ Fin.cons false z' := fun h => Bool.noConfusion (cons_inj h).1
    have hiff : ((Fin.cons false (orVec a' b') : Fin (n + 1) → Bool) = Fin.cons false z') ↔ orVec a' b' = z' :=
      ⟨fun h => (cons_inj h).2, fun h => by rw [h]⟩
    simp [hne, hiff, hff]
  have hHJ := H_succ_eq (orDist J) (orDist_nonneg hJ0)
  have h1 : (fun z' => orDist J (Fin.cons false z') + orDist J (Fin.cons true z')) = orDist J₀ := funext hmarg_z
  rw [h1] at hHJ; simp_rw [hmarg_z] at hHJ
  have hsym : ∀ z', orDist J₀ z' * h (orDist J (Fin.cons true z') / orDist J₀ z') =
      orDist J₀ z' * h (orDist J (Fin.cons false z') / orDist J₀ z') := fun z' => by
    by_cases hz : orDist J₀ z' = 0
    · simp [hz]
    · have heq : orDist J (Fin.cons true z') / orDist J₀ z' = 1 - orDist J (Fin.cons false z') / orDist J₀ z' := by
        have := hmarg_z z'; field_simp [hz]; linarith
      rw [heq, h_symm]
  simp_rw [hsym] at hHJ
  have hpart : ∑ a', ∑ b', J₀ a' b' * h (q a' b') =
      ∑ z' : Fin n → Bool, ∑ p : (Fin n → Bool) × (Fin n → Bool),
        (if orVec p.1 p.2 = z' then J₀ p.1 p.2 else 0) * h (q p.1 p.2) := by
    symm; simp only [Fintype.sum_prod_type]; rw [sum_comm]
    refine sum_congr rfl fun a' _ => ?_; rw [sum_comm]
    refine sum_congr rfl fun b' _ => ?_; simp [ite_mul, zero_mul]
  have hdiff : H (orDist J) - H (orDist J₀) = ∑ z', orDist J₀ z' * h (orDist J (Fin.cons false z') / orDist J₀ z') := by
    linarith
  rw [hdiff, hpart]
  refine sum_le_sum fun z' _ => ?_
  have hj := sum_mul_h_le_weighted univ
    (fun p : (Fin n → Bool) × (Fin n → Bool) => if orVec p.1 p.2 = z' then J₀ p.1 p.2 else 0)
    (fun p => q p.1 p.2)
    (fun p _ => by split_ifs <;> [exact hJ₀0 _ _; exact le_rfl]) (fun p _ => hq0 _ _) (fun p _ => hq1 _ _)
  have hW : (∑ p : (Fin n → Bool) × (Fin n → Bool), if orVec p.1 p.2 = z' then J₀ p.1 p.2 else 0) = orDist J₀ z' := by
    simp [Fintype.sum_prod_type, orDist]
  have hN : (∑ p : (Fin n → Bool) × (Fin n → Bool),
      (if orVec p.1 p.2 = z' then J₀ p.1 p.2 else 0) * q p.1 p.2) = orDist J (Fin.cons false z') := by
    rw [hfalse_z]; simp only [Fintype.sum_prod_type]; refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => by split_ifs <;> ring
  rw [hW, hN] at hj; exact hj

lemma Ineq2ST_of_box (hcert : checkBox 32 200000 20000000000 200000 20000000000 = true) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      (40501 / 50000 : ℝ) * ((1 - t) * h s + (1 - s) * h t) ≤
        (17 / 20 : ℝ) * h ((1 - s) * (1 - t)) + (3 / 20 : ℝ) * gfn s * gfn t := by
  have hall_uv : ∀ u v : ℝ, 0 < v → v ≤ u → Ineq2UV u v := by
    intro u v hv0 hvu
    by_cases htail : 20 ≤ u + v
    · exact ineq2_tail (lt_of_lt_of_le hv0 hvu) hv0 htail
    · by_cases hcorn : u ≤ 1 / 100
      · exact ineq2_corner hv0 hvu hcorn
      · by_cases hstrip : v ≤ 1 / 5000
        · exact ineq2_strip hv0 hstrip (le_of_not_ge hcorn)
        · have hv1 : (200000 : ℝ) / SC ≤ v := by have : (1 / 5000 : ℝ) < v := not_le.mp hstrip; simp only [SC]; norm_num at *; linarith
          have hu1 : (200000 : ℝ) / SC ≤ u := le_trans hv1 hvu
          have hu2 : u ≤ (20000000000 : ℝ) / SC := by simp only [SC]; norm_num; linarith
          have hv2 : v ≤ (20000000000 : ℝ) / SC := by simp only [SC]; norm_num; linarith
          exact checkBox_sound 32 200000 20000000000 200000 20000000000 (by decide) hcert u v hv0 hvu hu1 hu2 hv1 hv2
  intro s t hs0 hs1 ht0 ht1
  rcases hs1.eq_or_lt with rfl | hs1'; · simp [h_one, gfn, pfn, f, h_zero]
  rcases ht1.eq_or_lt with rfl | ht1'; · simp [h_one, gfn, pfn, f, h_zero]
  rcases hs0.eq_or_lt with rfl | hs0'
  · simp only [sub_zero, one_mul, h_zero, mul_zero, zero_add, h_symm]
    have hh := h_nonneg ht0 ht1
    have hg : 0 ≤ (3 / 20 : ℝ) * gfn 0 * gfn t := mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (sqrt_nonneg _)
    linarith
  rcases ht0.eq_or_lt with rfl | ht0'
  · simp only [sub_zero, one_mul, mul_one, h_zero, mul_zero, add_zero, h_symm]
    have hh := h_nonneg hs0 hs1
    have hg : 0 ≤ (3 / 20 : ℝ) * gfn s * gfn 0 := mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (sqrt_nonneg _)
    linarith
  set u := -log (1 - s); set v := -log (1 - t)
  have h1s : 0 < 1 - s := by linarith
  have h1t : 0 < 1 - t := by linarith
  have hu0 : 0 < u := by have := log_neg h1s (by linarith); linarith
  have hv0 : 0 < v := by have := log_neg h1t (by linarith); linarith
  have hexpu : exp (-u) = 1 - s := by simp [u, exp_log h1s]
  have hexpv : exp (-v) = 1 - t := by simp [v, exp_log h1t]
  have huv_ineq : Ineq2UV u v := by
    rcases le_total v u with hvu | huv
    · exact hall_uv u v hv0 hvu
    · have := hall_uv v u hu0 huv; unfold Ineq2UV at this ⊢
      rw [add_comm v u, show (3 / 20 : ℝ) * Gfn v * Gfn u = (3 / 20 : ℝ) * Gfn u * Gfn v by ring] at this; linarith
  unfold Ineq2UV at huv_ineq
  rw [F_eq_h_div, hexpu, h_symm, F_eq_h_div, hexpv, h_symm, F_eq_h_div, neg_add, exp_add, hexpu, hexpv,
      Gfn_eq_g_div hu0, hexpu, sub_sub_cancel, Gfn_eq_g_div hv0, hexpv, sub_sub_cancel] at huv_ineq
  have hmul := mul_le_mul_of_nonneg_left huv_ineq (mul_pos h1s h1t).le
  have hl : (1 - s) * (1 - t) * ((40501 / 50000 : ℝ) * (h s / (1 - s) + h t / (1 - t))) =
      (40501 / 50000 : ℝ) * ((1 - t) * h s + (1 - s) * h t) := by field_simp [h1s.ne', h1t.ne']
  have hr : (1 - s) * (1 - t) * ((17 / 20 : ℝ) * (h ((1 - s) * (1 - t)) / ((1 - s) * (1 - t))) +
      (3 / 20 : ℝ) * (gfn s / (1 - s)) * (gfn t / (1 - t))) =
      (17 / 20 : ℝ) * h ((1 - s) * (1 - t)) + (3 / 20 : ℝ) * gfn s * gfn t := by field_simp [h1s.ne', h1t.ne']
  linarith

set_option maxHeartbeats 12000000 in
lemma master_coupling_induction
    (hineq2 : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      (40501 / 50000 : ℝ) * ((1 - t) * h s + (1 - s) * h t) ≤
        (17 / 20 : ℝ) * h ((1 - s) * (1 - t)) + (3 / 20 : ℝ) * gfn s * gfn t) :
    ∀ (n : ℕ) (P : (Fin n → Bool) → ℝ),
      (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
      (∀ k : Fin n, ∑ x, (if x k = true then P x else 0) ≤ 38273 / 100000) →
      ∃ Q : (Fin n → Bool) → (Fin n → Bool) → ℝ,
        (∀ u x, 0 ≤ Q u x) ∧ (∀ u, ∑ x, Q u x = 1) ∧ (∀ u x, P x = 0 → Q u x = 0) ∧
        (∀ x, (∑ u, Q u x) / ((2 ^ n : ℕ) : ℝ) = P x) ∧
        (2 * (40501 / 50000 : ℝ) * (1 - 38273 / 100000 : ℝ)) * H P ≤
          (17 / 20 : ℝ) * H (orDist fun a b => P a * P b) +
          (3 / 20 : ℝ) * H (orDist fun a b => (∑ u, Q u a * Q u b) / ((2 ^ n : ℕ) : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro P hP0 hP1 _
    refine ⟨fun _ x => P x, fun _ x => hP0 x, fun _ => hP1, fun _ _ hx => hx, fun x => by simp, ?_⟩
    have huniq : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x => funext fun i => Fin.elim0 i
    have hP_one : P Fin.elim0 = 1 := by rw [← hP1, Fintype.sum_unique]; rfl
    have hHz : ∀ f : (Fin 0 → Bool) → ℝ, f Fin.elim0 = 1 → H f = 0 := fun f hf => by
      simp [H, show ∀ x, f x = 1 from fun x => by rw [huniq x, hf]]
    have hHP := hHz P hP_one
    have hH1 := hHz (orDist fun a b : Fin 0 → Bool => P a * P b) (by simp [orDist, huniq, hP_one])
    have hH2 := hHz (orDist fun a b : Fin 0 → Bool => (∑ _u : Fin 0 → Bool, P a * P b) / ((2 ^ 0 : ℕ) : ℝ)) (by simp [orDist, huniq, hP_one])
    rw [hHP, hH1, hH2]; norm_num
  | succ n ih =>
    intro P hP0 hP1 hmarg
    let P₀ : (Fin n → Bool) → ℝ := fun x' => P (Fin.cons false x') + P (Fin.cons true x')
    have hP₀0 : ∀ x', 0 ≤ P₀ x' := fun x' => add_nonneg (hP0 _) (hP0 _)
    have hP₀1 : ∑ x', P₀ x' = 1 := by rw [← hP1, sum_cons_split]
    have hmarg₀ : ∀ k : Fin n, ∑ x', (if x' k = true then P₀ x' else 0) ≤ 38273 / 100000 := fun k => by
      have hk := hmarg k.succ
      rw [sum_cons_split] at hk
      simp only [Fin.cons_succ] at hk
      have heq : ∑ x', ((if x' k = true then P (Fin.cons false x') else 0) + (if x' k = true then P (Fin.cons true x') else 0)) =
          ∑ x', (if x' k = true then P₀ x' else 0) := sum_congr rfl fun x' _ => by simp only [P₀]; split_ifs <;> ring
      linarith
    obtain ⟨Q₀, hQ₀0, hQ₀1, hQ₀supp, hQ₀avg, hIH⟩ := ih P₀ hP₀0 hP₀1 hmarg₀
    let s : (Fin n → Bool) → ℝ := fun x' => if P₀ x' = 0 then 0 else P (Fin.cons true x') / P₀ x'
    have hs0 : ∀ x', 0 ≤ s x' := fun x' => by simp only [s]; split_ifs with h; exact le_rfl; exact div_nonneg (hP0 _) (hP₀0 x')
    have hs1 : ∀ x', s x' ≤ 1 := fun x' => by
      simp only [s]; split_ifs with h
      · norm_num
      · rw [div_le_one (lt_of_le_of_ne (hP₀0 x') (Ne.symm h))]; simp only [P₀]; linarith [hP0 (Fin.cons false x')]
    have hP_true : ∀ x', P (Fin.cons true x') = P₀ x' * s x' := fun x' => by
      simp only [s]; split_ifs with h
      · have : P (Fin.cons true x') = 0 := by
          have := hP0 (Fin.cons false x'); have := hP0 (Fin.cons true x')
          simp only [P₀] at h; linarith
        simp [h, this]
      · field_simp [h]
    have hP_false : ∀ x', P (Fin.cons false x') = P₀ x' * (1 - s x') := fun x' => by
      have := hP_true x'; simp only [P₀] at this ⊢; linarith
    let kStep (σ b : Bool) (r : ℝ) : ℝ :=
      match σ, b with
      | true, false => (1 - r) + f r | true, true => r - f r
      | false, false => (1 - r) - f r | false, true => r + f r
    let Q : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℝ :=
      fun u x => Q₀ (Fin.tail u) (Fin.tail x) * kStep (u 0) (x 0) (s (Fin.tail x))
    have hkStep_nn : ∀ σ b r, 0 ≤ r → r ≤ 1 → 0 ≤ kStep σ b r := fun σ b r hr0 hr1 => by
      have := f_bounds hr0 hr1; cases σ <;> cases b <;> simp only [kStep] <;> linarith
    have hkStep_sum : ∀ σ r, kStep σ false r + kStep σ true r = 1 := fun σ r => by cases σ <;> simp [kStep]
    have hQ0 : ∀ u x, 0 ≤ Q u x := fun u x => mul_nonneg (hQ₀0 _ _) (hkStep_nn _ _ _ (hs0 _) (hs1 _))
    have hQ1 : ∀ u, ∑ x, Q u x = 1 := fun u => by
      rw [sum_cons_split]
      simp only [Q, Fin.cons_zero, Fin.tail_cons]
      have : ∀ x', Q₀ (Fin.tail u) x' * kStep (u 0) false (s x') + Q₀ (Fin.tail u) x' * kStep (u 0) true (s x') =
          Q₀ (Fin.tail u) x' := fun x' => by rw [← mul_add, hkStep_sum, mul_one]
      simp_rw [this, hQ₀1]
    set c2 : ℝ := ((2 ^ n : ℕ) : ℝ)
    have hc2 : ((2 ^ (n + 1) : ℕ) : ℝ) = c2 * 2 := by rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    have hQsupp : ∀ u x, P x = 0 → Q u x = 0 := fun u x hx => by
      rw [show x = Fin.cons (x 0) (Fin.tail x) from (consEquiv n).right_inv x |>.symm] at hx; simp only [Q]
      by_cases hP0z : P₀ (Fin.tail x) = 0
      · rw [hQ₀supp _ _ hP0z, zero_mul]
      · cases hb : x 0 <;> rw [hb] at hx
        · have : s (Fin.tail x) = 1 := by
            rcases mul_eq_zero.mp (hx ▸ hP_false (Fin.tail x)).symm with h1 | h2; exact absurd h1 hP0z; linarith
          rw [this]; cases u 0 <;> simp [kStep, f]
        · have : s (Fin.tail x) = 0 := by
            rcases mul_eq_zero.mp (hx ▸ hP_true (Fin.tail x)).symm with h1 | h2; exact absurd h1 hP0z; exact h2
          rw [this]; cases u 0 <;> simp [kStep, f]
    have hQavg : ∀ x, (∑ u, Q u x) / c2 / 2 = P x := fun x => by
      have hx_cons : x = Fin.cons (x 0) (Fin.tail x) := (consEquiv n).right_inv x |>.symm
      rw [sum_cons_split]; simp only [Q, Fin.cons_zero, Fin.tail_cons]
      have hfac : ∑ u', (Q₀ u' (Fin.tail x) * kStep false (x 0) (s (Fin.tail x)) +
          Q₀ u' (Fin.tail x) * kStep true (x 0) (s (Fin.tail x))) =
          (∑ u', Q₀ u' (Fin.tail x)) * (kStep false (x 0) (s (Fin.tail x)) + kStep true (x 0) (s (Fin.tail x))) := by
        rw [sum_mul]; exact sum_congr rfl fun u' _ => by ring
      rw [hfac, show ((∑ u', Q₀ u' (Fin.tail x)) * (kStep false (x 0) (s (Fin.tail x)) + kStep true (x 0) (s (Fin.tail x)))) / c2 / 2 =
          ((∑ u', Q₀ u' (Fin.tail x)) / c2) * ((kStep false (x 0) (s (Fin.tail x)) + kStep true (x 0) (s (Fin.tail x))) / 2) by ring, hQ₀avg]
      conv_rhs => rw [hx_cons]
      cases x 0 <;> simp only [kStep, hP_false, hP_true] <;> ring
    have hQavg' : ∀ x, (∑ u, Q u x) / ((2 ^ (n + 1) : ℕ) : ℝ) = P x := fun x => by
      rw [hc2, ← div_div]; exact hQavg x
    refine ⟨Q, hQ0, hQ1, hQsupp, hQavg', ?_⟩
    let J_ind : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℝ := fun a b => P a * P b
    let J_ind₀ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun a' b' => P₀ a' * P₀ b'
    let J_ex5 : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℝ := fun a b => (∑ u, Q u a * Q u b) / (c2 * 2)
    let J_ex5₀ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun a' b' => (∑ u', Q₀ u' a' * Q₀ u' b') / c2
    have hHind_step := H_orDist_step J_ind J_ind₀ (fun a' b' => (1 - s a') * (1 - s b'))
      (fun a b => mul_nonneg (hP0 a) (hP0 b)) (fun a' b' => mul_nonneg (hP₀0 a') (hP₀0 b'))
      (fun a' b' => mul_nonneg (by linarith [hs1 a']) (by linarith [hs1 b']))
      (fun a' b' => by nlinarith [hs0 a', hs1 a', hs0 b', hs1 b'])
      (fun a' b' => by simp [J_ind, J_ind₀, P₀]; ring)
      (fun a' b' => by simp [J_ind, J_ind₀, hP_false]; ring)
    have hHex5_step_aux := H_orDist_step J_ex5 J_ex5₀ (fun a' b' => pfn (s a') (s b'))
      (fun a b => div_nonneg (sum_nonneg fun u _ => mul_nonneg (hQ0 u a) (hQ0 u b)) (by positivity))
      (fun a' b' => div_nonneg (sum_nonneg fun u' _ => mul_nonneg (hQ₀0 u' a') (hQ₀0 u' b')) (by positivity))
      (fun a' b' => by rw [pfn_eq]; have := hs0 a'; have := hs1 a'; have := hs0 b'; have := hs1 b'; positivity)
      (fun a' b' => by have := f_bounds (hs0 a') (hs1 a'); have := f_bounds (hs0 b') (hs1 b'); unfold pfn; nlinarith [hs0 a', hs1 a', hs0 b', hs1 b'])
      (fun a' b' => by
        simp only [J_ex5, J_ex5₀, Fintype.sum_bool, ← sum_div, ← sum_add_distrib]
        rw [sum_cons_split]; simp only [Q, Fin.cons_zero, Fin.tail_cons, kStep]
        rw [show (∑ x, _) = 2 * ∑ u', Q₀ u' a' * Q₀ u' b' by rw [mul_sum]; exact sum_congr rfl fun u' _ => by ring]
        field_simp)
      (fun a' b' => by
        simp only [J_ex5, J_ex5₀]
        rw [sum_cons_split]; simp only [Q, Fin.cons_zero, Fin.tail_cons, kStep]
        rw [show (∑ x, _) = 2 * (∑ u', Q₀ u' a' * Q₀ u' b') * pfn (s a') (s b') by
          rw [mul_sum, sum_mul]; exact sum_congr rfl fun u' _ => by simp only [pfn]; ring]
        field_simp)
    have hstep2 : (∑ u', (∑ a', Q₀ u' a' * gfn (s a')) ^ 2) / c2 ≤ ∑ a', ∑ b', J_ex5₀ a' b' * h (pfn (s a') (s b')) := by
      have hcomm : ∑ a', ∑ b', J_ex5₀ a' b' * h (pfn (s a') (s b')) =
          (∑ u', ∑ a', ∑ b', Q₀ u' a' * Q₀ u' b' * h (pfn (s a') (s b'))) / c2 := by
        simp only [J_ex5₀, div_mul_eq_mul_div, ← sum_div, sum_mul]; congr 1
        exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
      rw [hcomm]; refine div_le_div_of_nonneg_right (sum_le_sum fun u' _ => ?_) (by positivity)
      rw [sq, sum_mul_sum]; refine sum_le_sum fun a' _ => sum_le_sum fun b' _ => ?_
      rw [show Q₀ u' a' * gfn (s a') * (Q₀ u' b' * gfn (s b')) = (Q₀ u' a' * Q₀ u' b') * (gfn (s a') * gfn (s b')) by ring]
      exact mul_le_mul_of_nonneg_left (ineq1_log_submod (hs0 a') (hs1 a') (hs0 b') (hs1 b')) (mul_nonneg (hQ₀0 _ _) (hQ₀0 _ _))
    have hstep3 : ∑ a', ∑ b', P₀ a' * P₀ b' * (gfn (s a') * gfn (s b')) ≤ (∑ u', (∑ a', Q₀ u' a' * gfn (s a')) ^ 2) / c2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (fun u' : Fin n → Bool => ∑ a', Q₀ u' a' * gfn (s a'))
      have h2p : (0 : ℝ) < c2 := by positivity
      rw [show (Fintype.card (Fin n → Bool) : ℝ) = c2 by simp [c2],
        show ∑ u', ∑ a', Q₀ u' a' * gfn (s a') = c2 * ∑ a', P₀ a' * gfn (s a') by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun a' _ => ?_
          rw [← sum_mul, ← hQ₀avg a']; field_simp [h2p.ne'],
        mul_pow] at hcs
      have hdiv : (∑ a', P₀ a' * gfn (s a')) ^ 2 ≤ (∑ u', (∑ a', Q₀ u' a' * gfn (s a')) ^ 2) / c2 := by rw [le_div_iff₀ h2p]; nlinarith
      rw [sq, sum_mul_sum] at hdiv
      exact le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)) hdiv
    have hHex5_step := le_trans hstep3 (le_trans hstep2 hHex5_step_aux)
    have h1 : ∑ a', ∑ b', P₀ a' * P₀ b' * ((40501 / 50000 : ℝ) * ((1 - s b') * h (s a') + (1 - s a') * h (s b'))) ≤
        (17 / 20 : ℝ) * (H (orDist J_ind) - H (orDist J_ind₀)) + (3 / 20 : ℝ) * (H (orDist J_ex5) - H (orDist J_ex5₀)) := by
      have hpt := sum_le_sum (s := (univ : Finset (Fin n → Bool))) fun a' _ =>
        sum_le_sum (s := (univ : Finset (Fin n → Bool))) fun b' _ =>
          mul_le_mul_of_nonneg_left (hineq2 (s a') (s b') (hs0 a') (hs1 a') (hs0 b') (hs1 b')) (mul_nonneg (hP₀0 a') (hP₀0 b'))
      have hsp : ∑ a', ∑ b', P₀ a' * P₀ b' * ((17 / 20 : ℝ) * h ((1 - s a') * (1 - s b')) + (3 / 20 : ℝ) * gfn (s a') * gfn (s b')) =
          (17 / 20 : ℝ) * (∑ a', ∑ b', P₀ a' * P₀ b' * h ((1 - s a') * (1 - s b'))) +
          (3 / 20 : ℝ) * (∑ a', ∑ b', P₀ a' * P₀ b' * (gfn (s a') * gfn (s b'))) := by
        simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => by ring
      linarith
    have hlhs_eval : ∑ a', ∑ b', P₀ a' * P₀ b' * ((40501 / 50000 : ℝ) * ((1 - s b') * h (s a') + (1 - s a') * h (s b'))) =
        (2 * (40501 / 50000 : ℝ) * (1 - ∑ b', P₀ b' * s b')) * (∑ a', P₀ a' * h (s a')) := by
      have h1 : ∑ a', ∑ b', P₀ a' * P₀ b' * ((1 - s b') * h (s a')) = (1 - ∑ b', P₀ b' * s b') * (∑ a', P₀ a' * h (s a')) := by
        rw [← show ∑ b', P₀ b' * (1 - s b') = 1 - ∑ b', P₀ b' * s b' by simp_rw [mul_sub, mul_one, sum_sub_distrib, hP₀1],
          sum_comm, sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      have h2 : ∑ a', ∑ b', P₀ a' * P₀ b' * ((1 - s a') * h (s b')) = (1 - ∑ b', P₀ b' * s b') * (∑ a', P₀ a' * h (s a')) := by
        rw [← h1, sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      calc ∑ a', ∑ b', P₀ a' * P₀ b' * ((40501 / 50000 : ℝ) * ((1 - s b') * h (s a') + (1 - s a') * h (s b')))
          = (40501 / 50000 : ℝ) * ((∑ a', ∑ b', P₀ a' * P₀ b' * ((1 - s b') * h (s a'))) +
            ∑ a', ∑ b', P₀ a' * P₀ b' * ((1 - s a') * h (s b'))) := by
            simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [h1, h2]; ring
    have hmarg0 : ∑ b', P₀ b' * s b' ≤ 38273 / 100000 := by
      have hm0 := hmarg 0; rw [← Equiv.sum_comp (consEquiv n)] at hm0
      simp only [consEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type_right, Fintype.sum_bool, Fin.cons_zero, ↓reduceIte, Bool.false_eq_true, add_zero, hP_true] at hm0
      exact hm0
    have hHP_diff : H P - H P₀ = ∑ a', P₀ a' * h (s a') := by
      have heq : ∑ a', P₀ a' * h (P (Fin.cons true a') / P₀ a') = ∑ a', P₀ a' * h (s a') :=
        sum_congr rfl fun a' _ => by by_cases h0 : P₀ a' = 0 <;> simp [s, h0]
      linarith [H_succ_eq P hP0]
    have hH_nn : 0 ≤ ∑ a', P₀ a' * h (s a') := sum_nonneg fun a' _ => mul_nonneg (hP₀0 a') (h_nonneg (hs0 a') (hs1 a'))
    have hrat : 2 * (40501 / 50000 : ℝ) * (1 - 38273 / 100000 : ℝ) ≤ 2 * (40501 / 50000 : ℝ) * (1 - ∑ b', P₀ b' * s b') := by nlinarith
    rw [hlhs_eval] at h1
    have hstep := le_trans (mul_le_mul_of_nonneg_right hrat hH_nn) h1
    change _ ≤ (17 / 20 : ℝ) * H (orDist J_ind) + (3 / 20 : ℝ) * H (orDist fun a b => (∑ u, Q u a * Q u b) / ((2 ^ (n + 1) : ℕ) : ℝ))
    have hJex5 : orDist J_ex5 = orDist fun a b => (∑ u, Q u a * Q u b) / ((2 ^ (n + 1) : ℕ) : ℝ) := by simp only [J_ex5, hc2]
    rw [← hJex5]; linarith [hIH, hstep, hHP_diff]

noncomputable def c6a : ℝ := sSup {a : ℝ | ∀ F : Finset (Finset ℕ), F ≠ {∅} → (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) → ∃ i : ℕ, a * (F.card : ℝ) ≤ ((F.filter (fun Y => i ∈ Y)).card : ℝ)}

theorem main_from_cert (hcert : checkBox 32 200000 20000000000 200000 20000000000 = true) :
    (0.38272 : ℝ) < c6a := by
  let S : Set ℝ := {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
    (∀ᵉ (X ∈ A) (Y ∈ A), X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}}
  have hBdd : BddAbove S := ⟨1 / 2, fun c hc => by
    let A₀ : Finset (Finset ℕ) := {∅, {0}}
    have hne : A₀ ≠ {∅} := fun h => by
      have : ({0} : Finset ℕ) ∈ ({∅} : Finset (Finset ℕ)) := h ▸ by simp [A₀]
      simp at this
    have huc : ∀ X ∈ A₀, ∀ Y ∈ A₀, X ∪ Y ∈ A₀ := fun X hX Y hY => by
      simp only [A₀, mem_insert, mem_singleton] at hX hY ⊢; rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp
    obtain ⟨i, hi⟩ := hc A₀ hne huc
    have hcardA : #A₀ = 2 := by simp [A₀]
    have hsub : #{x ∈ A₀ | i ∈ x} ≤ 1 := le_trans (card_le_card (t := ({{0}} : Finset (Finset ℕ))) (fun x hx => by
      simp only [A₀, mem_filter, mem_insert, mem_singleton] at hx ⊢
      rcases hx.1 with rfl | rfl
      · simp at hx
      · simp_all)) (by simp)
    rw [hcardA] at hi; have : (#{x ∈ A₀ | i ∈ x} : ℝ) ≤ 1 := by exact_mod_cast hsub
    norm_num at hi; linarith⟩
  have hmem : (38273 / 100000 : ℝ) ∈ S := by
    intro A hne huc
    by_cases hA0 : A = ∅
    · subst hA0; exact ⟨0, by simp⟩
    have hAne := nonempty_iff_ne_empty.mpr hA0
    by_cases hA1 : #A = 1
    · obtain ⟨X, rfl⟩ := card_eq_one.mp hA1
      obtain ⟨i, hi⟩ := (nonempty_iff_ne_empty (s := X)).mpr (fun h => hne (by rw [h]))
      refine ⟨i, ?_⟩
      have : {x ∈ ({X} : Finset (Finset ℕ)) | i ∈ x} = {X} := by
        ext x; simp only [mem_filter, mem_singleton]; exact ⟨And.left, fun h => ⟨h, h ▸ hi⟩⟩
      rw [this]; norm_num
    have hA2 : 2 ≤ #A := by have := hAne.card_pos; omega
    by_contra hcon; push Not at hcon
    let U : Finset ℕ := A.biUnion id; let n : ℕ := #U; let e : Fin n ≃ U := (equivFin U).symm
    let enc : Finset ℕ → (Fin n → Bool) := fun X k => decide ((e k).1 ∈ X)
    have henc_inj : Set.InjOn enc A := fun X hX Y hY heq => by
      ext m; by_cases hmU : m ∈ U
      · have h1 := congrFun heq (e.symm ⟨m, hmU⟩)
        simpa [enc] using h1
      · exact iff_of_false (fun hm => hmU (mem_biUnion.mpr ⟨X, hX, hm⟩)) (fun hm => hmU (mem_biUnion.mpr ⟨Y, hY, hm⟩))
    let B : Finset (Fin n → Bool) := A.image enc
    have hcardB : #B = #A := card_image_of_injOn henc_inj
    have hBne : B.Nonempty := image_nonempty.mpr hAne
    have hB_or : ∀ a ∈ B, ∀ b ∈ B, orVec a b ∈ B := fun a ha b hb => by
      obtain ⟨X, hX, rfl⟩ := mem_image.mp ha; obtain ⟨Y, hY, rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨X ∪ Y, huc X hX Y hY, funext fun k => by simp [enc, orVec, mem_union]⟩
    let P : (Fin n → Bool) → ℝ := fun x => if x ∈ B then (1 : ℝ) / (#B : ℝ) else 0
    have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hBne.card_pos
    have hP0 : ∀ x, 0 ≤ P x := fun x => by simp only [P]; split_ifs; exact div_nonneg zero_le_one hBpos.le; exact le_rfl
    have hP1 : ∑ x, P x = 1 := by
      simp only [P]; rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]; field_simp [hBpos.ne']
    have hmarg : ∀ k : Fin n, ∑ x, (if x k = true then P x else 0) ≤ 38273 / 100000 := fun k => by
      have hk := (hcon (e k).1).le
      have hcnt : #{x ∈ B | x k = true} = #{X ∈ A | (e k).1 ∈ X} := by
        rw [show {x ∈ B | x k = true} = ({X ∈ A | (e k).1 ∈ X}).image enc by
          ext x; simp only [B, mem_filter, mem_image]
          exact ⟨fun ⟨⟨X, hX, he⟩, hx⟩ => ⟨X, ⟨hX, by rw [← he] at hx; simpa [enc] using hx⟩, he⟩,
                 fun ⟨X, ⟨hX, hX'⟩, he⟩ => ⟨⟨X, hX, he⟩, by rw [← he]; simpa [enc] using hX'⟩⟩]
        exact card_image_of_injOn (henc_inj.mono (filter_subset _ _))
      have hsum_k : ∑ x : Fin n → Bool, (if x k = true then P x else 0) = (#{x ∈ B | x k = true} : ℝ) / (#B : ℝ) := by
        simp_rw [show ∀ x : Fin n → Bool, (if x k = true then P x else 0) = if x ∈ {y ∈ B | y k = true} then (1 : ℝ) / (#B : ℝ) else 0
          from fun x => by simp only [P, mem_filter]; split_ifs <;> simp_all]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one_div]
      rw [hsum_k, hcnt, hcardB, div_le_iff₀ (by rw [← hcardB]; exact hBpos)]; linarith
    obtain ⟨Q, hQ0, hQ1, hQsupp, _, hmain⟩ := master_coupling_induction (Ineq2ST_of_box hcert) n P hP0 hP1 hmarg
    let P_ind := orDist fun a b => P a * P b
    let R_ex5 := orDist fun a b => (∑ u, Q u a * Q u b) / ((2 ^ n : ℕ) : ℝ)
    have hPind0 := orDist_nonneg (fun a b => mul_nonneg (hP0 a) (hP0 b))
    have hPind1 := orDist_sum (J := fun a b => P a * P b) (by simp_rw [← mul_sum, hP1, mul_one, hP1])
    have hPind_supp := orDist_supp hB_or (J := fun a b => P a * P b) fun a b hab => by
      rcases hab with ha | hb <;> simp [P, *]
    have hRex50 := orDist_nonneg (J := fun a b => (∑ u, Q u a * Q u b) / ((2 ^ n : ℕ) : ℝ))
      (fun _ _ => div_nonneg (sum_nonneg fun u _ => mul_nonneg (hQ0 u _) (hQ0 u _)) (by positivity))
    have hRex51 := orDist_sum (J := fun a b => (∑ u, Q u a * Q u b) / ((2 ^ n : ℕ) : ℝ)) (by
      simp_rw [← sum_div]
      have h1 : ∀ u, ∑ a, ∑ b, Q u a * Q u b = 1 := fun u => by simp_rw [← mul_sum, hQ1 u, mul_one, hQ1 u]
      have h2p : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      rw [show ∑ a, ∑ b, ∑ u, Q u a * Q u b = ∑ u, ∑ a, ∑ b, Q u a * Q u b from
        (sum_congr rfl fun _ _ => sum_comm).trans sum_comm]
      simp_rw [h1, sum_const, card_univ, nsmul_eq_mul, mul_one, show (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : ℕ) : ℝ) by simp,
        div_self h2p.ne'])
    have hRex5_supp := orDist_supp hB_or (J := fun a b => (∑ u, Q u a * Q u b) / ((2 ^ n : ℕ) : ℝ)) fun a b hab => by
      have : ∀ u, Q u a * Q u b = 0 := fun u => by
        rcases hab with ha | hb
        · simp [hQsupp u a (by simp [P, ha])]
        · simp [hQsupp u b (by simp [P, hb])]
      simp [this]
    have hHP_eq : H P = log (#B : ℝ) := H_unif B hBne
    have hHP_pos : 0 < H P := by rw [hHP_eq]; apply log_pos; exact_mod_cast (by linarith [hcardB] : 1 < #B)
    have h1 := H_le_log_card B P_ind hPind0 hPind1 hPind_supp hBne
    have h2 := H_le_log_card B R_ex5 hRex50 hRex51 hRex5_supp hBne
    rw [← hHP_eq] at h1 h2
    have hratio : (1 : ℝ) < 2 * (40501 / 50000 : ℝ) * (1 - 38273 / 100000 : ℝ) := by norm_num
    change _ ≤ (17 / 20 : ℝ) * H P_ind + (3 / 20 : ℝ) * H R_ex5 at hmain
    have hlow : H P < (2 * (40501 / 50000 : ℝ) * (1 - 38273 / 100000 : ℝ)) * H P := by
      simpa using mul_lt_mul_of_pos_right hratio hHP_pos
    linarith only [hmain, h1, h2, hlow]
  exact lt_of_lt_of_le (by norm_num : (0.38272 : ℝ) < 38273 / 100000) (le_csSup hBdd hmem)

end C6aProof


theorem Conjectures.OptimizationConstants.UnionClosedLowerThreshold : (by
  classical
  exact
    let C := sSup {a : ℝ | ∀ F : Finset (Finset ℕ),
      F ≠ {∅} → (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
      ∃ i : ℕ, a * (F.card : ℝ) ≤ ((F.filter (fun Y => i ∈ Y)).card : ℝ)}
    0.38272 < C) := by
  exact C6aProof.main_from_cert C6aProof.cert_ok
