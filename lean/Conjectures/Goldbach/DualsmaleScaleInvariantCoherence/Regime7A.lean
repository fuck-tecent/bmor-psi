import Mathlib
import Conjectures.Goldbach.DualsmaleScaleInvariantCoherence.Core

namespace DualsmaleCoherenceProof

open scoped BigOperators
open Complex Finset

private lemma elemSymm_two_eq {n : ℕ} (δ : Fin n → ℂ) (hsum : ∑ j : Fin n, δ j = 0) :
    elemSymm 2 δ = -(1 / 2 : ℂ) * ∑ j : Fin n, δ j ^ 2 := by
  have hgen : ∀ s : Finset (Fin n),
      (∑ x ∈ s, δ x) ^ 2 =
        ∑ x ∈ s, δ x ^ 2 + 2 * ∑ t ∈ s.powersetCard 2, ∏ x ∈ t, δ x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      have hpc : (∅ : Finset (Fin n)).powersetCard 2 = ∅ := by
        ext t
        simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false,
          not_and]
        intro ht
        subst ht
        simp
      simp [hpc]
    | insert a s ha ih =>
      have hsplit : (insert a s).powersetCard 2 =
          s.powersetCard 2 ∪ s.image (fun b => ({a, b} : Finset (Fin n))) := by
        ext t
        simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨ht_sub, ht_card⟩
          by_cases hat : a ∈ t
          · right
            have hte : (t.erase a).card = 1 := by
              rw [Finset.card_erase_of_mem hat, ht_card]
            rcases Finset.card_eq_one.mp hte with ⟨b, htb⟩
            have hb_mem : b ∈ insert a s := ht_sub (by
              have : b ∈ t.erase a := by rw [htb]; simp
              exact Finset.mem_of_mem_erase this)
            have hba : b ≠ a := by
              intro h
              have : a ∈ t.erase a := by rw [htb, h]; simp
              exact Finset.notMem_erase a t this
            have hb_s : b ∈ s := (Finset.mem_insert.mp hb_mem).resolve_left hba
            refine ⟨b, hb_s, ?_⟩
            ext x
            have hxe : x ∈ t.erase a ↔ x = b := by rw [htb]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hxa : x = a
            · subst hxa; simp [hat]
            · simp [hxa] at hxe ⊢; exact hxe.symm
          · left
            refine ⟨fun x hx => ?_, ht_card⟩
            have hx_ins := ht_sub hx
            rcases Finset.mem_insert.mp hx_ins with rfl | hxs
            · exact (hat hx).elim
            · exact hxs
        · rintro (⟨ht_sub, ht_card⟩ | ⟨b, hbs, rfl⟩)
          · exact ⟨Finset.Subset.trans ht_sub (Finset.subset_insert _ _), ht_card⟩
          · have hab : a ≠ b := fun h => ha (h ▸ hbs)
            refine ⟨?_, Finset.card_pair hab⟩
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton] at hx'
              subst hx'
              exact Finset.mem_insert_of_mem hbs
      have hdisj : Disjoint (s.powersetCard 2) (s.image (fun b => ({a, b} : Finset (Fin n)))) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_powersetCard] at ht1
        rw [Finset.mem_image] at ht2
        rcases ht2 with ⟨b, _, rfl⟩
        exact ha (ht1.1 (Finset.mem_insert_self a {b}))
      have hinj : ∀ b1 ∈ s, ∀ b2 ∈ s, ({a, b1} : Finset (Fin n)) = {a, b2} → b1 = b2 := by
        intro b1 hb1 b2 _ heq
        have hb1_in : b1 ∈ ({a, b2} : Finset (Fin n)) := by
          rw [← heq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b1)
        rcases Finset.mem_insert.mp hb1_in with rfl | hb1_b2
        · exact (ha hb1).elim
        · exact Finset.mem_singleton.mp hb1_b2
      have himg : ∑ t ∈ s.image (fun b => ({a, b} : Finset (Fin n))), ∏ x ∈ t, δ x =
          ∑ b ∈ s, δ a * δ b := by
        rw [Finset.sum_image (fun b1 hb1 b2 hb2 h => hinj b1 hb1 b2 hb2 h)]
        apply Finset.sum_congr rfl
        intro b hb
        have hab : a ≠ b := fun h => ha (h ▸ hb)
        exact Finset.prod_pair hab
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hsplit, Finset.sum_union hdisj, himg,
        ← Finset.mul_sum]
      rw [add_pow_two, ih]
      ring
  have h := hgen Finset.univ
  have h1 : ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ x ∈ t, δ x = elemSymm 2 δ := rfl
  rw [h1] at h
  rw [hsum, zero_pow (by norm_num)] at h
  have h2 : 2 * elemSymm 2 δ = -(∑ j : Fin n, δ j ^ 2) := eq_neg_of_add_eq_zero_right h.symm
  rw [show elemSymm 2 δ = (1 / 2 : ℂ) * (2 * elemSymm 2 δ) by ring, h2]
  ring

private lemma chernoff_7A_tail (n k : ℕ) (hk : k ≤ n / 7) (hn : 169 ≤ n) (r : ℝ)
    (hr_ge : (4 : ℝ) / 5 ≤ r) (hr1 : r ≤ 1) :
    let d : ℕ := n + 1
    ∑ m ∈ Finset.range (k + 1),
        (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m) ≤ 1 := by
  dsimp only
  set d : ℕ := n + 1
  have hkd : k ≤ d := by omega
  have hr0 : 0 ≤ r := by linarith
  have hc := chernoff_bin_sum_le d k hkd r ((1 : ℝ) / 5) hr0 hr1 (by norm_num) (by norm_num)
  have hlin : (1 : ℝ) / 5 * r + Real.sqrt (1 - r ^ 2) ≤ (19 : ℝ) / 25 := by
    have hr_sub : 0 ≤ (19 : ℝ) / 25 - (1 : ℝ) / 5 * r := by linarith
    have hsq : 1 - r ^ 2 ≤ ((19 : ℝ) / 25 - (1 : ℝ) / 5 * r) ^ 2 := by
      have hid : ((19 : ℝ) / 25 - (1 : ℝ) / 5 * r) ^ 2 - (1 - r ^ 2) =
          (r - 4 / 5) * ((26 : ℝ) / 25 * r + 66 / 125) := by ring
      have hpos : 0 ≤ (r - 4 / 5) * ((26 : ℝ) / 25 * r + 66 / 125) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hsqrt := Real.sqrt_le_iff.mpr ⟨hr_sub, hsq⟩
    linarith
  have h5_inv : ((1 : ℝ) / 5)⁻¹ = 5 := by norm_num
  rw [h5_inv] at hc
  have hpow_le : (5 : ℝ) ^ k * ((1 : ℝ) / 5 * r + Real.sqrt (1 - r ^ 2)) ^ d ≤
      (5 : ℝ) ^ k * ((19 : ℝ) / 25) ^ d := by
    gcongr
  have h7 : ((5 : ℝ) ^ k * ((19 : ℝ) / 25) ^ d) ^ 7 ≤ 1 := by
    have hk7 : 7 * k ≤ d := by omega
    have hpow5 : ((5 : ℝ) ^ k) ^ 7 ≤ (5 : ℝ) ^ d := by
      rw [← pow_mul, mul_comm k 7]
      exact pow_le_pow_right₀ (by norm_num) hk7
    calc
      ((5 : ℝ) ^ k * ((19 : ℝ) / 25) ^ d) ^ 7
          = ((5 : ℝ) ^ k) ^ 7 * (((19 : ℝ) / 25) ^ 7) ^ d := by
            rw [mul_pow]
            congr 1
            rw [← pow_mul, ← pow_mul, mul_comm d 7]
      _ ≤ (5 : ℝ) ^ d * (((19 : ℝ) / 25) ^ 7) ^ d := by
            gcongr
      _ = (5 * ((19 : ℝ) / 25) ^ 7) ^ d := by rw [← mul_pow]
      _ ≤ 1 ^ d := pow_le_pow_left₀ (by positivity) (by norm_num) d
      _ = 1 := one_pow d
  have hle1 : (5 : ℝ) ^ k * ((19 : ℝ) / 25) ^ d ≤ 1 := by
    have hpow := h7
    by_contra hlt
    push Not at hlt
    have hgt1 : (1 : ℝ) < ((5 : ℝ) ^ k * ((19 : ℝ) / 25) ^ d) ^ 7 := one_lt_pow₀ hlt (by norm_num)
    linarith
  exact hc.trans (hpow_le.trans hle1)

private lemma k_cube_le_pow (k : ℕ) (hk : 5 ≤ k) :
    (k : ℝ) ^ 3 ≤ 125 * (2 : ℝ) ^ (k - 5) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 0 ≤ ((k : ℝ) - 5) * (k : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hstep : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ 2 * (k : ℝ) ^ 3 := by
      push_cast
      nlinarith
    have hsub : k + 1 - 5 = (k - 5) + 1 := by omega
    rw [hsub, pow_succ]
    calc
      ((k + 1 : ℕ) : ℝ) ^ 3 ≤ 2 * (k : ℝ) ^ 3 := hstep
      _ ≤ 2 * (125 * (2 : ℝ) ^ (k - 5)) := by linarith
      _ = 125 * ((2 : ℝ) ^ (k - 5) * 2) := by ring

private lemma poly_exp_decay_three_fifths (n : ℕ) (hn : 169 ≤ n) :
    ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((3 : ℝ) / 5) ^ (n - 1) ≤ (1 : ℝ) / 10000 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn169 : (169 : ℝ) ≤ n := by exact_mod_cast hn
    have hstep : ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((3 : ℝ) / 5) ≤
        ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [show n + 1 + 1 = n + 2 by omega, hsub, pow_succ']
    calc
      ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((3 / 5 : ℝ) * ((3 : ℝ) / 5) ^ (n - 1))
          = (((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((3 : ℝ) / 5)) * ((3 : ℝ) / 5) ^ (n - 1) := by
            ring
      _ ≤ (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * ((3 : ℝ) / 5) ^ (n - 1) := by
            gcongr
      _ ≤ (1 : ℝ) / 10000 := ih

private lemma tail_7A_case1_le (n : ℕ) (hn : 259 ≤ n) :
    ((n - 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((11 : ℝ) / 20) ^ (n / 7 - 1) ≤ (1 : ℝ) / 2000 := by
  have hbase : ∀ q : ℕ,
      ((259 + 7 * q + 5 : ℕ) : ℝ) * ((259 + 7 * q + 7 : ℕ) : ℝ) * ((11 : ℝ) / 20) ^ (36 + q) ≤
        (1 : ℝ) / 2000 := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      have hstep :
          ((259 + 7 * (q + 1) + 5 : ℕ) : ℝ) * ((259 + 7 * (q + 1) + 7 : ℕ) : ℝ) *
            ((11 : ℝ) / 20) ≤
          ((259 + 7 * q + 5 : ℕ) : ℝ) * ((259 + 7 * q + 7 : ℕ) : ℝ) := by
        push_cast
        nlinarith
      calc
        ((259 + 7 * (q + 1) + 5 : ℕ) : ℝ) * ((259 + 7 * (q + 1) + 7 : ℕ) : ℝ) *
            ((11 : ℝ) / 20) ^ (36 + (q + 1))
            = (((259 + 7 * (q + 1) + 5 : ℕ) : ℝ) * ((259 + 7 * (q + 1) + 7 : ℕ) : ℝ) *
                ((11 : ℝ) / 20)) * ((11 : ℝ) / 20) ^ (36 + q) := by
              rw [show 36 + (q + 1) = (36 + q) + 1 by omega, pow_succ']
              ring
        _ ≤ ((259 + 7 * q + 5 : ℕ) : ℝ) * ((259 + 7 * q + 7 : ℕ) : ℝ) *
              ((11 : ℝ) / 20) ^ (36 + q) := by
              gcongr
        _ ≤ (1 : ℝ) / 2000 := ih
  set q := (n - 259) / 7
  have hq : 259 + 7 * q ≤ n ∧ n ≤ 259 + 7 * q + 6 := by omega
  have hdiv : 36 + q ≤ n / 7 - 1 := by omega
  have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 11 / 20) (by norm_num) hdiv
  have h1 : ((n - 1 : ℕ) : ℝ) ≤ ((259 + 7 * q + 5 : ℕ) : ℝ) := by
    exact_mod_cast (show n - 1 ≤ 259 + 7 * q + 5 by omega)
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((259 + 7 * q + 7 : ℕ) : ℝ) := by
    exact_mod_cast (show n + 1 ≤ 259 + 7 * q + 7 by omega)
  calc
    ((n - 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((11 : ℝ) / 20) ^ (n / 7 - 1)
        ≤ ((259 + 7 * q + 5 : ℕ) : ℝ) * ((259 + 7 * q + 7 : ℕ) : ℝ) *
            ((11 : ℝ) / 20) ^ (36 + q) := by gcongr
    _ ≤ (1 : ℝ) / 2000 := hbase q

private lemma tail_7A_case2_le (n : ℕ) (hn : 169 ≤ n) :
    ((n - 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((9 : ℝ) / 20) ^ (n / 7 - 1) ≤ (1 : ℝ) / 2000 := by
  have hbase : ∀ q : ℕ,
      ((169 + 7 * q + 5 : ℕ) : ℝ) * ((169 + 7 * q + 7 : ℕ) : ℝ) * ((9 : ℝ) / 20) ^ (23 + q) ≤
        (1 : ℝ) / 2000 := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      have hstep :
          ((169 + 7 * (q + 1) + 5 : ℕ) : ℝ) * ((169 + 7 * (q + 1) + 7 : ℕ) : ℝ) *
            ((9 : ℝ) / 20) ≤
          ((169 + 7 * q + 5 : ℕ) : ℝ) * ((169 + 7 * q + 7 : ℕ) : ℝ) := by
        push_cast
        nlinarith
      calc
        ((169 + 7 * (q + 1) + 5 : ℕ) : ℝ) * ((169 + 7 * (q + 1) + 7 : ℕ) : ℝ) *
            ((9 : ℝ) / 20) ^ (23 + (q + 1))
            = (((169 + 7 * (q + 1) + 5 : ℕ) : ℝ) * ((169 + 7 * (q + 1) + 7 : ℕ) : ℝ) *
                ((9 : ℝ) / 20)) * ((9 : ℝ) / 20) ^ (23 + q) := by
              rw [show 23 + (q + 1) = (23 + q) + 1 by omega, pow_succ']
              ring
        _ ≤ ((169 + 7 * q + 5 : ℕ) : ℝ) * ((169 + 7 * q + 7 : ℕ) : ℝ) *
              ((9 : ℝ) / 20) ^ (23 + q) := by
              gcongr
        _ ≤ (1 : ℝ) / 2000 := ih
  set q := (n - 169) / 7
  have hq : 169 + 7 * q ≤ n ∧ n ≤ 169 + 7 * q + 6 := by omega
  have hdiv : 23 + q ≤ n / 7 - 1 := by omega
  have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 9 / 20) (by norm_num) hdiv
  have h1 : ((n - 1 : ℕ) : ℝ) ≤ ((169 + 7 * q + 5 : ℕ) : ℝ) := by
    exact_mod_cast (show n - 1 ≤ 169 + 7 * q + 5 by omega)
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((169 + 7 * q + 7 : ℕ) : ℝ) := by
    exact_mod_cast (show n + 1 ≤ 169 + 7 * q + 7 by omega)
  calc
    ((n - 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((9 : ℝ) / 20) ^ (n / 7 - 1)
        ≤ ((169 + 7 * q + 5 : ℕ) : ℝ) * ((169 + 7 * q + 7 : ℕ) : ℝ) *
            ((9 : ℝ) / 20) ^ (23 + q) := by gcongr
    _ ≤ (1 : ℝ) / 2000 := hbase q

private lemma one_sided_variance_le {n : ℕ} (hn : 1 ≤ n) (h : Fin n → ℝ)
    (hsum : ∑ j : Fin n, h j = 0) (A : ℝ) (_hA : 0 ≤ A) (hle : ∀ j : Fin n, h j ≤ A) :
    (∑ j : Fin n, h j ^ 2) / (n : ℝ) ≤ 2 * (n : ℝ) * A ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd_nonneg : ∀ j : Fin n, 0 ≤ A - h j := fun j => sub_nonneg.mpr (hle j)
  have hd_sum : ∑ j : Fin n, (A - h j) = (n : ℝ) * A := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum, sub_zero]
  have hd_le : ∀ j : Fin n, A - h j ≤ (n : ℝ) * A := fun j => by
    calc
      A - h j ≤ ∑ i : Fin n, (A - h i) :=
        Finset.single_le_sum (fun i _ => hd_nonneg i) (Finset.mem_univ j)
      _ = (n : ℝ) * A := hd_sum
  have hd_sq : ∑ j : Fin n, (A - h j) ^ 2 ≤ ((n : ℝ) * A) ^ 2 := by
    calc
      ∑ j : Fin n, (A - h j) ^ 2 ≤ ∑ j : Fin n, ((n : ℝ) * A) * (A - h j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hd_le j) (hd_nonneg j)
      _ = ((n : ℝ) * A) * ∑ j : Fin n, (A - h j) := by rw [← Finset.mul_sum]
      _ = ((n : ℝ) * A) ^ 2 := by rw [hd_sum, sq]
  have h_id : ∑ j : Fin n, h j ^ 2 = ∑ j : Fin n, (A - h j) ^ 2 - (n : ℝ) * A ^ 2 := by
    have hpt : ∀ j : Fin n, h j ^ 2 = (A - h j) ^ 2 - A ^ 2 + 2 * A * h j := fun j => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum]
    ring
  have hsum_le : ∑ j : Fin n, h j ^ 2 ≤ 2 * (n : ℝ) ^ 2 * A ^ 2 := by
    rw [h_id]
    nlinarith [sq_nonneg ((n : ℝ) * A)]
  calc
    (∑ j : Fin n, h j ^ 2) / (n : ℝ) ≤ (2 * (n : ℝ) ^ 2 * A ^ 2) / (n : ℝ) :=
      div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ = 2 * (n : ℝ) * A ^ 2 := by field_simp

private lemma regime_7A_piece1 {n : ℕ} (hn : 169 ≤ n) (u : ℂ) (τ : ℝ) (hτ_pos : 0 < τ)
    (hr_inv : ‖u‖⁻¹ ≤ (5 : ℝ) / 4) (h1u_35 : ‖1 - u‖ ≤ (3 : ℝ) / 5)
    (h1u_τ : ‖1 - u‖ ^ 2 ≤ (n : ℝ) * τ ^ 2) :
    ‖-(1 - u) ^ (n + 1) / u‖ ≤ (1 : ℝ) / 400 * (τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))) := by
  set d : ℕ := n + 1
  set r : ℝ := ‖u‖
  set budget : ℝ := τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))
  have hm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hbudget_pos : 0 < budget := by positivity
  have hd_sub : d = 2 + (n - 1) := by omega
  rw [norm_div, norm_neg, norm_pow]
  have hpow1u : ‖1 - u‖ ^ d ≤ ((n : ℝ) * τ ^ 2) * ((3 : ℝ) / 5) ^ (n - 1) := by
    rw [hd_sub, pow_add]
    exact mul_le_mul h1u_τ (pow_le_pow_left₀ (norm_nonneg _) h1u_35 (n - 1))
      (pow_nonneg (norm_nonneg _) (n - 1)) (by positivity)
  have hpoly := poly_exp_decay_three_fifths n hn
  have hn_le_d : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : n ≤ d)
  have hm1_le_d : ((n - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ d)
  have hprod_le : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((3 : ℝ) / 5) ^ (n - 1) ≤ (1 : ℝ) / 10000 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hn_le_d hm1_le_d (by positivity) (by positivity))
      (by positivity)).trans hpoly
  calc
    ‖1 - u‖ ^ d / r = r⁻¹ * ‖1 - u‖ ^ d := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ (5 / 4 : ℝ) * (((n : ℝ) * τ ^ 2) * ((3 : ℝ) / 5) ^ (n - 1)) := by
        exact mul_le_mul hr_inv hpow1u (by positivity) (by norm_num)
    _ = (5 / 2 : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((3 : ℝ) / 5) ^ (n - 1)) * budget := by
        dsimp [budget]
        field_simp [hm1_pos.ne']
        ring
    _ ≤ (5 / 2 : ℝ) * ((1 : ℝ) / 10000) * budget := by gcongr
    _ ≤ (1 : ℝ) / 400 * budget := by
        exact mul_le_mul_of_nonneg_right (by norm_num) hbudget_pos.le

private lemma regime_7A_piece2 {n : ℕ} (hn : 169 ≤ n) (u : ℂ) (δ : Fin n → ℂ)
    (hsum : ∑ j : Fin n, δ j = 0) (hr_ge : (4 : ℝ) / 5 ≤ ‖u‖) (hr1 : ‖u‖ ≤ 1)
    (h1u_35 : ‖1 - u‖ ≤ (3 : ℝ) / 5) (hr_inv : ‖u‖⁻¹ ≤ (5 : ℝ) / 4)
    (τ : ℝ) (hτ_pos : 0 < τ)
    (hS : ∑ j : Fin n, ‖δ j‖ ^ 2 = (n : ℝ) * τ ^ 2 * ‖u‖ ^ 2) :
    ‖elemSymm 2 δ * (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
        ∑ m ∈ Finset.range 3, (Nat.choose (n + 1) m : ℂ) * u ^ m * (1 - u) ^ (n + 1 - m)) / u‖ ≤
      (1 : ℝ) / 400 * (τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))) := by
  set d : ℕ := n + 1
  set r : ℝ := ‖u‖
  set budget : ℝ := τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hr_pos : 0 < r := by linarith
  have hbudget_pos : 0 < budget := by positivity
  have he2 := elemSymm_two_eq δ hsum
  have he2_norm : ‖elemSymm 2 δ‖ ≤ (1 / 2 : ℝ) * ((n : ℝ) * τ ^ 2 * r ^ 2) := by
    rw [he2, norm_mul]
    have hhalf : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      ‖∑ j : Fin n, δ j ^ 2‖ ≤ ∑ j : Fin n, ‖δ j ^ 2‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖δ j‖ ^ 2 := by simp_rw [norm_pow]
      _ = (n : ℝ) * τ ^ 2 * r ^ 2 := hS
  have hch2_eq : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
    have h2 : Nat.choose n 2 * 2 = n * (n - 1) := by
      have := choose_step_eq n 2 (by norm_num) (by omega)
      have hsub2 : n - 2 + 1 = n - 1 := by omega
      rw [Nat.choose_one_right, hsub2] at this
      exact this
    have h2r : (Nat.choose n 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hsum3 :
      ‖∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖ ≤
        (3 : ℝ) * (d : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ (n - 1) := by
    calc
      ‖∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖
          ≤ ∑ m ∈ Finset.range 3, ‖(Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range 3, (Nat.choose d m : ℝ) * 1 ^ m * ((3 : ℝ) / 5) ^ (d - m) := by
            gcongr with m _
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr1 m)
              (Nat.cast_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) h1u_35 _)
              (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ ≤ ∑ m ∈ Finset.range 3, ((d : ℝ) * (d : ℝ)) * ((3 : ℝ) / 5) ^ (n - 1) := by
            apply Finset.sum_le_sum
            intro m hm
            rw [Finset.mem_range] at hm
            have hdm_ge : n - 1 ≤ d - m := by omega
            have hpow35 : ((3 : ℝ) / 5) ^ (d - m) ≤ ((3 : ℝ) / 5) ^ (n - 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hdm_ge
            have hcm : (Nat.choose d m : ℝ) ≤ (d : ℝ) * (d : ℝ) := by
              rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
              · simp; exact_mod_cast Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
              · simp; exact_mod_cast (by nlinarith : d ≤ d * d)
              · have hc := choose_le_pow_div_factorial d 2
                have h2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
                rw [h2] at hc
                linarith [sq_nonneg (d : ℝ), show (d : ℝ) ^ 2 / 2 ≤ (d : ℝ) * (d : ℝ) by nlinarith]
            rw [one_pow, mul_one]
            exact mul_le_mul hcm hpow35 (by positivity) (by positivity)
      _ = (3 : ℝ) * (d : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ (n - 1) := by
            simp
            ring
  have hpoly : (d : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ (n - 1) ≤ (1 : ℝ) / 10000 :=
    poly_exp_decay_three_fifths n hn
  rw [norm_div, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, norm_pow]
  have hch2_pos : 0 < (Nat.choose n 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have hpref_eq :
      ((1 / 2 : ℝ) * ((n : ℝ) * τ ^ 2 * r ^ 2)) * ((Nat.choose n 2 : ℝ) * r ^ 2)⁻¹ / r =
        r⁻¹ * (2 * budget) := by
    rw [hch2_eq]
    dsimp [budget]
    field_simp [hn_pos.ne', hm1_pos.ne', hr_pos.ne']
  calc
    ‖elemSymm 2 δ‖ *
        (((Nat.choose n 2 : ℝ) * r ^ 2)⁻¹ *
          ‖∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖) / r
        ≤ ((1 / 2 : ℝ) * ((n : ℝ) * τ ^ 2 * r ^ 2)) *
            (((Nat.choose n 2 : ℝ) * r ^ 2)⁻¹ *
              ((3 : ℝ) * (d : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ (n - 1))) / r := by
            gcongr
    _ = (r⁻¹ * (2 * budget)) * ((3 : ℝ) * ((d : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ (n - 1))) := by
          rw [← hpref_eq]
          ring
    _ ≤ ((5 : ℝ) / 4 * (2 * budget)) * ((3 : ℝ) * ((1 : ℝ) / 10000)) := by
          gcongr
    _ ≤ (1 : ℝ) / 400 * budget := by
          have : ((5 : ℝ) / 4 * (2 * budget)) * ((3 : ℝ) * ((1 : ℝ) / 10000)) =
              (30 : ℝ) / 40000 * budget := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by norm_num) hbudget_pos.le

private lemma regime_7A_front_small {n : ℕ} (hn : 169 ≤ n) (u : ℂ) (δ : Fin n → ℂ)
    (hsum : ∑ j : Fin n, δ j = 0) (hu0 : u ≠ 0)
    (hr_ge : (4 : ℝ) / 5 ≤ ‖u‖) (hr1 : ‖u‖ ≤ 1) (hr_inv : ‖u‖⁻¹ ≤ (5 : ℝ) / 4)
    (h1u_sq : ‖1 - u‖ ^ 2 ≤ 1 - ‖u‖ ^ 2)
    (τ : ℝ) (hS : ∑ j : Fin n, ‖δ j‖ ^ 2 = (n : ℝ) * τ ^ 2 * ‖u‖ ^ 2) :
    ∀ k ∈ Finset.Icc 3 (n / 7),
      ‖(-1 : ℂ) ^ k * elemSymm k δ * (((n + 1 : ℕ) : ℂ) * J n k u)‖ ≤
        2 * ((5 : ℝ) / 4) ^ (k + 1) *
          (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ) := by
  set d : ℕ := n + 1
  set r : ℝ := ‖u‖
  have hn1 : 1 ≤ n := by omega
  have hr_pos : 0 < r := by linarith
  have hS' : ∑ j : Fin n, ‖δ j‖ ^ 2 = (n : ℝ) * τ ^ 2 * r ^ 2 := hS
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk1' : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hk_le_k1 : k ≤ n / 7 := hk.2
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hJ_eq : (((d : ℕ) : ℂ) * J n k u) = (u * (((d : ℕ) : ℂ) * J n k u)) / u := by
    field_simp [hu0]
  rw [hJ_eq, norm_div, part1_identity n k u hn1 hk1' hkn hu0, norm_mul, norm_inv,
    norm_mul, Complex.norm_natCast, norm_pow]
  have hek := norm_elemSymm_le hk1' hkn δ hsum
  rw [hS'] at hek
  have hS_factor :
      Real.sqrt (Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ)) / r =
        Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) := by
    have h1 : Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ) =
        (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) * r ^ 2 := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hr_pos.le]
    field_simp [hr_pos.ne']
  have htail_1 :
      ‖1 - ∑ m ∈ Finset.range (k + 1),
          (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖ ≤ 2 := by
    calc
      ‖1 - ∑ m ∈ Finset.range (k + 1),
          (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖
          ≤ ‖(1 : ℂ)‖ + ‖∑ m ∈ Finset.range (k + 1),
              (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖ := norm_sub_le _ _
      _ ≤ 1 + ∑ m ∈ Finset.range (k + 1),
              ‖(Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖ := by
            rw [norm_one]
            gcongr
            exact norm_sum_le _ _
      _ ≤ 1 + ∑ m ∈ Finset.range (k + 1),
              (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m) := by
            gcongr with m _
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
            have h1u_le : ‖1 - u‖ ≤ Real.sqrt (1 - r ^ 2) := Real.le_sqrt_of_sq_le h1u_sq
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1u_le _)
              (by positivity)
      _ ≤ 1 + 1 := by linarith [chernoff_7A_tail n k hk_le_k1 hn r hr_ge hr1]
      _ = 2 := by norm_num
  have hratio_k :
      ‖elemSymm k δ‖ * (((Nat.choose n k : ℝ) * r ^ k)⁻¹ * 2) / r ≤
        2 * r⁻¹ ^ (k + 1) * (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
          (Nat.choose n k : ℝ) := by
    have hch_pos : (0 : ℝ) < Nat.choose n k := by exact_mod_cast Nat.choose_pos hkn
    calc
      ‖elemSymm k δ‖ * (((Nat.choose n k : ℝ) * r ^ k)⁻¹ * 2) / r
          ≤ (Real.sqrt (Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ))) ^ k *
              (((Nat.choose n k : ℝ) * r ^ k)⁻¹ * 2) / r := by gcongr
      _ = 2 * r⁻¹ * (Real.sqrt (Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ)) / r) ^ k /
            (Nat.choose n k : ℝ) := by
            rw [div_pow]
            field_simp [hr_pos.ne', hch_pos.ne']
      _ = 2 * r⁻¹ * (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
            (Nat.choose n k : ℝ) := by rw [hS_factor]
      _ ≤ 2 * r⁻¹ ^ (k + 1) * (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
            (Nat.choose n k : ℝ) := by
            have h1r : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr1
            have hr_pow1 : r⁻¹ ≤ r⁻¹ ^ (k + 1) := by
              calc
                r⁻¹ = r⁻¹ ^ 1 := (pow_one _).symm
                _ ≤ r⁻¹ ^ (k + 1) := pow_le_pow_right₀ h1r (by omega)
            gcongr
  rw [← mul_div_assoc]
  calc
    ‖elemSymm k δ‖ *
        (((Nat.choose n k : ℝ) * r ^ k)⁻¹ *
          ‖1 - ∑ m ∈ Finset.range (k + 1),
            (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖) / r
        ≤ ‖elemSymm k δ‖ * (((Nat.choose n k : ℝ) * r ^ k)⁻¹ * 2) / r := by gcongr
    _ ≤ 2 * r⁻¹ ^ (k + 1) * (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
          (Nat.choose n k : ℝ) := hratio_k
    _ ≤ 2 * ((5 : ℝ) / 4) ^ (k + 1) *
          (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ) := by
          gcongr

private lemma regime_7A_k3 {n : ℕ} (hn : 169 ≤ n) (u : ℂ) (δ : Fin n → ℂ)
    (τ : ℝ) (hτ_pos : 0 < τ)
    (hparam : (259 ≤ n ∧ τ ^ 2 ≤ (15 : ℝ) / 985) ∨ (169 ≤ n ∧ τ ^ 2 ≤ (1 : ℝ) / 99))
    (hfront_small_bound : ∀ k ∈ Finset.Icc 3 (n / 7),
      ‖(-1 : ℂ) ^ k * elemSymm k δ * (((n + 1 : ℕ) : ℂ) * J n k u)‖ ≤
        2 * ((5 : ℝ) / 4) ^ (k + 1) *
          (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ)) :
    ‖(-1 : ℂ) ^ 3 * elemSymm 3 δ * (((n + 1 : ℕ) : ℂ) * J n 3 u)‖ ≤
      (45 : ℝ) / 100 * (τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have he_exp : Real.exp 1 ≤ (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
  set k1 : ℕ := n / 7
  have hk1_ge : 24 ≤ k1 := by omega
  set budget : ℝ := τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))
  have hbudget_pos : 0 < budget := by positivity
  have h3mem : (3 : ℕ) ∈ Finset.Icc 3 k1 := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hraw := hfront_small_bound 3 h3mem
  have hch3_eq : (Nat.choose n 3 : ℝ) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 6 := by
    have hstep3 := choose_step_eq n 3 (by norm_num) (by omega)
    have hsub3 : n - 3 + 1 = n - 2 := by omega
    rw [hsub3] at hstep3
    have hstep2 := choose_step_eq n 2 (by norm_num) (by omega)
    have hsub2 : n - 2 + 1 = n - 1 := by omega
    rw [Nat.choose_one_right, hsub2] at hstep2
    have h6 : Nat.choose n 3 * 6 = n * (n - 1) * (n - 2) := by
      calc
        Nat.choose n 3 * 6 = (Nat.choose n 3 * 3) * 2 := by ring
        _ = (Nat.choose n 2 * (n - 2)) * 2 := by rw [hstep3]
        _ = (Nat.choose n 2 * 2) * (n - 2) := by ring
        _ = n * (n - 1) * (n - 2) := by rw [hstep2]
    have h6r : (Nat.choose n 3 : ℝ) * 6 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast h6
    linarith
  have h3_alg :
      2 * ((5 : ℝ) / 4) ^ 4 * (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / 3)) ^ 3 /
        (Nat.choose n 3 : ℝ) =
      (24 * ((5 : ℝ) / 4) ^ 4 * (Real.exp 1 / 3) * Real.sqrt (Real.exp 1 / 3) *
        τ * Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ)) * budget := by
    have hsq3 : (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / 3)) ^ 3 =
        (Real.exp 1 / 3 * Real.sqrt (Real.exp 1 / 3)) * ((n : ℝ) * Real.sqrt (n : ℝ)) *
          (τ ^ 2 * τ) := by
      have h1 : Real.exp 1 * (n : ℝ) * τ ^ 2 / 3 =
          (Real.exp 1 / 3) * (n : ℝ) * τ ^ 2 := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hτ_pos.le]
      have hpow3 : ∀ x : ℝ, 0 ≤ x → (Real.sqrt x) ^ 3 = x * Real.sqrt x := by
        intro x hx
        rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_one, Real.sq_sqrt hx]
      rw [mul_pow, mul_pow, hpow3 _ (by positivity), hpow3 _ hn_pos.le]
      ring
    have hm2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 2 by omega)
    rw [hsq3, hch3_eq]
    dsimp [budget]
    field_simp [hn_pos.ne', hm1_pos.ne', hm2_pos.ne', hτ_pos.ne']
    ring
  have hcoeff_le :
      24 * ((5 : ℝ) / 4) ^ 4 * (Real.exp 1 / 3) * Real.sqrt (Real.exp 1 / 3) *
        τ * Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ) ≤ (45 : ℝ) / 100 := by
    have hsqrt_e3 : Real.sqrt (Real.exp 1 / 3) ≤ 1 := by
      apply Real.sqrt_le_one.mpr
      linarith
    have hsq_n : ∀ m₀ : ℕ, 169 ≤ m₀ → m₀ ≤ n →
        Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ) ≤ Real.sqrt (m₀ : ℝ) / ((m₀ - 2 : ℕ) : ℝ) := by
      intro m₀ hm₀ hmn
      have hm₀_pos : (0 : ℝ) < m₀ := by positivity
      have hm₀2_pos : (0 : ℝ) < ((m₀ - 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < m₀ - 2 by omega)
      have hm2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n - 2 by omega)
      have hsq : (Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ)) ^ 2 ≤
          (Real.sqrt (m₀ : ℝ) / ((m₀ - 2 : ℕ) : ℝ)) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hm₀_pos.le,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hm₀_r : (169 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
        have hmn_r : (m₀ : ℝ) ≤ n := by exact_mod_cast hmn
        have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          have : ((n - 2 : ℕ) : ℝ) + 2 = n := by exact_mod_cast (by omega : n - 2 + 2 = n)
          linarith
        have hm₀2_cast : ((m₀ - 2 : ℕ) : ℝ) = (m₀ : ℝ) - 2 := by
          have : ((m₀ - 2 : ℕ) : ℝ) + 2 = m₀ := by exact_mod_cast (by omega : m₀ - 2 + 2 = m₀)
          linarith
        rw [hn2_cast, hm₀2_cast]
        have hfact : (m₀ : ℝ) * ((n : ℝ) - 2) ^ 2 - (n : ℝ) * ((m₀ : ℝ) - 2) ^ 2 =
            ((n : ℝ) - (m₀ : ℝ)) * ((m₀ : ℝ) * (n : ℝ) - 4) := by ring
        have hpos1 : 0 ≤ (n : ℝ) - (m₀ : ℝ) := by linarith
        have hpos2 : 0 ≤ (m₀ : ℝ) * (n : ℝ) - 4 := by nlinarith
        linarith [mul_nonneg hpos1 hpos2]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    rcases hparam with ⟨hn259, hτ259⟩ | ⟨hn169, hτ169⟩
    · have hτ_le : τ ≤ (124 : ℝ) / 1000 := by
        exact (sq_le_sq₀ hτ_pos.le (by norm_num)).mp (by linarith [hτ259])
      have hsn : Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ) ≤ (161 : ℝ) / 2570 := by
        refine (hsq_n 259 (by norm_num) hn259).trans ?_
        have hsq : (Real.sqrt (259 : ℝ) / ((259 - 2 : ℕ) : ℝ)) ^ 2 ≤ ((161 : ℝ) / 2570) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
      calc
        24 * ((5 : ℝ) / 4) ^ 4 * (Real.exp 1 / 3) * Real.sqrt (Real.exp 1 / 3) *
            τ * Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ)
            = 24 * ((5 : ℝ) / 4) ^ 4 * (Real.exp 1 / 3) * Real.sqrt (Real.exp 1 / 3) *
                τ * (Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ)) := by ring
        _ ≤ 24 * ((5 : ℝ) / 4) ^ 4 * ((272 / 100) / 3) * 1 * (124 / 1000) * (161 / 2570) := by
              gcongr
        _ ≤ (45 : ℝ) / 100 := by norm_num
    · have hτ_le : τ ≤ (101 : ℝ) / 1000 := by
        exact (sq_le_sq₀ hτ_pos.le (by norm_num)).mp (by linarith [hτ169])
      have hsn : Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ) ≤ (13 : ℝ) / 167 := by
        refine (hsq_n 169 (by norm_num) hn169).trans ?_
        have hsq : (Real.sqrt ((169 : ℕ) : ℝ) / ((169 - 2 : ℕ) : ℝ)) ^ 2 ≤ ((13 : ℝ) / 167) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
          norm_num
        exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
      calc
        24 * ((5 : ℝ) / 4) ^ 4 * (Real.exp 1 / 3) * Real.sqrt (Real.exp 1 / 3) *
            τ * Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ)
            = 24 * ((5 : ℝ) / 4) ^ 4 * (Real.exp 1 / 3) * Real.sqrt (Real.exp 1 / 3) *
                τ * (Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ)) := by ring
        _ ≤ 24 * ((5 : ℝ) / 4) ^ 4 * ((272 / 100) / 3) * 1 * (101 / 1000) * (13 / 167) := by
              gcongr
        _ ≤ (45 : ℝ) / 100 := by norm_num
  calc
    ‖(-1 : ℂ) ^ 3 * elemSymm 3 δ * (((n + 1 : ℕ) : ℂ) * J n 3 u)‖
        ≤ 2 * ((5 : ℝ) / 4) ^ 4 * (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / 3)) ^ 3 /
            (Nat.choose n 3 : ℝ) := hraw
    _ = (24 * ((5 : ℝ) / 4) ^ 4 * (Real.exp 1 / 3) * Real.sqrt (Real.exp 1 / 3) *
          τ * Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ)) * budget := h3_alg
    _ ≤ (45 : ℝ) / 100 * budget := by gcongr

private lemma regime_7A_k4 {n : ℕ} (hn : 169 ≤ n) (u : ℂ) (δ : Fin n → ℂ)
    (τ : ℝ) (hτ_pos : 0 < τ) (hτ2 : τ ^ 2 ≤ (15 : ℝ) / 985)
    (hfront_small_bound : ∀ k ∈ Finset.Icc 3 (n / 7),
      ‖(-1 : ℂ) ^ k * elemSymm k δ * (((n + 1 : ℕ) : ℂ) * J n k u)‖ ≤
        2 * ((5 : ℝ) / 4) ^ (k + 1) *
          (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ)) :
    ‖(-1 : ℂ) ^ 4 * elemSymm 4 δ * (((n + 1 : ℕ) : ℂ) * J n 4 u)‖ ≤
      (2 : ℝ) / 100 * (τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have he_exp : Real.exp 1 ≤ (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
  set k1 : ℕ := n / 7
  have hk1_ge : 24 ≤ k1 := by omega
  set budget : ℝ := τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))
  have hbudget_pos : 0 < budget := by positivity
  have h4mem : (4 : ℕ) ∈ Finset.Icc 3 k1 := Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩
  have hraw := hfront_small_bound 4 h4mem
  have hch4_eq : (Nat.choose n 4 : ℝ) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) / 24 := by
    have hstep4 := choose_step_eq n 4 (by norm_num) (by omega)
    have hsub4 : n - 4 + 1 = n - 3 := by omega
    rw [hsub4] at hstep4
    have hstep3 := choose_step_eq n 3 (by norm_num) (by omega)
    have hsub3 : n - 3 + 1 = n - 2 := by omega
    rw [hsub3] at hstep3
    have hstep2 := choose_step_eq n 2 (by norm_num) (by omega)
    have hsub2 : n - 2 + 1 = n - 1 := by omega
    rw [Nat.choose_one_right, hsub2] at hstep2
    have h24 : Nat.choose n 4 * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
      calc
        Nat.choose n 4 * 24 = (Nat.choose n 4 * 4) * 6 := by ring
        _ = (Nat.choose n 3 * (n - 3)) * 6 := by rw [hstep4]
        _ = ((Nat.choose n 3 * 3) * 2) * (n - 3) := by ring
        _ = ((Nat.choose n 2 * (n - 2)) * 2) * (n - 3) := by rw [hstep3]
        _ = (Nat.choose n 2 * 2) * (n - 2) * (n - 3) := by ring
        _ = n * (n - 1) * (n - 2) * (n - 3) := by rw [hstep2]
    have h24r : (Nat.choose n 4 : ℝ) * 24 =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) := by
      exact_mod_cast h24
    linarith
  have hsq4 : (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / 4)) ^ 4 =
      (Real.exp 1 / 4) ^ 2 * (n : ℝ) ^ 2 * τ ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  have hm2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hm3_pos : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 3 by omega)
  have h4_alg :
      2 * ((5 : ℝ) / 4) ^ 5 * (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / 4)) ^ 4 /
        (Nat.choose n 4 : ℝ) =
      (96 * ((5 : ℝ) / 4) ^ 5 * (Real.exp 1 / 4) ^ 2 * τ ^ 2 *
        ((n : ℝ) / (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)))) * budget := by
    rw [hsq4, hch4_eq]
    dsimp [budget]
    field_simp [hn_pos.ne', hm1_pos.ne', hm2_pos.ne', hm3_pos.ne', hτ_pos.ne']
    ring
  have hnd_le : (n : ℝ) / (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) ≤ (169 : ℝ) / (167 * 166) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hn169 : (169 : ℝ) ≤ n := by exact_mod_cast hn
    have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      have : ((n - 2 : ℕ) : ℝ) + 2 = n := by exact_mod_cast (by omega : n - 2 + 2 = n)
      linarith
    have hn3_cast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      have : ((n - 3 : ℕ) : ℝ) + 3 = n := by exact_mod_cast (by omega : n - 3 + 3 = n)
      linarith
    rw [hn2_cast, hn3_cast]
    nlinarith
  calc
    ‖(-1 : ℂ) ^ 4 * elemSymm 4 δ * (((n + 1 : ℕ) : ℂ) * J n 4 u)‖
        ≤ 2 * ((5 : ℝ) / 4) ^ 5 * (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / 4)) ^ 4 /
            (Nat.choose n 4 : ℝ) := hraw
    _ = (96 * ((5 : ℝ) / 4) ^ 5 * (Real.exp 1 / 4) ^ 2 * τ ^ 2 *
          ((n : ℝ) / (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)))) * budget := h4_alg
    _ ≤ (96 * ((5 : ℝ) / 4) ^ 5 * ((272 / 100) / 4) ^ 2 * (15 / 985) *
          (169 / (167 * 166))) * budget := by gcongr
    _ ≤ (2 : ℝ) / 100 * budget := by
          exact mul_le_mul_of_nonneg_right (by norm_num) hbudget_pos.le

private lemma regime_7A_front5 {n : ℕ} (hn : 169 ≤ n) (u : ℂ) (δ : Fin n → ℂ)
    (τ : ℝ) (hτ_pos : 0 < τ) (hτ2 : τ ^ 2 ≤ (15 : ℝ) / 985)
    (hfront_small_bound : ∀ k ∈ Finset.Icc 3 (n / 7),
      ‖(-1 : ℂ) ^ k * elemSymm k δ * (((n + 1 : ℕ) : ℂ) * J n k u)‖ ≤
        2 * ((5 : ℝ) / 4) ^ (k + 1) *
          (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ)) :
    ∑ k ∈ Finset.Icc 5 (n / 7),
        ‖(-1 : ℂ) ^ k * elemSymm k δ * (((n + 1 : ℕ) : ℂ) * J n k u)‖ ≤
      (2 : ℝ) / 100 * (τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have he_exp : Real.exp 1 ≤ (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
  set k1 : ℕ := n / 7
  set budget : ℝ := τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))
  have hbudget_pos : 0 < budget := by positivity
  have hτ_18 : τ ≤ (1 : ℝ) / 8 := by
    have : τ ^ 2 ≤ ((1 : ℝ) / 8) ^ 2 := by linarith
    exact (sq_le_sq₀ hτ_pos.le (by norm_num)).mp this
  have hterm5 : ∀ k ∈ Finset.Icc 5 k1,
      ‖(-1 : ℂ) ^ k * elemSymm k δ * (((n + 1 : ℕ) : ℂ) * J n k u)‖ ≤
        ((1 : ℝ) / 100) * ((5 : ℝ) / 16) ^ (k - 5) * budget := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1' : 1 ≤ k := by omega
    have hk5 : 5 ≤ k := hk.1
    have hkn : k ≤ n := by omega
    have hk_pos : (0 : ℝ) < k := by positivity
    have hraw := hfront_small_bound k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
    have hch_lo : (((6 : ℝ) / 7) * (n : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤ (Nat.choose n k : ℝ) := by
      apply choose_ge_mul_pow_div_factorial n k ((6 : ℝ) / 7) (by norm_num)
      intro i hi
      have hi7 : 7 * i ≤ n := by omega
      have : 6 * (n : ℝ) ≤ 7 * ((n - i : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 6 * n ≤ 7 * (n - i))
      linarith
    have hch_pos : 0 < (((6 : ℝ) / 7) * (n : ℝ)) ^ k / (Nat.factorial k : ℝ) := by positivity
    have hfac := factorial_le_two_mul_half_pow k hk1'
    set qno : ℝ := (5 : ℝ) / 4 * ((7 : ℝ) / 6) * Real.sqrt (Real.exp 1 / 4)
    have hqno_pos : 0 ≤ qno := by positivity
    have hqno_le : qno ≤ (5 : ℝ) / 4 := by
      have hsq : qno ^ 2 ≤ ((5 : ℝ) / 4) ^ 2 := by
        dsimp [qno]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        calc
          ((5 : ℝ) / 4) ^ 2 * ((7 : ℝ) / 6) ^ 2 * (Real.exp 1 / 4)
              ≤ ((5 : ℝ) / 4) ^ 2 * ((7 : ℝ) / 6) ^ 2 * ((272 / 100) / 4) := by gcongr
          _ ≤ ((5 : ℝ) / 4) ^ 2 := by norm_num
      exact (sq_le_sq₀ hqno_pos (by norm_num)).mp hsq
    have hpow_fac :
        2 * ((5 : ℝ) / 4) ^ (k + 1) *
            (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ) ≤
          5 * qno ^ k * (Real.sqrt ((k : ℝ) / (n : ℝ))) ^ k * τ ^ k := by
      have hdiv1 :
          2 * ((5 : ℝ) / 4) ^ (k + 1) *
              (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ) ≤
            2 * ((5 : ℝ) / 4) ^ (k + 1) * (Nat.factorial k : ℝ) *
              (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                (((6 : ℝ) / 7) * (n : ℝ)) ^ k := by
        have h1 :
            2 * ((5 : ℝ) / 4) ^ (k + 1) *
                (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ) ≤
              2 * ((5 : ℝ) / 4) ^ (k + 1) *
                (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                  ((((6 : ℝ) / 7) * (n : ℝ)) ^ k / (Nat.factorial k : ℝ)) := by gcongr
        refine h1.trans_eq ?_
        rw [div_div_eq_mul_div]
        ring
      have hdiv2 :
          2 * ((5 : ℝ) / 4) ^ (k + 1) * (Nat.factorial k : ℝ) *
              (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                (((6 : ℝ) / 7) * (n : ℝ)) ^ k ≤
            5 * (((5 : ℝ) / 4 * ((k : ℝ) / 2) *
              Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) /
                (((6 : ℝ) / 7) * (n : ℝ)))) ^ k := by
        calc
          2 * ((5 : ℝ) / 4) ^ (k + 1) * (Nat.factorial k : ℝ) *
              (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                (((6 : ℝ) / 7) * (n : ℝ)) ^ k
              ≤ 2 * ((5 : ℝ) / 4) ^ (k + 1) * (2 * ((k : ℝ) / 2) ^ k) *
                  (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                    (((6 : ℝ) / 7) * (n : ℝ)) ^ k := by gcongr
          _ = 5 * (((5 : ℝ) / 4 * ((k : ℝ) / 2) *
                Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) /
                  (((6 : ℝ) / 7) * (n : ℝ)))) ^ k := by
                rw [pow_succ']
                simp only [div_pow, mul_pow]
                ring
      have hbase_eq :
          (5 : ℝ) / 4 * ((k : ℝ) / 2) * Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) /
            (((6 : ℝ) / 7) * (n : ℝ)) =
          qno * Real.sqrt ((k : ℝ) / (n : ℝ)) * τ := by
        have hsq :
            ((5 : ℝ) / 4 * ((k : ℝ) / 2) * Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) /
              (((6 : ℝ) / 7) * (n : ℝ))) ^ 2 =
            (qno * Real.sqrt ((k : ℝ) / (n : ℝ)) * τ) ^ 2 := by
          dsimp [qno]
          simp only [div_pow, mul_pow]
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          field_simp [hn_pos.ne', hk_pos.ne']
          norm_num
        exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
      refine hdiv1.trans (hdiv2.trans_eq ?_)
      rw [hbase_eq, mul_pow, mul_pow]
      ring
    have hkn1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
    have hsqrt_kn_le1 : Real.sqrt ((k : ℝ) / (n : ℝ)) ≤ 1 := Real.sqrt_le_one.mpr hkn1
    have hk_split5 : k = 5 + (k - 5) := by omega
    have hk_split2 : k = 2 + (k - 2) := by omega
    have hkm2_split : k - 2 = 3 + (k - 5) := by omega
    have hsqrt_pow5 :
        (Real.sqrt ((k : ℝ) / (n : ℝ))) ^ k ≤
          ((k : ℝ) ^ 3) / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
      have h5_le : (Real.sqrt ((k : ℝ) / (n : ℝ))) ^ k ≤ (Real.sqrt ((k : ℝ) / (n : ℝ))) ^ 5 := by
        have hpow : (Real.sqrt ((k : ℝ) / (n : ℝ))) ^ k =
            (Real.sqrt ((k : ℝ) / (n : ℝ))) ^ 5 * (Real.sqrt ((k : ℝ) / (n : ℝ))) ^ (k - 5) := by
          rw [← pow_add, ← hk_split5]
        rw [hpow]
        exact mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) 5)
          (pow_le_one₀ (Real.sqrt_nonneg _) hsqrt_kn_le1)
      have h5_eq : (Real.sqrt ((k : ℝ) / (n : ℝ))) ^ 5 =
          ((k : ℝ) ^ 2 * Real.sqrt (k : ℝ)) / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
        rw [Real.sqrt_div (by positivity), div_pow]
        have hpow5 : ∀ x : ℝ, 0 ≤ x → (Real.sqrt x) ^ 5 = x ^ 2 * Real.sqrt x := by
          intro x hx
          rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, pow_add, pow_mul, Real.sq_sqrt hx, pow_one]
        rw [hpow5 _ (by positivity), hpow5 _ hn_pos.le]
      have hsqrt_k_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1']⟩
      refine h5_le.trans (h5_eq ▸ ?_)
      have hnum : (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) ≤ (k : ℝ) ^ 3 := by
        calc
          (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) ≤ (k : ℝ) ^ 2 * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_k_le (sq_nonneg _)
          _ = (k : ℝ) ^ 3 := by ring
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have hsqrt_n13 : (13 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (169 : ℝ) ≤ n := by exact_mod_cast hn
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hdn_budget :
        τ ^ 2 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) ≤
          (2 : ℝ) / (169 * 13) * budget := by
      have hn_ge169 : (169 : ℝ) ≤ n := by exact_mod_cast hn
      have hm1_le_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
      calc
        τ ^ 2 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))
            = (2 * ((n - 1 : ℕ) : ℝ) / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) * budget := by
              dsimp [budget]
              field_simp [hm1_pos.ne', hn_pos.ne']
        _ ≤ (2 * (n : ℝ) / ((n : ℝ) ^ 2 * 13)) * budget := by
              gcongr
        _ = (2 / ((n : ℝ) * 13)) * budget := by
              congr 1
              field_simp [hn_pos.ne']
        _ ≤ (2 / (169 * 13)) * budget := by gcongr
    have hqτ : qno ^ k * τ ^ (k - 2) ≤
        ((5 : ℝ) / 4) ^ 5 * ((1 : ℝ) / 8) ^ 3 * ((5 : ℝ) / 32) ^ (k - 5) := by
      have hq5 : qno ^ k ≤ ((5 : ℝ) / 4) ^ k := pow_le_pow_left₀ hqno_pos hqno_le k
      have hτk : τ ^ (k - 2) ≤ ((1 : ℝ) / 8) ^ (k - 2) := pow_le_pow_left₀ hτ_pos.le hτ_18 (k - 2)
      calc
        qno ^ k * τ ^ (k - 2) ≤ ((5 : ℝ) / 4) ^ k * ((1 : ℝ) / 8) ^ (k - 2) :=
          mul_le_mul hq5 hτk (by positivity) (by positivity)
        _ = (((5 : ℝ) / 4) ^ 5 * ((5 : ℝ) / 4) ^ (k - 5)) *
              (((1 : ℝ) / 8) ^ 3 * ((1 : ℝ) / 8) ^ (k - 5)) := by
              rw [← pow_add, ← pow_add, ← hk_split5, ← hkm2_split]
        _ = ((5 : ℝ) / 4) ^ 5 * ((1 : ℝ) / 8) ^ 3 * ((5 : ℝ) / 32) ^ (k - 5) := by
              rw [show ((5 : ℝ) / 32) ^ (k - 5) = ((5 : ℝ) / 4) ^ (k - 5) * ((1 : ℝ) / 8) ^ (k - 5) by
                rw [← mul_pow]; norm_num]
              ring
    have htau_split : τ ^ k = τ ^ 2 * τ ^ (k - 2) := by
      conv_lhs => rw [hk_split2, pow_add]
    have hcube := k_cube_le_pow k hk5
    calc
      ‖(-1 : ℂ) ^ k * elemSymm k δ * (((n + 1 : ℕ) : ℂ) * J n k u)‖
          ≤ 5 * qno ^ k * (Real.sqrt ((k : ℝ) / (n : ℝ))) ^ k * τ ^ k :=
            hraw.trans hpow_fac
      _ ≤ 5 * qno ^ k * (((k : ℝ) ^ 3) / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) * τ ^ k := by
            gcongr
      _ = 5 * (qno ^ k * τ ^ (k - 2)) * (k : ℝ) ^ 3 *
            (τ ^ 2 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) := by
            rw [htau_split]
            ring
      _ ≤ 5 * (((5 : ℝ) / 4) ^ 5 * ((1 : ℝ) / 8) ^ 3 * ((5 : ℝ) / 32) ^ (k - 5)) *
            (125 * (2 : ℝ) ^ (k - 5)) * ((2 : ℝ) / (169 * 13) * budget) := by
            gcongr
      _ = (5 * ((5 : ℝ) / 4) ^ 5 * ((1 : ℝ) / 8) ^ 3 * 125 * (2 / (169 * 13))) *
            ((5 : ℝ) / 16) ^ (k - 5) * budget := by
            have : ((5 : ℝ) / 32) ^ (k - 5) * (2 : ℝ) ^ (k - 5) = ((5 : ℝ) / 16) ^ (k - 5) := by
              rw [← mul_pow]
              norm_num
            calc
              5 * (((5 : ℝ) / 4) ^ 5 * ((1 : ℝ) / 8) ^ 3 * ((5 : ℝ) / 32) ^ (k - 5)) *
                  (125 * (2 : ℝ) ^ (k - 5)) * ((2 : ℝ) / (169 * 13) * budget)
                  = (5 * ((5 : ℝ) / 4) ^ 5 * ((1 : ℝ) / 8) ^ 3 * 125 * (2 / (169 * 13))) *
                      (((5 : ℝ) / 32) ^ (k - 5) * (2 : ℝ) ^ (k - 5)) * budget := by ring
              _ = _ := by rw [this]
      _ ≤ ((1 : ℝ) / 100) * ((5 : ℝ) / 16) ^ (k - 5) * budget := by
            have hnum : 5 * ((5 : ℝ) / 4) ^ 5 * ((1 : ℝ) / 8) ^ 3 * 125 * (2 / (169 * 13)) ≤
                (1 : ℝ) / 100 := by norm_num
            gcongr
  have hgeom5 : ∑ k ∈ Finset.Icc 5 k1, ((5 : ℝ) / 16) ^ (k - 5) ≤ (16 : ℝ) / 11 := by
    have hshift : ∑ k ∈ Finset.Icc 5 k1, ((5 : ℝ) / 16) ^ (k - 5) =
        ∑ j ∈ Finset.Icc 0 (k1 - 5), ((5 : ℝ) / 16) ^ j := by
      refine Finset.sum_bij (fun k _ => k - 5) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k1' hk1' k2' hk2' heq; rw [Finset.mem_Icc] at hk1' hk2'; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; refine ⟨j + 5, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; rfl
    rw [hshift]
    have hg := sum_geom_Icc_le ((5 : ℝ) / 16) (by norm_num) (by norm_num) 0 (k1 - 5)
    refine hg.trans_eq ?_
    norm_num
  calc
    ∑ k ∈ Finset.Icc 5 k1, ‖(-1 : ℂ) ^ k * elemSymm k δ * (((n + 1 : ℕ) : ℂ) * J n k u)‖
        ≤ ∑ k ∈ Finset.Icc 5 k1, ((1 : ℝ) / 100) * ((5 : ℝ) / 16) ^ (k - 5) * budget :=
          Finset.sum_le_sum hterm5
    _ = ((1 : ℝ) / 100 * budget) * ∑ k ∈ Finset.Icc 5 k1, ((5 : ℝ) / 16) ^ (k - 5) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ ≤ ((1 : ℝ) / 100 * budget) * ((16 : ℝ) / 11) := by gcongr
    _ ≤ (2 : ℝ) / 100 * budget := by
          have : (1 : ℝ) / 100 * budget * (16 / 11) = (16 : ℝ) / 1100 * budget := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by norm_num) hbudget_pos.le

private lemma regime_7A_back {n : ℕ} (hn : 169 ≤ n) (u : ℂ) (δ : Fin n → ℂ)
    (hsum : ∑ j : Fin n, δ j = 0) (hu0 : u ≠ 0) (hu_re : ‖u‖ ^ 2 ≤ u.re)
    (hr1 : ‖u‖ ≤ 1) (hr_inv : ‖u‖⁻¹ ≤ (5 : ℝ) / 4)
    (τ : ℝ) (hτ_pos : 0 < τ)
    (hparam : (259 ≤ n ∧ τ ^ 2 ≤ (15 : ℝ) / 985) ∨ (169 ≤ n ∧ τ ^ 2 ≤ (1 : ℝ) / 99))
    (hS : ∑ j : Fin n, ‖δ j‖ ^ 2 = (n : ℝ) * τ ^ 2 * ‖u‖ ^ 2) :
    ∑ k ∈ Finset.Icc (n / 7 + 1) n,
        ‖(-1 : ℂ) ^ k * elemSymm k δ * (((n + 1 : ℕ) : ℂ) * J n k u)‖ ≤
      (12 : ℝ) / 100 * (τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))) := by
  have hn1 : 1 ≤ n := by omega
  have hm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have he_exp : Real.exp 1 ≤ (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
  set r : ℝ := ‖u‖
  set d : ℕ := n + 1
  set k1 : ℕ := n / 7
  set budget : ℝ := τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))
  have hS' : ∑ j : Fin n, ‖δ j‖ ^ 2 = (n : ℝ) * τ ^ 2 * r ^ 2 := hS
  have hk1_split : ∀ (q : ℝ), (0 ≤ q) → (q < 1) →
      (∀ k ∈ Finset.Icc (k1 + 1) n, Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 * r ^ 2 / (k : ℝ)) ≤ q) →
      (∑ k ∈ Finset.Icc (k1 + 1) n,
          ‖(-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖) ≤
        5 * ((n - 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (7 * Real.exp 1) *
          (q ^ (n / 7 - 1) / (1 - q)) * budget := by
    intro q hq0 hq1 hq_bound
    have hterm_k : ∀ k ∈ Finset.Icc (k1 + 1) n,
        ‖(-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ ≤
          (5 / 2 : ℝ) * (d : ℝ) * (7 * Real.exp 1 * τ ^ 2) * q ^ (k - 2) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1' : 1 ≤ k := by omega
      have hkn : k ≤ n := hk.2
      have hk_pos : (0 : ℝ) < k := by positivity
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hJ_eq : (((d : ℕ) : ℂ) * J n k u) = (u * (((d : ℕ) : ℂ) * J n k u)) / u := by
        field_simp [hu0]
      rw [hJ_eq, norm_div]
      have hek := norm_elemSymm_le hk1' hkn δ hsum
      rw [hS'] at hek
      have hbase_q := hq_bound k (Finset.mem_Icc.mpr hk)
      have hbase_sq : (Real.sqrt (Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ))) ^ 2 ≤
          7 * Real.exp 1 * τ ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have hk_ge : (n : ℝ) / 7 ≤ (k : ℝ) := by
          have : (n : ℝ) ≤ 7 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 7 * k)
          linarith
        have hnk : (n : ℝ) / (k : ℝ) ≤ 7 := (div_le_iff₀ hk_pos).mpr (by linarith)
        have hr2_1 : r ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
        calc
          Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ)
              = Real.exp 1 * ((n : ℝ) / (k : ℝ)) * τ ^ 2 * r ^ 2 := by ring
          _ ≤ Real.exp 1 * 7 * τ ^ 2 * 1 := by gcongr
          _ = 7 * Real.exp 1 * τ ^ 2 := by ring
      have hek_bound : ‖elemSymm k δ‖ ≤ (7 * Real.exp 1 * τ ^ 2) * q ^ (k - 2) := by
        have hk_eq : k = 2 + (k - 2) := by omega
        have hbase_q' : Real.sqrt (Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ)) ≤ q := by
          simpa [mul_assoc] using hbase_q
        calc
          ‖elemSymm k δ‖ ≤ (Real.sqrt (Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ))) ^ k := hek
          _ = (Real.sqrt (Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ))) ^ 2 *
                (Real.sqrt (Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ))) ^ (k - 2) := by
                rw [← pow_add, ← hk_eq]
          _ ≤ (7 * Real.exp 1 * τ ^ 2) * q ^ (k - 2) :=
                mul_le_mul hbase_sq (pow_le_pow_left₀ (Real.sqrt_nonneg _) hbase_q' (k - 2))
                  (by positivity) (by positivity)
      have hibp := part2_ibp_bound n k u hn1 hk1' hkn hu_re
      have hden : (1 : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ n - k + 1 by omega)
      have hibp2 : ‖u * (((d : ℕ) : ℂ) * J n k u)‖ / r ≤ (5 / 2 : ℝ) * (d : ℝ) := by
        have h1 : ‖u * (((d : ℕ) : ℂ) * J n k u)‖ ≤ 2 * (d : ℝ) :=
          hibp.trans (div_le_self (by positivity) hden)
        calc
          ‖u * (((d : ℕ) : ℂ) * J n k u)‖ / r = r⁻¹ * ‖u * (((d : ℕ) : ℂ) * J n k u)‖ := by
            rw [div_eq_mul_inv, mul_comm]
          _ ≤ (5 / 4 : ℝ) * (2 * (d : ℝ)) := by gcongr
          _ = (5 / 2 : ℝ) * (d : ℝ) := by ring
      calc
        ‖elemSymm k δ‖ * (‖u * (((d : ℕ) : ℂ) * J n k u)‖ / r)
            ≤ ((7 * Real.exp 1 * τ ^ 2) * q ^ (k - 2)) * ((5 / 2 : ℝ) * (d : ℝ)) :=
              mul_le_mul hek_bound hibp2 (by positivity) (by positivity)
        _ = (5 / 2 : ℝ) * (d : ℝ) * (7 * Real.exp 1 * τ ^ 2) * q ^ (k - 2) := by ring
    have hshift : ∑ k ∈ Finset.Icc (k1 + 1) n, q ^ (k - 2) ≤ q ^ (n / 7 - 1) / (1 - q) := by
      have hbij : ∑ k ∈ Finset.Icc (k1 + 1) n, q ^ (k - 2) =
          ∑ j ∈ Finset.Icc (k1 - 1) (n - 2), q ^ j := by
        refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro a ha b hb heq; rw [Finset.mem_Icc] at ha hb; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; refine ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
      rw [hbij]
      exact sum_geom_Icc_le q hq0 hq1 (k1 - 1) (n - 2)
    calc
      ∑ k ∈ Finset.Icc (k1 + 1) n, ‖(-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖
          ≤ ∑ k ∈ Finset.Icc (k1 + 1) n, (5 / 2 : ℝ) * (d : ℝ) * (7 * Real.exp 1 * τ ^ 2) * q ^ (k - 2) :=
            Finset.sum_le_sum hterm_k
      _ = ((5 / 2 : ℝ) * (d : ℝ) * (7 * Real.exp 1 * τ ^ 2)) *
            ∑ k ∈ Finset.Icc (k1 + 1) n, q ^ (k - 2) := by rw [← Finset.mul_sum]
      _ ≤ ((5 / 2 : ℝ) * (d : ℝ) * (7 * Real.exp 1 * τ ^ 2)) * (q ^ (n / 7 - 1) / (1 - q)) := by
            gcongr
      _ = 5 * ((n - 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (7 * Real.exp 1) *
            (q ^ (n / 7 - 1) / (1 - q)) * budget := by
            dsimp [budget, d]
            field_simp [hm1_pos.ne']
  rcases hparam with ⟨hn259, hτ259⟩ | ⟨hn169, hτ169⟩
  · have hq_b : ∀ k ∈ Finset.Icc (k1 + 1) n,
        Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 * r ^ 2 / (k : ℝ)) ≤ (11 : ℝ) / 20 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk_ge : (n : ℝ) ≤ 7 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 7 * k)
      have hnk : (n : ℝ) / (k : ℝ) ≤ 7 := (div_le_iff₀ hk_pos).mpr hk_ge
      have hr2 : r ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      apply Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      calc
        Real.exp 1 * (n : ℝ) * τ ^ 2 * r ^ 2 / (k : ℝ)
            = Real.exp 1 * ((n : ℝ) / (k : ℝ)) * τ ^ 2 * r ^ 2 := by ring
        _ ≤ (272 / 100) * 7 * (15 / 985) * 1 := by gcongr
        _ ≤ ((11 : ℝ) / 20) ^ 2 := by norm_num
    have hmain_b := hk1_split ((11 : ℝ) / 20) (by norm_num) (by norm_num) hq_b
    have hpoly := tail_7A_case1_le n hn259
    refine hmain_b.trans ?_
    calc
      5 * ((n - 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (7 * Real.exp 1) *
          (((11 : ℝ) / 20) ^ (n / 7 - 1) / (1 - (11 : ℝ) / 20)) * budget
          = (5 * (7 * Real.exp 1) / (1 - (11 : ℝ) / 20)) *
              (((n - 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((11 : ℝ) / 20) ^ (n / 7 - 1)) * budget := by
            ring
      _ ≤ (5 * (7 * (272 / 100)) / (1 - (11 : ℝ) / 20)) * ((1 : ℝ) / 2000) * budget := by
            gcongr
      _ ≤ (12 : ℝ) / 100 * budget := by
            have hnum : 5 * (7 * ((272 : ℝ) / 100)) / (1 - (11 : ℝ) / 20) * ((1 : ℝ) / 2000) ≤
                (12 : ℝ) / 100 := by norm_num
            gcongr
  · have hq_b : ∀ k ∈ Finset.Icc (k1 + 1) n,
        Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 * r ^ 2 / (k : ℝ)) ≤ (9 : ℝ) / 20 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk_ge : (n : ℝ) ≤ 7 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 7 * k)
      have hnk : (n : ℝ) / (k : ℝ) ≤ 7 := (div_le_iff₀ hk_pos).mpr hk_ge
      have hr2 : r ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      apply Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      calc
        Real.exp 1 * (n : ℝ) * τ ^ 2 * r ^ 2 / (k : ℝ)
            = Real.exp 1 * ((n : ℝ) / (k : ℝ)) * τ ^ 2 * r ^ 2 := by ring
        _ ≤ (272 / 100) * 7 * (1 / 99) * 1 := by gcongr
        _ ≤ ((9 : ℝ) / 20) ^ 2 := by norm_num
    have hmain_b := hk1_split ((9 : ℝ) / 20) (by norm_num) (by norm_num) hq_b
    have hpoly := tail_7A_case2_le n hn169
    refine hmain_b.trans ?_
    calc
      5 * ((n - 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (7 * Real.exp 1) *
          (((9 : ℝ) / 20) ^ (n / 7 - 1) / (1 - (9 : ℝ) / 20)) * budget
          = (5 * (7 * Real.exp 1) / (1 - (9 : ℝ) / 20)) *
              (((n - 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((9 : ℝ) / 20) ^ (n / 7 - 1)) * budget := by
            ring
      _ ≤ (5 * (7 * (272 / 100)) / (1 - (9 : ℝ) / 20)) * ((1 : ℝ) / 2000) * budget := by
            gcongr
      _ ≤ (12 : ℝ) / 100 * budget := by
            have hnum : 5 * (7 * ((272 : ℝ) / 100)) / (1 - (9 : ℝ) / 20) * ((1 : ℝ) / 2000) ≤
                (12 : ℝ) / 100 := by norm_num
            gcongr

lemma regime_7A_bound {n : ℕ} (hn : 169 ≤ n) (u : ℂ) (δ : Fin n → ℂ)
    (hsum : ∑ j : Fin n, δ j = 0)
    (hu0 : u ≠ 0) (hu_re : ‖u‖ ^ 2 ≤ u.re) (hr_ge : (4 : ℝ) / 5 ≤ ‖u‖)
    (τ : ℝ) (hτ_pos : 0 < τ)
    (hparam : (259 ≤ n ∧ τ ^ 2 ≤ (15 : ℝ) / 985) ∨ (169 ≤ n ∧ τ ^ 2 ≤ (1 : ℝ) / 99))
    (hS : ∑ j : Fin n, ‖δ j‖ ^ 2 = (n : ℝ) * τ ^ 2 * ‖u‖ ^ 2)
    (h1u_τ : ‖1 - u‖ ^ 2 ≤ (n : ℝ) * τ ^ 2)
    (A η₀ : ℝ) (hA0 : 0 ≤ A) (hu_inv : u⁻¹ = ⟨1 + A, η₀⟩)
    (t η : Fin n → ℝ) (hδ_eq : ∀ j : Fin n, δ j = u * ⟨t j, η j⟩)
    (ht_sum : ∑ j : Fin n, t j = 0) (ht_le : ∀ j : Fin n, t j ≤ A)
    (htη_sq : (∑ j : Fin n, (t j ^ 2 + η j ^ 2)) / (n : ℝ) = τ ^ 2) :
    (1 : ℝ) < ‖((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (u + δ j))‖ := by
  set d : ℕ := n + 1
  set r : ℝ := ‖u‖
  set S : ℝ := ∑ j : Fin n, ‖δ j‖ ^ 2
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hd_pos : (0 : ℝ) < d := by positivity
  have hr_pos : 0 < r := by linarith
  have hr1 : r ≤ 1 := by
    have hsq : r ^ 2 ≤ r := by
      have : u.re ≤ ‖u‖ := Complex.re_le_norm u
      exact hu_re.trans this
    nlinarith
  have hτ2 : τ ^ 2 ≤ (15 : ℝ) / 985 := by
    rcases hparam with ⟨_, ht⟩ | ⟨_, ht⟩
    · exact ht
    · linarith
  have h1u_sq : ‖1 - u‖ ^ 2 ≤ 1 - r ^ 2 := by
    have h := norm_one_sub_mul_sq u 1
    rw [Complex.ofReal_one, mul_one, one_pow, mul_one] at h
    dsimp [r]
    linarith
  have h1u_35 : ‖1 - u‖ ≤ (3 : ℝ) / 5 := by
    have hsq : ‖1 - u‖ ^ 2 ≤ ((3 : ℝ) / 5) ^ 2 := by
      have hsq_r : ((4 : ℝ) / 5) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr_ge 2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hr_inv : r⁻¹ ≤ (5 : ℝ) / 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hr_pos]
    linarith
  have hη0_sq : η₀ ^ 2 ≤ (9 : ℝ) / 16 := by
    have hnorm_inv : ‖u⁻¹‖ ^ 2 = (1 + A) ^ 2 + η₀ ^ 2 := by
      rw [hu_inv, Complex.sq_norm, Complex.normSq_mk]
      ring
    have hle : ‖u⁻¹‖ ^ 2 ≤ ((5 : ℝ) / 4) ^ 2 := by
      rw [norm_inv]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) hr_inv 2
    have h1A : 1 ≤ (1 + A) ^ 2 := by nlinarith
    linarith
  set Vx : ℝ := (∑ j : Fin n, t j ^ 2) / (n : ℝ)
  set B : ℝ := (∑ j : Fin n, η j ^ 2) / (n : ℝ)
  set Cxy : ℝ := (∑ j : Fin n, t j * η j) / (n : ℝ)
  have hVx_nonneg : 0 ≤ Vx := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have hVx_add_B : Vx + B = τ ^ 2 := by
    dsimp [Vx, B]
    rw [← add_div, ← Finset.sum_add_distrib]
    exact htη_sq
  have hCS : Cxy ^ 2 ≤ Vx * B := by
    have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) t η
    dsimp [Cxy, Vx, B]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hsum_cs (sq_nonneg _)
  have hVx_A : Vx ≤ 2 * (n : ℝ) * A ^ 2 := one_sided_variance_le hn1 t ht_sum A hA0 ht_le
  have hVx_τA : Vx ≤ Real.sqrt (2 * (n : ℝ)) * τ * A := by
    have hsq : Vx ^ 2 ≤ (Real.sqrt (2 * (n : ℝ)) * τ * A) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hVτ : Vx ≤ τ ^ 2 := by linarith
      calc
        Vx ^ 2 = Vx * Vx := sq Vx
        _ ≤ τ ^ 2 * (2 * (n : ℝ) * A ^ 2) := mul_le_mul hVτ hVx_A hVx_nonneg (by positivity)
        _ = (2 * (n : ℝ)) * τ ^ 2 * A ^ 2 := by ring
    exact (sq_le_sq₀ hVx_nonneg (by positivity)).mp hsq
  have hsqrt_2n_τ : Real.sqrt (2 * (n : ℝ)) * τ / ((n - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / 40 := by
    have hsq : (Real.sqrt (2 * (n : ℝ)) * τ / ((n - 1 : ℕ) : ℝ)) ^ 2 ≤ ((1 : ℝ) / 40) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hnd : 2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (169 : ℝ) / 168 ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hn169 : (169 : ℝ) ≤ n := by exact_mod_cast hn
        have hm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have : n - 1 + 1 = n := by omega
          have : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast this
          linarith
        rw [hm1_cast]
        nlinarith
      calc
        2 * (n : ℝ) * τ ^ 2 / ((n - 1 : ℕ) : ℝ) ^ 2
            = (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2) * τ ^ 2 := by ring
        _ ≤ (2 * (169 : ℝ) / 168 ^ 2) * (15 / 985) := by gcongr
        _ ≤ ((1 : ℝ) / 40) ^ 2 := by norm_num
    exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
  have hVx_div_A : Vx / ((n - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / 40 * A := by
    calc
      Vx / ((n - 1 : ℕ) : ℝ) ≤ (Real.sqrt (2 * (n : ℝ)) * τ * A) / ((n - 1 : ℕ) : ℝ) := by
          gcongr
      _ = (Real.sqrt (2 * (n : ℝ)) * τ / ((n - 1 : ℕ) : ℝ)) * A := by ring
      _ ≤ (1 : ℝ) / 40 * A := mul_le_mul_of_nonneg_right hsqrt_2n_τ hA0
  set v : ℂ := ((d : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (u + δ j))
  have hv_eq : v =
      (1 / u + elemSymm 2 δ * (2 / ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * u ^ 3))) +
        (-(1 - u) ^ d / u -
          elemSymm 2 δ * (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
            ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) / u +
          ∑ k ∈ Finset.Icc 3 n, (-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)) := by
    have hint := integral_prod_one_sub_eq hn1 u hu0 δ hsum
    have hIcc : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk2_not : (2 : ℕ) ∉ Finset.Icc 3 n := by simp
    have hJ2 : ((d : ℕ) : ℂ) * J n 2 u =
        (2 / ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * u ^ 3)) -
          (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
            ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) / u := by
      have hp1 := part1_identity n 2 u hn1 (by norm_num) (by omega) hu0
      have hch2 : (Nat.choose n 2 : ℂ) = (n : ℂ) * ((n - 1 : ℕ) : ℂ) / 2 := by
        have h2 : Nat.choose n 2 * 2 = n * (n - 1) := by
          have := choose_step_eq n 2 (by norm_num) (by omega)
          have h1 : Nat.choose n 1 = n := Nat.choose_one_right n
          have hsub2 : n - 2 + 1 = n - 1 := by omega
          rw [h1, hsub2] at this
          exact this
        have h2c : (Nat.choose n 2 : ℂ) * 2 = (n : ℂ) * ((n - 1 : ℕ) : ℂ) := by
          exact_mod_cast h2
        linear_combination (1 / 2 : ℂ) * h2c
      have hc_ne : ((Nat.choose n 2 : ℂ) * u ^ 2) ≠ 0 := by
        refine mul_ne_zero ?_ (pow_ne_zero 2 hu0)
        exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n)).ne'
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hm1_ne : ((n - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
      calc
        ((d : ℕ) : ℂ) * J n 2 u
            = (u * (((d : ℕ) : ℂ) * J n 2 u)) / u := by field_simp [hu0]
        _ = ((((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹) *
              (1 - ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m))) / u := by
              rw [hp1]
        _ = (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹) / u -
              (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
                ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) / u := by
              ring
        _ = (2 / ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * u ^ 3)) -
              (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
                ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) / u := by
              congr 1
              rw [hch2]
              field_simp [hu0, hn_ne, hm1_ne]
    dsimp [v, d]
    rw [hint, hIcc, Finset.sum_insert hk2_not, hJ2]
    ring
  have hmain_re :
      (1 : ℝ) + τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ)) ≤
        (1 / u + elemSymm 2 δ * (2 / ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * u ^ 3))).re := by
    have he2 := elemSymm_two_eq δ hsum
    have hsum_sq : ∑ j : Fin n, δ j ^ 2 =
        u ^ 2 * ((n : ℂ) * (⟨Vx - B, 2 * Cxy⟩ : ℂ)) := by
      have hterm : ∀ j : Fin n, δ j ^ 2 = u ^ 2 * (⟨t j ^ 2 - η j ^ 2, 2 * (t j * η j)⟩ : ℂ) := by
        intro j
        rw [hδ_eq j, mul_pow]
        congr 1
        rw [sq]
        apply Complex.ext <;> simp <;> ring
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      congr 1
      apply Complex.ext
      · simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          zero_mul, sub_zero]
        dsimp [Vx, B]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        rw [Finset.sum_sub_distrib]
        field_simp [hn_ne]
      · simp only [Complex.im_sum, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          zero_mul, add_zero]
        dsimp [Cxy]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        rw [← Finset.mul_sum]
        field_simp [hn_ne]
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hm1_ne : ((n - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
    have halg : 1 / u + elemSymm 2 δ * (2 / ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * u ^ 3)) =
        u⁻¹ * (1 - ⟨Vx - B, 2 * Cxy⟩ / ((n - 1 : ℕ) : ℂ)) := by
      rw [he2, hsum_sq]
      field_simp [hu0, hn_ne, hm1_ne]
      ring
    rw [halg, hu_inv]
    have hre_calc :
        ((⟨1 + A, η₀⟩ : ℂ) * (1 - ⟨Vx - B, 2 * Cxy⟩ / ((n - 1 : ℕ) : ℂ))).re =
          1 + A + ((1 + A) * (B - Vx) + 2 * η₀ * Cxy) / ((n - 1 : ℕ) : ℝ) := by
      have hm1_c : ((n - 1 : ℕ) : ℂ) = (((n - 1 : ℕ) : ℝ) : ℂ) := rfl
      have hdiv : (⟨Vx - B, 2 * Cxy⟩ : ℂ) / ((n - 1 : ℕ) : ℂ) =
          ⟨(Vx - B) / ((n - 1 : ℕ) : ℝ), (2 * Cxy) / ((n - 1 : ℕ) : ℝ)⟩ := by
        rw [hm1_c]
        apply Complex.ext <;> simp
      rw [hdiv]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        zero_sub]
      ring
    rw [hre_calc]
    have hcs_abs : -((1 : ℝ) / 2 * B + (9 : ℝ) / 8 * Vx) ≤ 2 * η₀ * Cxy := by
      have h4 : (2 * η₀ * Cxy) ^ 2 ≤ ((1 : ℝ) / 2 * B + (9 : ℝ) / 8 * Vx) ^ 2 := by
        have h1 : (2 * η₀ * Cxy) ^ 2 = 4 * η₀ ^ 2 * Cxy ^ 2 := by ring
        rw [h1]
        have h2 : 4 * η₀ ^ 2 * Cxy ^ 2 ≤ (9 / 4 : ℝ) * (Vx * B) := by
          have h94 : 4 * η₀ ^ 2 ≤ 9 / 4 := by linarith
          exact mul_le_mul h94 hCS (sq_nonneg Cxy) (by norm_num)
        have h3 : (9 / 4 : ℝ) * (Vx * B) ≤ ((1 : ℝ) / 2 * B + (9 : ℝ) / 8 * Vx) ^ 2 := by
          have : ((1 : ℝ) / 2 * B + (9 : ℝ) / 8 * Vx) ^ 2 - (9 / 4 : ℝ) * (Vx * B) =
              ((1 : ℝ) / 2 * B - (9 : ℝ) / 8 * Vx) ^ 2 := by ring
          linarith [sq_nonneg ((1 : ℝ) / 2 * B - (9 : ℝ) / 8 * Vx)]
        linarith
      have habs : |2 * η₀ * Cxy| ≤ (1 : ℝ) / 2 * B + (9 : ℝ) / 8 * Vx :=
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; exact h4)
      linarith [neg_abs_le (2 * η₀ * Cxy)]
    have hVx_160 : Vx ≤ 1 / 60 := by linarith
    have hnum : (1 : ℝ) / 2 * B - (17 : ℝ) / 8 * Vx - A * Vx ≤
        (1 + A) * (B - Vx) + 2 * η₀ * Cxy := by
      have hAB : 0 ≤ A * B := mul_nonneg hA0 hB_nonneg
      linarith
    have hdiv_num :
        ((1 : ℝ) / 2 * B - (17 : ℝ) / 8 * Vx - A * Vx) / ((n - 1 : ℕ) : ℝ) ≤
          ((1 + A) * (B - Vx) + 2 * η₀ * Cxy) / ((n - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hnum hm1_pos.le
    have hsplit_div :
        ((1 : ℝ) / 2 * B - (17 : ℝ) / 8 * Vx - A * Vx) / ((n - 1 : ℕ) : ℝ) =
          B / (2 * ((n - 1 : ℕ) : ℝ)) - (17 : ℝ) / 8 * (Vx / ((n - 1 : ℕ) : ℝ)) -
            A * Vx / ((n - 1 : ℕ) : ℝ) := by
      ring
    rw [hsplit_div] at hdiv_num
    have hAVx : A * Vx / ((n - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / 60 * A := by
      have hm1_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ n - 1 by omega)
      calc
        A * Vx / ((n - 1 : ℕ) : ℝ) ≤ A * Vx := div_le_self (mul_nonneg hA0 hVx_nonneg) hm1_ge1
        _ ≤ A * (1 / 60) := mul_le_mul_of_nonneg_left hVx_160 hA0
        _ = 1 / 60 * A := by ring
    have hVx_loss : (21 : ℝ) / 8 * (Vx / ((n - 1 : ℕ) : ℝ)) ≤ (21 : ℝ) / 320 * A := by
      linarith [hVx_div_A]
    have hbudget_eq : τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ)) =
        (1 : ℝ) / 2 * (Vx / ((n - 1 : ℕ) : ℝ)) + B / (2 * ((n - 1 : ℕ) : ℝ)) := by
      rw [← hVx_add_B]
      ring
    linarith [hdiv_num, hAVx, hVx_loss, hbudget_eq, hA0]
  set budget : ℝ := τ ^ 2 / (2 * ((n - 1 : ℕ) : ℝ))
  have hbudget_pos : 0 < budget := by positivity
  have he_exp : Real.exp 1 ≤ (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
  have hrem_norm :
      ‖-(1 - u) ^ d / u -
          elemSymm 2 δ * (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
            ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) / u +
          ∑ k ∈ Finset.Icc 3 n, (-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ ≤
        (3 : ℝ) / 4 * budget := by
    have htri_all :
        ‖-(1 - u) ^ d / u -
            elemSymm 2 δ * (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
              ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) / u +
            ∑ k ∈ Finset.Icc 3 n, (-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ ≤
          ‖-(1 - u) ^ d / u‖ +
            ‖elemSymm 2 δ * (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
              ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) / u‖ +
            ‖∑ k ∈ Finset.Icc 3 n, (-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ := by
      set rem1 : ℂ := -(1 - u) ^ d / u
      set rem2 : ℂ := elemSymm 2 δ * (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
        ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) / u
      set rem3 : ℂ := ∑ k ∈ Finset.Icc 3 n, (-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)
      linarith [norm_add_le (rem1 - rem2) rem3, norm_sub_le rem1 rem2]
    have hpiece1 : ‖-(1 - u) ^ d / u‖ ≤ (1 : ℝ) / 400 * budget :=
      regime_7A_piece1 hn u τ hτ_pos hr_inv h1u_35 h1u_τ
    have hpiece2 :
        ‖elemSymm 2 δ * (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
            ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) / u‖ ≤
          (1 : ℝ) / 400 * budget :=
      regime_7A_piece2 hn u δ hsum hr_ge hr1 h1u_35 hr_inv τ hτ_pos hS
    set k1 : ℕ := n / 7
    have hk1_ge : 24 ≤ k1 := by omega
    have hk1_lt : k1 < n := by omega
    have hsplit3 : Finset.Icc 3 n = Finset.Icc 3 k1 ∪ Finset.Icc (k1 + 1) n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj3 : Disjoint (Finset.Icc 3 k1) (Finset.Icc (k1 + 1) n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    have hnorm3 :
        ‖∑ k ∈ Finset.Icc 3 n, (-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ ≤
          ∑ k ∈ Finset.Icc 3 k1,
              ‖(-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ +
            ∑ k ∈ Finset.Icc (k1 + 1) n,
              ‖(-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ := by
      calc
        ‖∑ k ∈ Finset.Icc 3 n, (-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖
            ≤ ∑ k ∈ Finset.Icc 3 n,
                ‖(-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.Icc 3 k1,
                ‖(-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ +
              ∑ k ∈ Finset.Icc (k1 + 1) n,
                ‖(-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ := by
              rw [hsplit3, Finset.sum_union hdisj3]
    have hfront_small_bound : ∀ k ∈ Finset.Icc 3 k1,
        ‖(-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ ≤
          2 * ((5 : ℝ) / 4) ^ (k + 1) *
            (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ) :=
      regime_7A_front_small hn u δ hsum hu0 hr_ge hr1 hr_inv h1u_sq τ hS
    have hk3_bound :
        ‖(-1 : ℂ) ^ 3 * elemSymm 3 δ * (((d : ℕ) : ℂ) * J n 3 u)‖ ≤
          (45 : ℝ) / 100 * budget :=
      regime_7A_k3 hn u δ τ hτ_pos hparam hfront_small_bound
    have hk4_bound :
        ‖(-1 : ℂ) ^ 4 * elemSymm 4 δ * (((d : ℕ) : ℂ) * J n 4 u)‖ ≤
          (2 : ℝ) / 100 * budget :=
      regime_7A_k4 hn u δ τ hτ_pos hτ2 hfront_small_bound
    have hfront5 :
        ∑ k ∈ Finset.Icc 5 k1,
            ‖(-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ ≤
          (2 : ℝ) / 100 * budget :=
      regime_7A_front5 hn u δ τ hτ_pos hτ2 hfront_small_bound
    have hfront_all :
        ∑ k ∈ Finset.Icc 3 k1, ‖(-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ ≤
          (49 : ℝ) / 100 * budget := by
      have hsplit34 : Finset.Icc 3 k1 = insert 3 (insert 4 (Finset.Icc 5 k1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit34, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      linarith
    have hback_all :
        ∑ k ∈ Finset.Icc (k1 + 1) n,
            ‖(-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)‖ ≤
          (12 : ℝ) / 100 * budget :=
      regime_7A_back hn u δ hsum hu0 hu_re hr1 hr_inv τ hτ_pos hparam hS
    linarith
  have hv_re : (1 : ℝ) < v.re := by
    rw [hv_eq, Complex.add_re]
    have hneg_re :
        (-(1 - u) ^ d / u -
          elemSymm 2 δ * (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
            ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) / u +
          ∑ k ∈ Finset.Icc 3 n, (-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)).re ≥
        -((3 : ℝ) / 4 * budget) := by
      have hre_abs : |(-(1 - u) ^ d / u -
          elemSymm 2 δ * (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
            ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) / u +
          ∑ k ∈ Finset.Icc 3 n, (-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)).re| ≤
          (3 : ℝ) / 4 * budget :=
        (Complex.abs_re_le_norm _).trans hrem_norm
      linarith [neg_abs_le (-(1 - u) ^ d / u -
          elemSymm 2 δ * (((Nat.choose n 2 : ℂ) * u ^ 2)⁻¹ *
            ∑ m ∈ Finset.range 3, (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) / u +
          ∑ k ∈ Finset.Icc 3 n, (-1 : ℂ) ^ k * elemSymm k δ * (((d : ℕ) : ℂ) * J n k u)).re]
    linarith
  exact hv_re.trans_le (Complex.re_le_norm v)


end DualsmaleCoherenceProof
