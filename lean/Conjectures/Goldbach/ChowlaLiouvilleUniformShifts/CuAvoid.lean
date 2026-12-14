import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors,
Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation,
lines 13421–13642 and 13932–14227. The progression is now q*m - h,
with positivity from its left endpoint. The last factor retains q*N₂ + h.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU

/-- Local helper: pairwise coprime factors dividing `m` have product dividing `m`. -/
private lemma nat_prod_dvd_of_coprime_liouv {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (m : ℕ)
    (hcop : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (f x).Coprime (f y))
    (hdvd : ∀ x ∈ s, f x ∣ m) :
    (∏ x ∈ s, f x) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ m := hdvd a (mem_insert_self a s)
    have h2 : (∏ x ∈ s, f x) ∣ m :=
      ih (fun x hx y hy hxy => hcop x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
        (fun x hx => hdvd x (mem_insert_of_mem hx))
    have hc : (f a).Coprime (∏ x ∈ s, f x) :=
      Nat.Coprime.prod_right fun x hx =>
        hcop a (mem_insert_self a s) x (mem_insert_of_mem hx) (fun heq => ha (heq ▸ hx))
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

/-- Local Bonferroni inequality of even order `2 * R`. -/
private lemma bonferroni_even_liouv {α : Type*} [DecidableEq α] (S : Finset α) (R : ℕ) :
    |(if S = ∅ then (1 : ℝ) else 0) -
      ∑ t ∈ S.powerset.filter (fun t => t.card ≤ 2 * R), (-1 : ℝ) ^ t.card| ≤
      ((S.powersetCard (2 * R + 1)).card : ℝ) := by
  have hsum_card :
      (∑ t ∈ S.powerset.filter (fun t => t.card ≤ 2 * R), (-1 : ℝ) ^ t.card) =
        ∑ k ∈ range (2 * R + 1), (-1 : ℝ) ^ k * ((S.card.choose k : ℕ) : ℝ) := by
    have hpart : S.powerset.filter (fun t => t.card ≤ 2 * R) =
        (range (2 * R + 1)).biUnion (fun k => S.powersetCard k) := by
      ext t; simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
      constructor
      · rintro ⟨ht, hc⟩; exact ⟨t.card, by omega, ht, rfl⟩
      · rintro ⟨k, hk, ht, hc⟩; exact ⟨ht, by omega⟩
    rw [hpart, Finset.sum_biUnion]
    · refine sum_congr rfl fun k _ => ?_
      have hconst : ∀ t ∈ S.powersetCard k, (-1 : ℝ) ^ t.card = (-1 : ℝ) ^ k :=
        fun t ht => by rw [(mem_powersetCard.mp ht).2]
      rw [sum_congr rfl hconst, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro t h1 h2
      exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  rw [hsum_card, card_powersetCard]
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
    rw [ite_eq_left hS0, h0]
    have hzero : ∑ k ∈ range (2 * R + 1), (-1 : ℝ) ^ k * ((Nat.choose 0 k : ℕ) : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]; simp
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    rw [hzero, sub_self, abs_zero]; positivity
  · have hSne : S ≠ ∅ := Finset.card_pos.mp hpos |>.ne_empty
    simp only [hSne, ↓reduceIte, zero_sub, abs_neg]
    have haux : ∀ m : ℕ, ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ) =
          (-1 : ℝ) ^ m * (((n - 1).choose m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => intro n _; simp
      | succ m ih =>
        intro n hn
        rw [Finset.sum_range_succ, ih n hn]
        have hpascal : (n.choose (m + 1) : ℕ) = (n - 1).choose m + (n - 1).choose (m + 1) := by
          cases n with
          | zero => omega
          | succ n' => simpa using Nat.choose_succ_succ n' m
        rw [hpascal, Nat.cast_add, pow_succ]
        ring
    rw [haux (2 * R) S.card hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hchoose : (S.card - 1).choose (2 * R) ≤ S.card.choose (2 * R + 1) := by
      cases hn : S.card with
      | zero => omega
      | succ n' =>
        rw [Nat.choose_succ_succ]
        simp
    exact_mod_cast hchoose

/-- Local double-congruence count in `Ioc N₁ N₂`. -/
lemma card_double_cong_Ioc_liouv (q r e h N₁ N₂ : ℕ) (_hq : 1 ≤ q) (hr : 1 ≤ r) (he : 1 ≤ e)
    (heH : e.Coprime h) (hbound : h < q * (N₁ + 1)) :
    (((Ioc N₁ N₂).filter (fun m => r ∣ m ∧ e ∣ q * m - h)).card : ℝ) ≤
      ((N₂ - N₁ : ℕ) : ℝ) / ((r * e : ℕ) : ℝ) + 1 := by
  by_cases hN : N₁ ≤ N₂
  · by_cases hcop : e.Coprime (q * r)
    · let S := (Ioc N₁ N₂).filter (fun m => r ∣ m ∧ e ∣ q * m - h)
      by_cases hne : S.Nonempty
      · obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image S id hne
        have hm₀r : r ∣ m₀ := (mem_filter.mp hm₀).2.1
        have hm₀e : e ∣ q * m₀ - h := (mem_filter.mp hm₀).2.2
        have hm₀I := mem_Ioc.mp (mem_filter.mp hm₀).1
        have hqm₀ : h < q * m₀ := hbound.trans_le (Nat.mul_le_mul_left q hm₀I.1)
        have hre_pos : 0 < r * e := Nat.mul_pos hr he
        have hinj : Set.InjOn (fun m => (m - m₀) / (r * e)) (S : Set ℕ) := by
          intro m₁ h₁ m₂ h₂ heq
          have hle1 : m₀ ≤ m₁ := hmin m₁ (Finset.mem_coe.mp h₁)
          have hle2 : m₀ ≤ m₂ := hmin m₂ (Finset.mem_coe.mp h₂)
          have hre_dvd : ∀ m, m ∈ S → r * e ∣ m - m₀ := fun m hm => by
            have hmf := mem_filter.mp hm
            have hle : m₀ ≤ m := hmin m hm
            have hrsub : r ∣ m - m₀ := Nat.dvd_sub hmf.2.1 hm₀r
            obtain ⟨t, ht⟩ := hrsub
            have hsub : (q * m - h) - (q * m₀ - h) = q * r * t := by
              have hmul : q * m - q * m₀ = q * (m - m₀) := (Nat.mul_sub q m m₀).symm
              have hqmle := Nat.mul_le_mul_left q hle
              rw [show (q * m - h) - (q * m₀ - h) = q * m - q * m₀ by omega, hmul, ht]; ring
            have he_t : e ∣ t := hcop.dvd_of_dvd_mul_left (hsub ▸ Nat.dvd_sub hmf.2.2 hm₀e)
            obtain ⟨u, hu⟩ := he_t
            exact ⟨u, by rw [ht, hu]; ring⟩
          have hd1 := hre_dvd m₁ (Finset.mem_coe.mp h₁)
          have hd2 := hre_dvd m₂ (Finset.mem_coe.mp h₂)
          dsimp only at heq
          have eqsub : m₁ - m₀ = m₂ - m₀ := by
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
          omega
        have hmaps : Set.MapsTo (fun m => (m - m₀) / (r * e)) (S : Set ℕ)
            (range ((N₂ - N₁) / (r * e) + 1) : Set ℕ) := by
          intro m hm
          have hI := mem_Ioc.mp (mem_filter.mp (Finset.mem_coe.mp hm)).1
          exact Finset.mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
        have hcard : S.card ≤ (N₂ - N₁) / (r * e) + 1 := by
          simpa using Finset.card_le_card_of_injOn _ hmaps hinj
        have hdiv : (((N₂ - N₁) / (r * e) : ℕ) : ℝ) ≤ ((N₂ - N₁ : ℕ) : ℝ) / ((r * e : ℕ) : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hre_pos)]; exact_mod_cast Nat.div_mul_le_self (N₂ - N₁) (r * e)
        have hcardR : (S.card : ℝ) ≤ (((N₂ - N₁) / (r * e) : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
        linarith
      · change (S.card : ℝ) ≤ _
        rw [not_nonempty_iff_eq_empty.mp hne]; simp; positivity
    · have hempty : (Ioc N₁ N₂).filter (fun m => r ∣ m ∧ e ∣ q * m - h) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m hm ⟨hrm, hedvd⟩
        apply hcop
        rw [Nat.coprime_iff_gcd_eq_one]
        have hg1 : Nat.gcd e (q * r) ∣ e := Nat.gcd_dvd_left e (q * r)
        have hg2 : Nat.gcd e (q * r) ∣ q * r := Nat.gcd_dvd_right e (q * r)
        have hgqm : Nat.gcd e (q * r) ∣ q * m := hg2.trans (Nat.mul_dvd_mul_left q hrm)
        have hqm : h ≤ q * m := hbound.le.trans (Nat.mul_le_mul_left q (mem_Ioc.mp hm).1)
        have hgH : Nat.gcd e (q * r) ∣ h := by
          rw [← Nat.sub_sub_self hqm]
          exact Nat.dvd_sub hgqm (hg1.trans hedvd)
        have hg_gcd : Nat.gcd e (q * r) ∣ Nat.gcd e h := Nat.dvd_gcd hg1 hgH
        rw [heH.gcd_eq_one] at hg_gcd
        exact Nat.dvd_one.mp hg_gcd
      rw [hempty]; simp; positivity
  · have hempty : Ioc N₁ N₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty]; simp; positivity

/-- Elementary symmetric sum bound `∑_{t ∈ U.powersetCard k} 1 / ∏ x ∈ t, val x ≤ (∑ x ∈ U, 1 / val x)^k / k!`. -/
private lemma sum_powersetCard_prod_inv_val_liouv {α : Type*} [DecidableEq α]
    (U : Finset α) (val : α → ℕ) (k : ℕ) :
    ∑ t ∈ U.powersetCard k, (1 : ℝ) / ((∏ x ∈ t, val x : ℕ) : ℝ) ≤
      (∑ x ∈ U, (1 : ℝ) / (val x : ℝ)) ^ k / (k.factorial : ℝ) := by
  have hpos_fac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [le_div_iff₀ hpos_fac]
  induction k generalizing U with
  | zero => simp
  | succ k ih =>
    have hpow_step :
        (∑ t ∈ U.powersetCard (k + 1), (1 : ℝ) / ((∏ x ∈ t, val x : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) =
        ∑ a ∈ U, ((1 : ℝ) / (val a : ℝ)) *
          ∑ u ∈ (U.erase a).powersetCard k, (1 : ℝ) / ((∏ x ∈ u, val x : ℕ) : ℝ) := by
      have hlhs :
          (∑ t ∈ U.powersetCard (k + 1), (1 : ℝ) / ((∏ x ∈ t, val x : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) =
          ∑ x ∈ (U.powersetCard (k + 1)).sigma (fun t => t), (1 : ℝ) / ((∏ y ∈ x.1, val y : ℕ) : ℝ) := by
        rw [Finset.sum_sigma, Finset.sum_mul]
        refine sum_congr rfl fun t ht => ?_
        dsimp only
        rw [sum_const, (mem_powersetCard.mp ht).2, nsmul_eq_mul, mul_comm]
      have hrhs :
          (∑ a ∈ U, ((1 : ℝ) / (val a : ℝ)) *
            ∑ u ∈ (U.erase a).powersetCard k, (1 : ℝ) / ((∏ x ∈ u, val x : ℕ) : ℝ)) =
          ∑ x ∈ U.sigma (fun a => (U.erase a).powersetCard k),
            ((1 : ℝ) / (val x.1 : ℝ)) * ((1 : ℝ) / ((∏ y ∈ x.2, val y : ℕ) : ℝ)) := by
        rw [Finset.sum_sigma]
        refine sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      rw [hlhs, hrhs]
      refine Finset.sum_nbij' (fun p => ⟨p.2, p.1.erase p.2⟩) (fun p => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨t, a⟩ hta
        rw [mem_sigma] at hta ⊢
        have ht := mem_powersetCard.mp hta.1
        refine ⟨ht.1 hta.2, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
        · intro x hx
          rcases mem_erase.mp hx with ⟨hxa, hxt⟩
          exact mem_erase.mpr ⟨hxa, ht.1 hxt⟩
        · rw [card_erase_of_mem hta.2, ht.2]; omega
      · rintro ⟨a, u⟩ hau
        rw [mem_sigma] at hau ⊢
        rcases mem_powersetCard.mp hau.2 with ⟨huU, huc⟩
        have hnot : a ∉ u := fun hm => (mem_erase.mp (huU hm)).1 rfl
        refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self a u⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl | hxu
          · exact hau.1
          · exact mem_of_mem_erase (huU hxu)
        · rw [card_insert_of_notMem hnot, huc]
      · rintro ⟨t, a⟩ hta; rw [mem_sigma] at hta; exact Sigma.ext (insert_erase hta.2) (heq_of_eq rfl)
      · rintro ⟨a, u⟩ hau; rw [mem_sigma] at hau
        have hnot : a ∉ u := fun hm => (mem_erase.mp ((mem_powersetCard.mp hau.2).1 hm)).1 rfl
        exact Sigma.ext rfl (heq_of_eq (erase_insert hnot))
      · rintro ⟨t, a⟩ hta; rw [mem_sigma] at hta; dsimp only
        rw [← mul_prod_erase t val hta.2, Nat.cast_mul, one_div_mul_one_div]
    calc (∑ t ∈ U.powersetCard (k + 1), (1 : ℝ) / ((∏ x ∈ t, val x : ℕ) : ℝ)) * (((k + 1).factorial : ℕ) : ℝ)
        = ((∑ t ∈ U.powersetCard (k + 1), (1 : ℝ) / ((∏ x ∈ t, val x : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ)) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ = (∑ a ∈ U, ((1 : ℝ) / (val a : ℝ)) *
            ∑ u ∈ (U.erase a).powersetCard k, (1 : ℝ) / ((∏ x ∈ u, val x : ℕ) : ℝ)) * (k.factorial : ℝ) := by
          rw [hpow_step]
      _ = ∑ a ∈ U, ((1 : ℝ) / (val a : ℝ)) *
            ((∑ u ∈ (U.erase a).powersetCard k, (1 : ℝ) / ((∏ x ∈ u, val x : ℕ) : ℝ)) * (k.factorial : ℝ)) := by
          rw [sum_mul]; refine sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a ∈ U, ((1 : ℝ) / (val a : ℝ)) * (∑ x ∈ U.erase a, (1 : ℝ) / (val x : ℝ)) ^ k :=
          sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (ih (U.erase a) (Nat.cast_pos.mpr (Nat.factorial_pos k))) (by positivity)
      _ ≤ ∑ a ∈ U, ((1 : ℝ) / (val a : ℝ)) * (∑ x ∈ U, (1 : ℝ) / (val x : ℝ)) ^ k :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
              (sum_le_sum_of_subset_of_nonneg (erase_subset a U) fun _ _ _ => by positivity) k)
            (by positivity)
      _ = (∑ a ∈ U, (1 : ℝ) / (val a : ℝ)) ^ (k + 1) := by rw [← sum_mul, pow_succ']

set_option maxHeartbeats 800000 in
/-- Double avoidance for the shifted progression after division by a square. -/
lemma typeI_double_avoid_div_sq_bound
    {C_qkb : ℝ} (_hCqkb : 1 ≤ C_qkb)
    (hqkb : ∀ q r e d h N₁ N₂ : ℕ, 1 ≤ q → 1 ≤ r → 1 ≤ e → 1 ≤ d → 1 ≤ h →
      q.Coprime h → r.Coprime h → e.Coprime h → d.Coprime h → N₁ ≤ N₂ → h < q * (N₁ + 1) →
      |∑ m ∈ Ioc N₁ N₂, if r ∣ m ∧ d ^ 2 * e ∣ q * m - h ∧ m.Coprime h
        then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| ≤
        C_qkb * ((q : ℝ) * (r : ℝ) * (e : ℝ) * (h : ℝ)) ^ (1 / 100 : ℝ) *
          ((q * N₂ + h : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2) + 1 / 100))
    {P₁ P₂ : Finset ℕ} {q d h N₁ N₂ R z : ℕ}
    (hP₁ : ∀ p ∈ P₁, p.Prime ∧ p.Coprime h)
    (hP₂ : ∀ p ∈ P₂, p.Prime ∧ p.Coprime h ∧ d < p)
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hh : 1 ≤ h) (hqH : q.Coprime h) (hdH : d.Coprime h)
    (hN : N₁ ≤ N₂) (hbound : h < q * (N₁ + 1)) (hz : 2 ≤ z)
    (hP₁_le : ∀ p ∈ P₁, p ≤ z) (hP₂_le : ∀ p ∈ P₂, p ≤ z) :
    let U : Finset (Bool × ℕ) := P₁.image (fun p => (false, p)) ∪ P₂.image (fun p => (true, p))
    let T := U.powerset.filter (fun t => t.card ≤ 2 * R)
    |∑ m ∈ Ioc N₁ N₂, if m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧
        (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ q * m - h)
        then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| ≤
      ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) *
        ((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1) /
          ((2 * R + 1).factorial : ℝ) +
      ((U.powersetCard (2 * R + 1)).card : ℝ) +
      (T.card : ℝ) * C_qkb *
        ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
        ((q * N₂ + h : ℕ) : ℝ) ^ (76 / 100 : ℝ) := by
  classical
  intro U T
  let rOf : Finset (Bool × ℕ) → ℕ := fun t => ∏ x ∈ t.filter (fun bp => bp.1 = false), x.2
  let eOf : Finset (Bool × ℕ) → ℕ := fun t => ∏ x ∈ t.filter (fun bp => bp.1 = true), x.2
  have hrOf_mul_eOf : ∀ t : Finset (Bool × ℕ), rOf t * eOf t = ∏ x ∈ t, x.2 := fun t => by
    dsimp only [rOf, eOf]
    have heq : t.filter (fun bp => bp.1 = true) = t.filter (fun bp => ¬ bp.1 = false) := by
      ext ⟨b, p⟩; cases b <;> simp
    rw [heq, Finset.prod_filter_mul_prod_filter_not]
  have ht_props : ∀ t ⊆ U,
      1 ≤ rOf t ∧ 1 ≤ eOf t ∧ (rOf t).Coprime h ∧ (eOf t).Coprime h ∧ (eOf t).Coprime (d ^ 2) ∧
      (∀ m : ℕ, (rOf t ∣ m ∧ eOf t ∣ q * m - h) ↔
        ∀ x ∈ t, if x.1 = false then x.2 ∣ m else x.2 ∣ q * m - h) := by
    intro t htU
    have hmem_false : ∀ x ∈ t.filter (fun bp => bp.1 = false), x.2 ∈ P₁ := fun x hx => by
      rcases mem_filter.mp hx with ⟨hxt, hbf⟩
      rcases mem_union.mp (htU hxt) with h1 | h2
      · obtain ⟨p, hp, hpeq⟩ := mem_image.mp h1; cases hpeq; exact hp
      · obtain ⟨p, _, hpeq⟩ := mem_image.mp h2; rw [← hpeq] at hbf; simp at hbf
    have hmem_true : ∀ x ∈ t.filter (fun bp => bp.1 = true), x.2 ∈ P₂ := fun x hx => by
      rcases mem_filter.mp hx with ⟨hxt, hbt⟩
      rcases mem_union.mp (htU hxt) with h1 | h2
      · obtain ⟨p, _, hpeq⟩ := mem_image.mp h1; rw [← hpeq] at hbt; simp at hbt
      · obtain ⟨p, hp, hpeq⟩ := mem_image.mp h2; cases hpeq; exact hp
    refine ⟨Finset.prod_pos fun x hx => (hP₁ _ (hmem_false x hx)).1.pos,
      Finset.prod_pos fun x hx => (hP₂ _ (hmem_true x hx)).1.pos,
      Nat.Coprime.prod_left fun x hx => (hP₁ _ (hmem_false x hx)).2,
      Nat.Coprime.prod_left fun x hx => (hP₂ _ (hmem_true x hx)).2.1,
      Nat.Coprime.prod_left fun x hx =>
        ((hP₂ _ (hmem_true x hx)).1.coprime_iff_not_dvd.mpr fun hdv => by
          have := Nat.le_of_dvd hd hdv; have := (hP₂ _ (hmem_true x hx)).2.2; omega).pow_right 2,
      fun m => ?_⟩
    constructor
    · rintro ⟨hrd, hed⟩ x hxt
      cases hb : x.1
      · simp only [↓reduceIte]
        exact dvd_trans (Finset.dvd_prod_of_mem Prod.snd (mem_filter.mpr ⟨hxt, hb⟩)) hrd
      · simp only [Bool.true_eq_false, ↓reduceIte]
        exact dvd_trans (Finset.dvd_prod_of_mem Prod.snd (mem_filter.mpr ⟨hxt, hb⟩)) hed
    · intro hall
      constructor
      · refine nat_prod_dvd_of_coprime_liouv _ Prod.snd m ?_ fun x hx => by
          have h1 := hall x (mem_filter.mp hx).1
          rwa [(mem_filter.mp hx).2, ite_eq_left] at h1
        intro x hx y hy hne
        have hpx := (hP₁ _ (hmem_false x hx)).1
        have hpy := (hP₁ _ (hmem_false y hy)).1
        refine (Nat.coprime_primes hpx hpy).mpr fun heq => hne ?_
        exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) heq
      · refine nat_prod_dvd_of_coprime_liouv _ Prod.snd (q * m - h) ?_ fun x hx => by
          have h1 := hall x (mem_filter.mp hx).1
          rw [(mem_filter.mp hx).2] at h1; simpa using h1
        intro x hx y hy hne
        have hpx := (hP₂ _ (hmem_true x hx)).1
        have hpy := (hP₂ _ (hmem_true y hy)).1
        refine (Nat.coprime_primes hpx hpy).mpr fun heq => hne ?_
        exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) heq
  let S : ℕ → Finset (Bool × ℕ) := fun m =>
    U.filter (fun x => if x.1 = false then x.2 ∣ m else x.2 ∣ q * m - h)
  let mainSum : ℝ :=
    ∑ t ∈ T, (-1 : ℝ) ^ t.card *
      ∑ m ∈ Ioc N₁ N₂, if rOf t ∣ m ∧ d ^ 2 * eOf t ∣ q * m - h ∧ m.Coprime h
        then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0
  have hd2_dvd_iff : ∀ t ⊆ U, ∀ m : ℕ,
      (d ^ 2 ∣ q * m - h ∧ eOf t ∣ q * m - h) ↔ d ^ 2 * eOf t ∣ q * m - h := fun t htU m => by
    have hcop := (ht_props t htU).2.2.2.2.1.symm
    exact ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
      fun h1 => ⟨dvd_trans (dvd_mul_right _ _) h1, dvd_trans (dvd_mul_left _ _) h1⟩⟩
  have hdiff_le :
      |(∑ m ∈ Ioc N₁ N₂, if m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ q * m - h)
          then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) - mainSum| ≤
        ∑ t ∈ U.powersetCard (2 * R + 1),
          (((Ioc N₁ N₂).filter (fun m => rOf t ∣ m ∧ d ^ 2 * eOf t ∣ q * m - h)).card : ℝ) := by
    have hmain_rew : mainSum =
        ∑ m ∈ Ioc N₁ N₂, (if m.Coprime h ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) *
          ∑ t ∈ (S m).powerset.filter (fun t => t.card ≤ 2 * R), (-1 : ℝ) ^ t.card := by
      dsimp only [mainSum]
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      trans ∑ t ∈ T, if rOf t ∣ m ∧ eOf t ∣ q * m - h then
          (if m.Coprime h ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) * (-1 : ℝ) ^ t.card else 0
      · refine sum_congr rfl fun t ht => ?_
        have htU : t ⊆ U := mem_powerset.mp (mem_filter.mp ht).1
        have hiff := hd2_dvd_iff t htU m
        by_cases h1 : rOf t ∣ m ∧ eOf t ∣ q * m - h
        · by_cases h2 : m.Coprime h ∧ d ^ 2 ∣ q * m - h
          · have h3 : rOf t ∣ m ∧ d ^ 2 * eOf t ∣ q * m - h ∧ m.Coprime h :=
              ⟨h1.1, hiff.mp ⟨h2.2, h1.2⟩, h2.1⟩
            rw [ite_eq_left h3, ite_eq_left h1, ite_eq_left h2, mul_comm]
          · have h3 : ¬ (rOf t ∣ m ∧ d ^ 2 * eOf t ∣ q * m - h ∧ m.Coprime h) :=
              fun hc => h2 ⟨hc.2.2, (hiff.mpr hc.2.1).1⟩
            rw [ite_eq_right h3, ite_eq_left h1, ite_eq_right h2, mul_zero, zero_mul]
        · have h3 : ¬ (rOf t ∣ m ∧ d ^ 2 * eOf t ∣ q * m - h ∧ m.Coprime h) :=
            fun hc => h1 ⟨hc.1, (hiff.mpr hc.2.1).2⟩
          rw [ite_eq_right h3, ite_eq_right h1, mul_zero]
      · rw [← Finset.sum_filter]
        have hset : T.filter (fun t => rOf t ∣ m ∧ eOf t ∣ q * m - h) =
            (S m).powerset.filter (fun t => t.card ≤ 2 * R) := by
          ext t; simp only [mem_filter, mem_powerset, T, S]
          constructor
          · rintro ⟨⟨htU, htc⟩, hdvd⟩
            exact ⟨fun x hxt => mem_filter.mpr ⟨htU hxt, (ht_props t htU).2.2.2.2.2 m |>.mp hdvd x hxt⟩, htc⟩
          · rintro ⟨htS, htc⟩
            have htU : t ⊆ U := fun x hx => (mem_filter.mp (htS hx)).1
            exact ⟨⟨htU, htc⟩, (ht_props t htU).2.2.2.2.2 m |>.mpr fun x hx => (mem_filter.mp (htS hx)).2⟩
        rw [hset]
    have hlhs_rew :
        (∑ m ∈ Ioc N₁ N₂, if m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ q * m - h)
            then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) =
        ∑ m ∈ Ioc N₁ N₂, (if m.Coprime h ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) *
          (if S m = ∅ then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun m _ => ?_
      have hiff : ((∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ q * m - h)) ↔ S m = ∅ := by
        dsimp only [S, U]; rw [Finset.filter_eq_empty_iff]
        constructor
        · rintro ⟨h1, h2⟩ x hx
          rcases mem_union.mp hx with h1' | h2'
          · obtain ⟨p, hp, rfl⟩ := mem_image.mp h1'; simpa using h1 p hp
          · obtain ⟨p, hp, rfl⟩ := mem_image.mp h2'; simpa using h2 p hp
        · intro hall
          refine ⟨fun p hp => ?_, fun p hp => ?_⟩
          · have := hall (x := (false, p)) (mem_union_left _ (mem_image.mpr ⟨p, hp, rfl⟩)); simpa using this
          · have := hall (x := (true, p)) (mem_union_right _ (mem_image.mpr ⟨p, hp, rfl⟩)); simpa using this
      by_cases hc : m.Coprime h ∧ d ^ 2 ∣ q * m - h
      · by_cases hw : (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ q * m - h)
        · have hS0 : S m = ∅ := hiff.mp hw
          have hall : m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ q * m - h) :=
            ⟨hc.1, hc.2, hw.1, hw.2⟩
          rw [ite_eq_left hall, ite_eq_left hc, ite_eq_left hS0, mul_one]
        · have hne : S m ≠ ∅ := mt hiff.mpr hw
          have hnot : ¬ (m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ q * m - h)) :=
            fun h => hw ⟨h.2.2.1, h.2.2.2⟩
          rw [ite_eq_right hnot, ite_eq_left hc, ite_eq_right hne, mul_zero]
      · have hnot : ¬ (m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ q * m - h)) :=
          fun h => hc ⟨h.1, h.2.1⟩
        rw [ite_eq_right hnot, ite_eq_right hc, zero_mul]
    rw [hlhs_rew, hmain_rew, ← sum_sub_distrib]
    calc |∑ m ∈ Ioc N₁ N₂, ((if m.Coprime h ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) *
              (if S m = ∅ then (1 : ℝ) else 0) -
            (if m.Coprime h ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) *
              ∑ t ∈ (S m).powerset.filter (fun t => t.card ≤ 2 * R), (-1 : ℝ) ^ t.card)|
        ≤ ∑ m ∈ Ioc N₁ N₂,
            |(if m.Coprime h ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) *
              ((if S m = ∅ then (1 : ℝ) else 0) -
                ∑ t ∈ (S m).powerset.filter (fun t => t.card ≤ 2 * R), (-1 : ℝ) ^ t.card)| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun m _ => by congr 1; ring))
      _ ≤ ∑ m ∈ Ioc N₁ N₂, if d ^ 2 ∣ q * m - h then (((S m).powersetCard (2 * R + 1)).card : ℝ) else 0 := by
          refine sum_le_sum fun m _ => ?_
          rw [abs_mul]
          by_cases hd2 : d ^ 2 ∣ q * m - h
          · rw [ite_eq_left hd2]
            have hμ1 : |if m.Coprime h ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| ≤ 1 := by
              split_ifs
              · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (q * m - h) / d ^ 2)
              · simp
            exact (mul_le_mul hμ1 (bonferroni_even_liouv (S m) R) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          · simp [hd2]
      _ = ∑ t ∈ U.powersetCard (2 * R + 1),
            (((Ioc N₁ N₂).filter (fun m => rOf t ∣ m ∧ d ^ 2 * eOf t ∣ q * m - h)).card : ℝ) := by
          have hcard_eq : ∀ m : ℕ,
              (if d ^ 2 ∣ q * m - h then (((S m).powersetCard (2 * R + 1)).card : ℝ) else 0) =
              ∑ t ∈ U.powersetCard (2 * R + 1), if rOf t ∣ m ∧ d ^ 2 * eOf t ∣ q * m - h then (1 : ℝ) else 0 := fun m => by
            by_cases hd2 : d ^ 2 ∣ q * m - h
            · rw [ite_eq_left hd2, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
              congr 2; ext t; simp only [mem_filter, mem_powersetCard, S]
              constructor
              · rintro ⟨htS, htc⟩
                have htU : t ⊆ U := fun x hx => (mem_filter.mp (htS hx)).1
                have hdvd := (ht_props t htU).2.2.2.2.2 m |>.mpr fun x hx => (mem_filter.mp (htS hx)).2
                exact ⟨⟨htU, htc⟩, hdvd.1, (hd2_dvd_iff t htU m).mp ⟨hd2, hdvd.2⟩⟩
              · rintro ⟨⟨htU, htc⟩, hr, hde⟩
                have hdvd : rOf t ∣ m ∧ eOf t ∣ q * m - h := ⟨hr, ((hd2_dvd_iff t htU m).mpr hde).2⟩
                exact ⟨fun x hx => mem_filter.mpr ⟨htU hx, (ht_props t htU).2.2.2.2.2 m |>.mp hdvd x hx⟩, htc⟩
            · rw [ite_eq_right hd2]; symm; refine sum_eq_zero fun t ht => ite_eq_right ?_
              rintro ⟨_, hde⟩; exact hd2 (dvd_trans (dvd_mul_right _ _) hde)
          simp_rw [hcard_eq]; rw [sum_comm]
          refine sum_congr rfl fun t _ => by rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have herr_le :
      ∑ t ∈ U.powersetCard (2 * R + 1),
        (((Ioc N₁ N₂).filter (fun m => rOf t ∣ m ∧ d ^ 2 * eOf t ∣ q * m - h)).card : ℝ) ≤
      ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) *
        ((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1) /
          ((2 * R + 1).factorial : ℝ) +
      ((U.powersetCard (2 * R + 1)).card : ℝ) := by
    have hU_sum : ∑ x ∈ U, (1 : ℝ) / (x.2 : ℝ) =
        (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) := by
      dsimp only [U]
      have hdisj : Disjoint (P₁.image (fun p => (false, p))) (P₂.image (fun p => (true, p))) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨p₁, _, rfl⟩ := mem_image.mp h1
        obtain ⟨p₂, _, h2'⟩ := mem_image.mp h2
        simp at h2'
      rw [sum_union hdisj, sum_image (fun _ _ _ _ h => by simpa using h),
        sum_image (fun _ _ _ _ h => by simpa using h)]
    calc ∑ t ∈ U.powersetCard (2 * R + 1),
            (((Ioc N₁ N₂).filter (fun m => rOf t ∣ m ∧ d ^ 2 * eOf t ∣ q * m - h)).card : ℝ)
        ≤ ∑ t ∈ U.powersetCard (2 * R + 1),
            (((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) * ((1 : ℝ) / ((∏ x ∈ t, x.2 : ℕ) : ℝ)) + 1) := by
          refine sum_le_sum fun t ht => ?_
          have htU := (mem_powersetCard.mp ht).1
          have hp := ht_props t htU
          have hde_pos : 1 ≤ d ^ 2 * eOf t := Nat.mul_pos (pow_pos hd 2) hp.2.1
          have hdeH : (d ^ 2 * eOf t).Coprime h := (hdH.pow_left 2).mul_left hp.2.2.2.1
          have hc := card_double_cong_Ioc_liouv q (rOf t) (d ^ 2 * eOf t) h N₁ N₂ hq hp.1 hde_pos hdeH hbound
          have hcast : ((rOf t * (d ^ 2 * eOf t) : ℕ) : ℝ) = ((d : ℝ) ^ 2) * ((∏ x ∈ t, x.2 : ℕ) : ℝ) := by
            rw [← hrOf_mul_eOf t]; push_cast; ring
          rw [hcast] at hc
          exact hc.trans_eq (by ring)
      _ = ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) *
            (∑ t ∈ U.powersetCard (2 * R + 1), (1 : ℝ) / ((∏ x ∈ t, x.2 : ℕ) : ℝ)) +
          ((U.powersetCard (2 * R + 1)).card : ℝ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
      _ ≤ ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) *
            ((∑ x ∈ U, (1 : ℝ) / (x.2 : ℝ)) ^ (2 * R + 1) / ((2 * R + 1).factorial : ℝ)) +
          ((U.powersetCard (2 * R + 1)).card : ℝ) := by
          gcongr; exact sum_powersetCard_prod_inv_val_liouv U Prod.snd (2 * R + 1)
      _ = _ := by rw [hU_sum]; ring
  have hmain_le :
      |mainSum| ≤ (T.card : ℝ) * C_qkb *
        ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
        ((q * N₂ + h : ℕ) : ℝ) ^ (76 / 100 : ℝ) := by
    dsimp only [mainSum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ T, |(-1 : ℝ) ^ t.card *
              ∑ m ∈ Ioc N₁ N₂, if rOf t ∣ m ∧ d ^ 2 * eOf t ∣ q * m - h ∧ m.Coprime h
                then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0|
        ≤ ∑ _t ∈ T, (C_qkb * ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
            ((q * N₂ + h : ℕ) : ℝ) ^ (76 / 100 : ℝ)) := by
          refine sum_le_sum fun t ht => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have htU : t ⊆ U := mem_powerset.mp (mem_filter.mp ht).1
          have htc : t.card ≤ 2 * R := (mem_filter.mp ht).2
          have hp := ht_props t htU
          have hqkb_t := hqkb q (rOf t) (eOf t) d h N₁ N₂ hq hp.1 hp.2.1 hd hh hqH hp.2.2.1 hp.2.2.2.1 hdH hN hbound
          have hre_le : ((rOf t : ℝ) * (eOf t : ℝ)) ≤ (z : ℝ) ^ (2 * R) := by
            have hnat : rOf t * eOf t ≤ z ^ (2 * R) := by
              rw [hrOf_mul_eOf t]
              calc ∏ x ∈ t, x.2 ≤ ∏ _x ∈ t, z := Finset.prod_le_prod fun x hx => by
                      rcases mem_union.mp (htU hx) with h1 | h2
                      · obtain ⟨p, hp1, rfl⟩ := mem_image.mp h1; exact hP₁_le p hp1
                      · obtain ⟨p, hp2, rfl⟩ := mem_image.mp h2; exact hP₂_le p hp2
                _ = z ^ t.card := by simp
                _ ≤ z ^ (2 * R) := Nat.pow_le_pow_right (by omega) htc
            exact_mod_cast hnat
          have hq0a : GoldbachQuasiRh.q0a (1 / 2 : ℝ) + 1 / 100 = 76 / 100 := by
            unfold GoldbachQuasiRh.q0a; norm_num
          rw [hq0a] at hqkb_t
          refine hqkb_t.trans ?_
          have hCnn : 0 ≤ C_qkb := by linarith
          have hmul_le : (q : ℝ) * (rOf t : ℝ) * (eOf t : ℝ) * (h : ℝ) ≤
              (q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ) := by
            calc (q : ℝ) * (rOf t : ℝ) * (eOf t : ℝ) * (h : ℝ)
                = (q : ℝ) * ((rOf t : ℝ) * (eOf t : ℝ)) * (h : ℝ) := by ring
              _ ≤ (q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ) := by gcongr
          gcongr
      _ = _ := by simp [mul_assoc]
  have htri : |∑ m ∈ Ioc N₁ N₂, if m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ q * m - h)
        then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| ≤
      |(∑ m ∈ Ioc N₁ N₂, if m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ q * m - h)
        then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) - mainSum| + |mainSum| := by
    have := abs_add_le
      ((∑ m ∈ Ioc N₁ N₂, if m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ q * m - h)
        then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) - mainSum) mainSum
    simpa only [sub_add_cancel] using this
  exact htri.trans (add_le_add (hdiff_le.trans herr_le) hmain_le)

end CU
end
