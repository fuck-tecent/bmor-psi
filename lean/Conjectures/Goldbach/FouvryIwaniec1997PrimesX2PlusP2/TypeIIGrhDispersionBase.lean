import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhPairAvgMain
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhSieveBounds

/-!
# Fouvry–Iwaniec (1997): Elementary Bias, Euler-Product & Prime-Count Bounds

Proves:
1. Exact telescoping bounds on `partialBias z` (`1/2 ≤ partialBias z ≤ 3/2`) and
   `sieveV1 z_sieve / sieveV0 z_sieve ≤ partialBias z0 * (z_sieve - 1) / (z_sieve - 2)`.
2. Reciprocal Euler-product bound `(π / 8) * sieveProdB z ≤ (π / 8) * sieveV0 z ≤ 1 / (log z - C)`
   (yielding both `sieveProdB_upper` for `BuchstabSieve` and `sieveV0 z ≤ 6 / log z`).
3. `oddEvenPrimes_card_upper` directly from `oddEvenPrimes_dvd_det_card_le` at `d = 1`.
-/

open scoped BigOperators Classical
open Filter Topology ArithmeticFunction GaussianChen

namespace FouvryIwaniec1997

/-! ### Section 1: Elementary Bounds on `partialBias`, `sieveV0`, `sieveV1`, `sieveProdB` -/

/-- Exact telescoping product `∏_{k = a}^{b-1} (1 - 1 / k^2) ≥ 1 - 1 / a` for `a ≥ 2`. -/
lemma prod_one_sub_inv_sq_ge (a b : ℕ) (ha : 2 ≤ a) :
    1 - 1 / (a : ℝ) ≤ ∏ k ∈ Finset.Ico a b, (1 - 1 / (k : ℝ) ^ 2) := by
  by_cases hab : b ≤ a
  · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have : 0 ≤ 1 / (a : ℝ) := by positivity
    linarith
  · have hlt : a < b := by omega
    have hexact : ∀ n : ℕ, a < n →
        ∏ k ∈ Finset.Ico a n, (1 - 1 / (k : ℝ) ^ 2) =
          (((a : ℝ) - 1) / (a : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hma : a < m
        · have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.prod_insert (by simp), ih hma]
          have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          have hm1 : (m : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
            linarith
          have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
          push_cast
          field_simp [hm0, hm1, ha0]; ring
        · have hmeq : m = a := by omega
          rw [hmeq]
          have hIco : Finset.Ico a (a + 1) = {a} := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
          rw [hIco, Finset.prod_singleton]
          have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
          push_cast
          field_simp [ha0]; ring
    rw [hexact b hlt]
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
    have hge1 : (1 : ℝ) ≤ (b : ℝ) / ((b : ℝ) - 1) := by
      rw [one_le_div (by linarith)]; linarith
    have hnn : 0 ≤ ((a : ℝ) - 1) / (a : ℝ) := div_nonneg (by
      have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith) ha_pos.le
    calc 1 - 1 / (a : ℝ) = (((a : ℝ) - 1) / (a : ℝ)) * 1 := by field_simp [ha_pos.ne']
      _ ≤ (((a : ℝ) - 1) / (a : ℝ)) * ((b : ℝ) / ((b : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hge1 hnn

private lemma prod_le_prod_nn {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self _ _)
    have h2 := hfg a (Finset.mem_insert_self _ _)
    have h3 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have h4 : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul h2 h4 h3 (h1.trans h2)

/-- Uniform bounds `1 / 2 ≤ partialBias z ≤ 3 / 2` for every `z : ℕ`. -/
lemma partialBias_bounds (z : ℕ) :
    (1 / 2 : ℝ) ≤ partialBias z ∧ partialBias z ≤ 3 / 2 := by
  have hloc_lo : ∀ p : ℕ, 5 ≤ p → 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ localBias p := by
    intro p hp
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hsq_pos : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hinv_nn : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    unfold localBias
    split_ifs with h1 h2
    · have : 0 ≤ 1 / ((p : ℝ) ^ 2 - 1) := div_nonneg (by norm_num) (by nlinarith)
      linarith
    · exact le_rfl
    · linarith
  have hloc_hi : ∀ p : ℕ, 3 ≤ p → localBias p ≤ (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hinv_eq : (1 - 1 / (p : ℝ) ^ 2)⁻¹ = 1 + 1 / ((p : ℝ) ^ 2 - 1) := by
      have hne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      rw [show (1 : ℝ) - 1 / (p : ℝ) ^ 2 = ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 by field_simp [hp0],
          inv_div]
      field_simp [hne]; ring
    rw [hinv_eq]
    have hpos : 0 ≤ 1 / ((p : ℝ) ^ 2 - 1) := div_nonneg (by norm_num) (by nlinarith)
    have hpos2 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    unfold localBias
    split_ifs <;> linarith
  have hloc_pos : ∀ p : ℕ, 3 ≤ p → 0 < localBias p := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    unfold localBias
    split_ifs with h1 h2
    · have : 0 < 1 / ((p : ℝ) ^ 2 - 1) := div_pos (by norm_num) (by nlinarith)
      linarith
    · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := h2.1.two_le; omega : 5 ≤ p)
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    · norm_num
  constructor
  · by_cases hz5 : z ≤ 5
    · have hcase : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
      rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [partialBias]; norm_num
      · simp [partialBias]; norm_num
      · simp [partialBias]; norm_num
      · simp [partialBias]; norm_num
      · have hIco : Finset.Ico 3 4 = {3} := by decide
        rw [partialBias, hIco, Finset.prod_singleton]
        have h3p : Nat.Prime 3 := by decide
        simp [localBias, h3p]; norm_num
      · have hIco : Finset.Ico 3 5 = {3, 4} := by decide
        rw [partialBias, hIco, Finset.prod_pair (by decide)]
        have h3p : Nat.Prime 3 := by decide
        have h4np : ¬ Nat.Prime 4 := by decide
        simp [localBias, h3p, h4np]; norm_num
    · have hz5' : 5 < z := by omega
      have hsplit : Finset.Ico 3 z = insert 3 (insert 4 (Finset.Ico 5 z)) := by
        ext p; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [partialBias, hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have h3v : localBias 3 = 9 / 8 := by
        have h3p : Nat.Prime 3 := by decide
        simp [localBias, h3p]; norm_num
      have h4v : localBias 4 = 1 := by
        have h4np : ¬ Nat.Prime 4 := by decide
        simp [localBias, h4np]
      rw [h3v, h4v, one_mul]
      have htail : (3 / 4 : ℝ) ≤ ∏ p ∈ Finset.Ico 5 z, localBias p := by
        have h1 : (3 / 4 : ℝ) ≤ ∏ k ∈ Finset.Ico 4 (z - 1), (1 - 1 / (k : ℝ) ^ 2) := by
          have := prod_one_sub_inv_sq_ge 4 (z - 1) (by norm_num)
          have h34 : (3 / 4 : ℝ) = 1 - 1 / (4 : ℝ) := by norm_num
          rw [h34]; exact this
        have hshift : ∏ k ∈ Finset.Ico 4 (z - 1), (1 - 1 / (k : ℝ) ^ 2) =
            ∏ p ∈ Finset.Ico 5 z, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
          refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
          · intro k1 _ k2 _ h; omega
          · intro p hp; simp only [Finset.mem_Ico] at hp
            exact ⟨p - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
          · intro k _; push_cast; ring_nf
        rw [hshift] at h1
        refine h1.trans (prod_le_prod_nn _ _ _ ?_ ?_)
        · intro p hp
          have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hp).1
          have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
          linarith
        · intro p hp; exact hloc_lo p (Finset.mem_Ico.1 hp).1
      linarith
  · unfold partialBias
    have h1 : ∏ p ∈ Finset.Ico 3 z, localBias p ≤
        ∏ p ∈ Finset.Ico 3 z, (1 - 1 / (p : ℝ) ^ 2)⁻¹ :=
      prod_le_prod_nn _ _ _ (fun p hp => (hloc_pos p (Finset.mem_Ico.1 hp).1).le)
        (fun p hp => hloc_hi p (Finset.mem_Ico.1 hp).1)
    rw [Finset.prod_inv_distrib] at h1
    have h2 : (2 / 3 : ℝ) ≤ ∏ p ∈ Finset.Ico 3 z, (1 - 1 / (p : ℝ) ^ 2) := by
      have := prod_one_sub_inv_sq_ge 3 z (by norm_num)
      have h23 : (2 / 3 : ℝ) = 1 - 1 / (3 : ℝ) := by norm_num
      rw [h23]; exact this
    have h3 : (∏ p ∈ Finset.Ico 3 z, (1 - 1 / (p : ℝ) ^ 2))⁻¹ ≤ 3 / 2 := by
      rw [inv_le_iff_one_le_mul₀' (by linarith)]
      linarith
    exact h1.trans h3

lemma sieveV1_eq_sieveProdA (z : ℕ) : sieveV1 z = sieveProdA z := by
  unfold sieveV1 sieveProdA
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hlt, hpr, h4⟩; exact ⟨⟨by have := hpr.two_le; omega, hlt⟩, hpr, h4⟩
  · rintro ⟨⟨_, hlt⟩, hpr, h4⟩; exact ⟨hlt, hpr, h4⟩

lemma sieveProdB_le_sieveV0 (z : ℕ) : sieveProdB z ≤ sieveV0 z := by
  unfold sieveProdB sieveV0
  set P1 := (Finset.range z).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  set P3 := (Finset.range z).filter (fun q => Nat.Prime q ∧ q % 4 = 3)
  set P3s := (Finset.range z).filter (fun q => Nat.Prime q ∧ q % 4 = 3 ∧ q ^ 2 < z)
  have hsplit : (Finset.Ico 3 z).filter Nat.Prime = P1 ∪ P3 := by
    ext p; simp only [P1, P3, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨⟨h3, hlt⟩, hpr⟩
      rcases hpr.eq_two_or_odd with rfl | hodd
      · omega
      · by_cases h1 : p % 4 = 1
        · exact Or.inl ⟨hlt, hpr, h1⟩
        · exact Or.inr ⟨hlt, hpr, by omega⟩
    · rintro (⟨hlt, hpr, h1⟩ | ⟨hlt, hpr, h3⟩)
      · exact ⟨⟨by have := hpr.two_le; omega, hlt⟩, hpr⟩
      · exact ⟨⟨by have := hpr.two_le; omega, hlt⟩, hpr⟩
  have hdisj : Disjoint P1 P3 := by
    rw [Finset.disjoint_left]; intro p h1 h3
    simp only [P1, P3, Finset.mem_filter] at h1 h3; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hP1_eq : (∏ p ∈ P1, if p % 4 = 1 then ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 else 1 - 1 / (p : ℝ) ^ 2) =
      ∏ p ∈ P1, (1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have h4 := (Finset.mem_filter.1 hp).2.2
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.1 hp).2.1.ne_zero
    rw [if_pos h4]; field_simp [hp0]; ring
  have hP3_eq : (∏ q ∈ P3, if q % 4 = 1 then ((q : ℝ) - 1) ^ 2 / (q : ℝ) ^ 2 else 1 - 1 / (q : ℝ) ^ 2) =
      ∏ q ∈ P3, (1 - 1 / (q : ℝ) ^ 2) := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have h4 := (Finset.mem_filter.1 hq).2.2
    rw [if_neg (by omega)]
  rw [hP1_eq, hP3_eq]
  have hP1_nn : 0 ≤ ∏ p ∈ P1, (1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.1 hp).2.1.ne_zero
    rw [show 1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 by field_simp [hp0]; ring]
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hP1_nn
  have hsub : P3s ⊆ P3 := fun q hq => by
    simp only [P3s, P3, Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
  rw [← Finset.prod_sdiff hsub]
  have hrem_le1 : ∏ q ∈ P3 \ P3s, (1 - 1 / (q : ℝ) ^ 2) ≤ 1 := by
    have h := prod_le_prod_nn (P3 \ P3s) (fun q => 1 - 1 / (q : ℝ) ^ 2) (fun _ => 1)
      (fun q hq => by
        have hpr := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hq).1).2.1
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpr.two_le
        have : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith)
      (fun q _ => sub_le_self _ (by positivity))
    simpa using h
  have hP3s_nn : 0 ≤ ∏ q ∈ P3s, (1 - 1 / (q : ℝ) ^ 2) := Finset.prod_nonneg fun q hq => by
    have hpr := (Finset.mem_filter.1 hq).2.1
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpr.two_le
    have : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  calc (∏ q ∈ P3 \ P3s, (1 - 1 / (q : ℝ) ^ 2)) * ∏ q ∈ P3s, (1 - 1 / (q : ℝ) ^ 2)
      ≤ 1 * ∏ q ∈ P3s, (1 - 1 / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hrem_le1 hP3s_nn
    _ = ∏ q ∈ P3s, (1 - 1 / (q : ℝ) ^ 2) := one_mul _

/-- Ratio comparison `sieveV1 z_sieve / sieveV0 z_sieve ≤ partialBias z0 * (z_sieve - 1) / (z_sieve - 2)`. -/
lemma sieveV1_div_sieveV0_le_partialBias (z_sieve z0 : ℕ) (hz : 5 ≤ z_sieve) (hzz : z_sieve ≤ z0) :
    sieveV1 z_sieve / sieveV0 z_sieve ≤
      partialBias z0 * (((z_sieve : ℝ) - 1) / ((z_sieve : ℝ) - 2)) := by
  have hV0_pos : 0 < sieveV0 z_sieve := sieveV0_pos z_sieve
  have hpb_pos : 0 < partialBias z_sieve := by linarith [(partialBias_bounds z_sieve).1]
  have hstep1 : sieveV1 z_sieve / sieveV0 z_sieve ≤ partialBias z_sieve := by
    rw [sieveV1_eq_sieveProdA, ← partialBias_mul_sieveProdB, div_le_iff₀ hV0_pos]
    exact mul_le_mul_of_nonneg_left (sieveProdB_le_sieveV0 z_sieve) hpb_pos.le
  have hsplit : partialBias z0 = partialBias z_sieve * ∏ p ∈ Finset.Ico z_sieve z0, localBias p := by
    unfold partialBias
    have hU : Finset.Ico 3 z0 = Finset.Ico 3 z_sieve ∪ Finset.Ico z_sieve z0 := by
      ext p; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hD : Disjoint (Finset.Ico 3 z_sieve) (Finset.Ico z_sieve z0) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hU, Finset.prod_union hD]
  have htail : ((z_sieve : ℝ) - 2) / ((z_sieve : ℝ) - 1) ≤ ∏ p ∈ Finset.Ico z_sieve z0, localBias p := by
    have hz1 : 2 ≤ z_sieve - 1 := by omega
    have h1 := prod_one_sub_inv_sq_ge (z_sieve - 1) (z0 - 1) hz1
    have hrew1 : 1 - 1 / ((z_sieve - 1 : ℕ) : ℝ) = ((z_sieve : ℝ) - 2) / ((z_sieve : ℝ) - 1) := by
      have hz5 : (5 : ℝ) ≤ (z_sieve : ℝ) := by exact_mod_cast hz
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      field_simp [(show (z_sieve : ℝ) - 1 ≠ 0 by linarith)]; ring
    rw [hrew1] at h1
    have hshift : ∏ k ∈ Finset.Ico (z_sieve - 1) (z0 - 1), (1 - 1 / (k : ℝ) ^ 2) =
        ∏ p ∈ Finset.Ico z_sieve z0, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro k1 _ k2 _ h; omega
      · intro p hp; simp only [Finset.mem_Ico] at hp
        exact ⟨p - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · intro k _; push_cast; ring_nf
    rw [hshift] at h1
    refine h1.trans (prod_le_prod_nn _ _ _ ?_ ?_)
    · intro p hp
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ico.1 hp).1; omega : 5 ≤ p)
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    · intro p hp
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ico.1 hp).1; omega : 5 ≤ p)
      have hinv_nn : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      unfold localBias
      split_ifs with h_1 h_2
      · have : 0 ≤ 1 / ((p : ℝ) ^ 2 - 1) := div_nonneg (by norm_num) (by nlinarith)
        linarith
      · exact le_rfl
      · linarith
  have hz5 : (5 : ℝ) ≤ (z_sieve : ℝ) := by exact_mod_cast hz
  have hstep2 : partialBias z_sieve ≤ partialBias z0 * (((z_sieve : ℝ) - 1) / ((z_sieve : ℝ) - 2)) := by
    have hmul : partialBias z_sieve * (((z_sieve : ℝ) - 2) / ((z_sieve : ℝ) - 1)) ≤ partialBias z0 := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left htail hpb_pos.le
    have hpos : 0 < ((z_sieve : ℝ) - 1) / ((z_sieve : ℝ) - 2) := div_pos (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hmul hpos.le
    have hcancel : partialBias z_sieve * (((z_sieve : ℝ) - 2) / ((z_sieve : ℝ) - 1)) *
        (((z_sieve : ℝ) - 1) / ((z_sieve : ℝ) - 2)) = partialBias z_sieve := by
      field_simp [(show (z_sieve : ℝ) - 1 ≠ 0 by linarith), (show (z_sieve : ℝ) - 2 ≠ 0 by linarith)]
    linarith
  exact hstep1.trans hstep2

/-- Exact identity `∏_{π primary odd prime, gnorm π < z} (1 - 1 / gnorm π) = sieveV0 z`. -/
lemma prod_primary_one_sub_inv_eq_sieveV0 (z : ℕ) (hz : 2 ≤ z) :
    ∏ π ∈ (gPrimaryPrimes (z - 1)).filter (fun π => 5 ≤ gnorm π),
      (1 - 1 / (gnorm π : ℝ)) = sieveV0 z := by
  set P := (gPrimaryPrimes (z - 1)).filter (fun π => 5 ≤ gnorm π)
  set P1 := (Finset.range z).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  set P3s := (Finset.range z).filter (fun q => Nat.Prime q ∧ q % 4 = 3 ∧ q ^ 2 < z)
  set P_split := P.filter (fun π => Nat.Prime (gnorm π))
  set P_inert := P.filter (fun π => ¬ Nat.Prime (gnorm π))
  have hP_union : P = P_split ∪ P_inert := by
    ext π; simp only [P_split, P_inert, Finset.mem_union, Finset.mem_filter]; tauto
  have hP_disj : Disjoint P_split P_inert := by
    rw [Finset.disjoint_left]; intro π h1 h2
    simp only [P_split, P_inert, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  rw [hP_union, Finset.prod_union hP_disj]
  unfold sieveV0
  congr 1
  · have hmaps : ∀ π ∈ P_split, gnorm π ∈ P1 := by
      intro π hπ
      rcases Finset.mem_filter.1 hπ with ⟨hπP, hpr⟩
      rcases Finset.mem_filter.1 hπP with ⟨hπg, hgn5⟩
      rcases mem_gPrimaryPrimes.1 hπg with ⟨hπpp, hgn_le⟩
      rcases primaryPrime_dichotomy hπpp with h2 | ⟨_, h4⟩ | ⟨q, hq, _, hqeq⟩
      · rw [h2, gnorm_gOnePlusI] at hgn5; omega
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpr, h4⟩
      · exfalso
        have hq2 : gnorm π = q ^ 2 := by rw [hqeq, gnorm_natCast]
        rw [hq2] at hpr
        have hd := hpr.eq_one_or_self_of_dvd q (dvd_pow_self q (by norm_num))
        have := hq.two_le; rcases hd with h1 | h2 <;> nlinarith
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun p hp => ?_
    rcases Finset.mem_filter.1 hp with ⟨hlt, hpr, h4⟩
    have hlt' : p < z := Finset.mem_range.1 hlt
    have hp5 : 5 ≤ p := by have := hpr.two_le; omega
    have hfib_eq : P_split.filter (fun π => gnorm π = p) =
        (gPrimaryPrimes p).filter (fun π => gnorm π = p) := by
      ext π; simp only [P_split, P, Finset.mem_filter, mem_gPrimaryPrimes]
      constructor
      · rintro ⟨⟨⟨⟨hπpp, _⟩, _⟩, _⟩, hgn⟩; exact ⟨⟨hπpp, hgn.le⟩, hgn⟩
      · rintro ⟨⟨hπpp, _⟩, hgn⟩; exact ⟨⟨⟨⟨hπpp, by omega⟩, by omega⟩, by rw [hgn]; exact hpr⟩, hgn⟩
    rw [hfib_eq]
    have hconst : ∀ π ∈ (gPrimaryPrimes p).filter (fun π => gnorm π = p),
        1 - 1 / (gnorm π : ℝ) = 1 - 1 / (p : ℝ) := fun π hπ => by rw [(Finset.mem_filter.1 hπ).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, card_primaryPrimes_with_gnorm_split hpr h4]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    field_simp [hp0]; ring
  · refine Finset.prod_bij (fun π _ => Nat.sqrt (gnorm π)) ?_ ?_ ?_ ?_
    · intro π hπ
      rcases Finset.mem_filter.1 hπ with ⟨hπP, hnpr⟩
      rcases Finset.mem_filter.1 hπP with ⟨hπg, hgn5⟩
      rcases mem_gPrimaryPrimes.1 hπg with ⟨hπpp, hgn_le⟩
      rcases primaryPrime_dichotomy hπpp with h2 | ⟨hpr, _⟩ | ⟨q, hq, hq3, hqeq⟩
      · rw [h2, gnorm_gOnePlusI] at hgn5; omega
      · exact False.elim (hnpr hpr)
      · have hgnq : gnorm π = q ^ 2 := by rw [hqeq, gnorm_natCast]
        rw [hgnq] at hgn_le
        rw [hgnq, Nat.sqrt_eq']
        have hq2lt : q ^ 2 < z := by omega
        have := hq.two_le
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by nlinarith), hq, hq3, hq2lt⟩
    · intro π1 hπ1 π2 hπ2 heq
      have hform : ∀ π ∈ P_inert, π = (Nat.sqrt (gnorm π) : GaussianInt) := fun π hπ => by
        rcases Finset.mem_filter.1 hπ with ⟨hπP, hnpr⟩
        rcases Finset.mem_filter.1 hπP with ⟨hπg, hgn5⟩
        rcases mem_gPrimaryPrimes.1 hπg with ⟨hπpp, _⟩
        rcases primaryPrime_dichotomy hπpp with h2 | ⟨hpr, _⟩ | ⟨q, _, _, hqeq⟩
        · rw [h2, gnorm_gOnePlusI] at hgn5; omega
        · exact False.elim (hnpr hpr)
        · have hgnq : gnorm π = q ^ 2 := by rw [hqeq, gnorm_natCast]
          rw [hgnq, Nat.sqrt_eq']; exact hqeq
      rw [hform π1 hπ1, hform π2 hπ2, heq]
    · intro q hq
      rcases Finset.mem_filter.1 hq with ⟨_, hqpr, hq3, hq2lt⟩
      refine ⟨(q : GaussianInt), ?_, by rw [gnorm_natCast, Nat.sqrt_eq']⟩
      haveI : Fact (Nat.Prime q) := ⟨hqpr⟩
      have hqpp : IsPrimaryPrime (q : GaussianInt) :=
        ⟨isPrimary_natCast hqpr.pos, GaussianInt.prime_of_nat_prime_of_mod_four_eq_three q hq3⟩
      have hqgn : gnorm (q : GaussianInt) = q ^ 2 := gnorm_natCast q
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨hqpp, by omega⟩, ?_⟩, ?_⟩
      · rw [hqgn]; have : 3 ≤ q := by have := hqpr.two_le; omega
        nlinarith
      · rw [hqgn]; intro hpr
        have hd := hpr.eq_one_or_self_of_dvd q (dvd_pow_self q (by norm_num))
        have := hqpr.two_le; rcases hd with h1 | h2 <;> nlinarith
    · intro π hπ
      rcases Finset.mem_filter.1 hπ with ⟨hπP, hnpr⟩
      rcases Finset.mem_filter.1 hπP with ⟨hπg, hgn5⟩
      rcases mem_gPrimaryPrimes.1 hπg with ⟨hπpp, _⟩
      rcases primaryPrime_dichotomy hπpp with h2 | ⟨hpr, _⟩ | ⟨q, _, _, hqeq⟩
      · rw [h2, gnorm_gOnePlusI] at hgn5; omega
      · exact False.elim (hnpr hpr)
      · have hgnq : gnorm π = q ^ 2 := by rw [hqeq, gnorm_natCast]
        rw [hgnq, Nat.sqrt_eq']; push_cast; rfl

/-- Elementary reciprocal Euler-product bound: `(π / 8) * log z - 60 ≤ (sieveV0 z)⁻¹` for `z ≥ 16`. -/
lemma sieveV0_inv_lower (z : ℕ) (hz : 16 ≤ z) :
    (Real.pi / 8) * Real.log (z : ℝ) - 60 ≤ (sieveV0 z)⁻¹ := by
  set P := (gPrimaryPrimes (z - 1)).filter (fun π => 5 ≤ gnorm π)
  set OddP := (gPrimaryBall (z - 1)).filter (fun α => gnorm α % 2 = 1)
  -- Step 1: ∑_{α ∈ OddP} 1 / gnorm α ≤ (sieveV0 z)⁻¹
  have heuler : ∑ α ∈ OddP, (1 : ℝ) / (gnorm α : ℝ) ≤ (sieveV0 z)⁻¹ := by
    rw [← prod_primary_one_sub_inv_eq_sieveV0 z (by omega), ← Finset.prod_inv_distrib]
    have hgeom : ∀ π ∈ P,
        ∑ k ∈ Finset.range (z + 1), (1 / (gnorm π : ℝ)) ^ k ≤ (1 - 1 / (gnorm π : ℝ))⁻¹ := by
      intro π hπ
      have hgn5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hπ).2
      set r : ℝ := 1 / (gnorm π : ℝ)
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r < 1 := by
        have : r ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hgn5
        linarith
      rw [geom_sum_eq hr1.ne, div_eq_mul_inv]
      have h1mr : 0 < 1 - r := by linarith
      have hrpow_nn : 0 ≤ r ^ (z + 1) := pow_nonneg hr0 _
      calc (r ^ (z + 1) - 1) * (r - 1)⁻¹ = (1 - r ^ (z + 1)) * (1 - r)⁻¹ := by
            have hne : r - 1 ≠ 0 := by linarith
            have hne' : 1 - r ≠ 0 := by linarith
            field_simp [hne, hne']; ring
        _ ≤ 1 * (1 - r)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 h1mr.le)
        _ = (1 - r)⁻¹ := one_mul _
    have hprod_le : ∏ π ∈ P, ∑ k ∈ Finset.range (z + 1), (1 / (gnorm π : ℝ)) ^ k ≤
        ∏ π ∈ P, (1 - 1 / (gnorm π : ℝ))⁻¹ :=
      prod_le_prod_nn _ _ _ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hgeom
    refine le_trans ?_ hprod_le
    rw [Finset.prod_sum]
    set E := P.pi (fun _ => Finset.range (z + 1))
    let φ : GaussianInt → ∀ π ∈ P, ℕ := fun α π _ => gVal α π
    have hφ_mem : ∀ α ∈ OddP, φ α ∈ E := by
      intro α hα
      rw [Finset.mem_pi]
      intro π hπ
      rcases Finset.mem_filter.1 hα with ⟨hαb, _⟩
      rcases mem_gPrimaryBall.1 hαb with ⟨hαp, hαle⟩
      have hα0 : α ≠ 0 := isPrimary_ne_zero hαp
      have hgnπ5 : 5 ≤ gnorm π := (Finset.mem_filter.1 hπ).2
      have hπpp : IsPrimaryPrime π := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hπ).1).1
      rw [Finset.mem_range]
      by_cases hmem : π ∈ gPrimeFactors α
      · have hgn_eq := gnorm_eq_prod_gPrimeFactors hα0
        have hdvd_gn : gnorm π ^ gVal α π ∣ gnorm α := by
          rw [hgn_eq]
          exact Finset.dvd_prod_of_mem (fun q => gnorm q ^ gVal α q) hmem
        have hle_gn : gnorm π ^ gVal α π ≤ gnorm α := Nat.le_of_dvd ((gnorm_pos_iff α).2 hα0) hdvd_gn
        have h2pow : gVal α π < 2 ^ gVal α π := Nat.lt_two_pow_self
        have hpow_le : 2 ^ gVal α π ≤ gnorm π ^ gVal α π := Nat.pow_le_pow_left (by omega) _
        have hlt_gn : gVal α π < gnorm α := lt_of_lt_of_le h2pow (hpow_le.trans hle_gn)
        dsimp only [φ]; omega
      · rw [show φ α π hπ = 0 from gVal_eq_zero_of_not_mem hα0 hπpp hmem]; omega
    have hφ_inj : ∀ α1 ∈ OddP, ∀ α2 ∈ OddP, φ α1 = φ α2 → α1 = α2 := by
      intro α1 h1 α2 h2 heq
      rcases Finset.mem_filter.1 h1 with ⟨h1b, h1odd⟩
      rcases Finset.mem_filter.1 h2 with ⟨h2b, h2odd⟩
      rcases mem_gPrimaryBall.1 h1b with ⟨h1p, h1le⟩
      rcases mem_gPrimaryBall.1 h2b with ⟨h2p, h2le⟩
      have h10 : α1 ≠ 0 := isPrimary_ne_zero h1p
      have h20 : α2 ≠ 0 := isPrimary_ne_zero h2p
      have hsubP : ∀ α, α ∈ OddP → gPrimeFactors α ⊆ P := fun α hα π hπ => by
        rcases Finset.mem_filter.1 hα with ⟨hαb, hαodd⟩
        rcases mem_gPrimaryBall.1 hαb with ⟨hαp, hαle⟩
        have hα0 : α ≠ 0 := isPrimary_ne_zero hαp
        rcases mem_gPrimeFactors.1 hπ with ⟨_, hπpp, hπdvd⟩
        have hgn_dvd : gnorm π ∣ gnorm α := gnorm_dvd_of_dvd hπdvd
        have hgn_le : gnorm π ≤ z - 1 := (Nat.le_of_dvd ((gnorm_pos_iff α).2 hα0) hgn_dvd).trans hαle
        have hgn_odd : gnorm π % 2 = 1 := by
          have h2nd : ¬ 2 ∣ gnorm π := fun h2 => by
            have := h2.trans hgn_dvd; omega
          omega
        have hgn5 : 5 ≤ gnorm π := by
          rcases primaryPrime_dichotomy hπpp with h2 | ⟨hpr, h4⟩ | ⟨q, hq, hq3, hqeq⟩
          · rw [h2, gnorm_gOnePlusI] at hgn_odd; omega
          · change gnorm π % 4 = 1 at h4; have := hpr.two_le; omega
          · rw [hqeq, gnorm_natCast]; change q % 4 = 3 at hq3; have : 3 ≤ q := by have := hq.two_le; omega
            nlinarith
        exact Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨hπpp, hgn_le⟩, hgn5⟩
      have hval_eq : ∀ π ∈ P, gVal α1 π = gVal α2 π := fun π hπ => by
        have := congrFun (congrFun heq π) hπ; exact this
      have hpf_eq : gPrimeFactors α1 = gPrimeFactors α2 := by
        ext π
        constructor
        · intro hπ
          have hπP := hsubP α1 h1 hπ
          have hπpp := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hπP).1).1
          have hpos1 : 0 < gVal α1 π := (gVal_pos_iff h10 hπpp.2).2 (mem_gPrimeFactors.1 hπ).2.2
          rw [hval_eq π hπP] at hpos1
          exact mem_gPrimeFactors.2 ⟨h20, hπpp, (gVal_pos_iff h20 hπpp.2).1 hpos1⟩
        · intro hπ
          have hπP := hsubP α2 h2 hπ
          have hπpp := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hπP).1).1
          have hpos2 : 0 < gVal α2 π := (gVal_pos_iff h20 hπpp.2).2 (mem_gPrimeFactors.1 hπ).2.2
          rw [← hval_eq π hπP] at hpos2
          exact mem_gPrimeFactors.2 ⟨h10, hπpp, (gVal_pos_iff h10 hπpp.2).1 hpos2⟩
      have hprod_eq : ∏ q ∈ gPrimeFactors α1, q ^ gVal α1 q = ∏ q ∈ gPrimeFactors α2, q ^ gVal α2 q := by
        rw [hpf_eq]
        refine Finset.prod_congr rfl fun q hq => ?_
        rw [hval_eq q (hsubP α2 h2 hq)]
      have hass : Associated α1 α2 := by
        have ha1 := associated_prod_gPrimeFactors α1 h10
        have ha2 := associated_prod_gPrimeFactors α2 h20
        rw [hprod_eq] at ha1
        exact ha1.trans ha2.symm
      exact primary_unique h1p h2p hass
    have hval_match : ∀ α ∈ OddP,
        (1 : ℝ) / (gnorm α : ℝ) = ∏ π ∈ P.attach, (1 / (gnorm π.1 : ℝ)) ^ (φ α π.1 π.2) := by
      intro α hα
      rcases Finset.mem_filter.1 hα with ⟨hαb, hαodd⟩
      rcases mem_gPrimaryBall.1 hαb with ⟨hαp, hαle⟩
      have hα0 : α ≠ 0 := isPrimary_ne_zero hαp
      have hsubP : gPrimeFactors α ⊆ P := fun π hπ => by
        rcases mem_gPrimeFactors.1 hπ with ⟨_, hπpp, hπdvd⟩
        have hgn_dvd : gnorm π ∣ gnorm α := gnorm_dvd_of_dvd hπdvd
        have hgn_le : gnorm π ≤ z - 1 := (Nat.le_of_dvd ((gnorm_pos_iff α).2 hα0) hgn_dvd).trans hαle
        have hgn_odd : gnorm π % 2 = 1 := by
          have h2nd : ¬ 2 ∣ gnorm π := fun h2 => by
            have := h2.trans hgn_dvd; omega
          omega
        have hgn5 : 5 ≤ gnorm π := by
          rcases primaryPrime_dichotomy hπpp with h2 | ⟨hpr, h4⟩ | ⟨q, hq, hq3, hqeq⟩
          · rw [h2, gnorm_gOnePlusI] at hgn_odd; omega
          · change gnorm π % 4 = 1 at h4; have := hpr.two_le; omega
          · rw [hqeq, gnorm_natCast]; change q % 4 = 3 at hq3; have : 3 ≤ q := by have := hq.two_le; omega
            nlinarith
        exact Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨hπpp, hgn_le⟩, hgn5⟩
      have h1 : ∏ π ∈ P.attach, (1 / (gnorm π.1 : ℝ)) ^ (φ α π.1 π.2) =
          ∏ π ∈ P, (1 / (gnorm π : ℝ)) ^ (gVal α π) := by
        dsimp only [φ]
        exact Finset.prod_attach P (fun π => (1 / (gnorm π : ℝ)) ^ (gVal α π))
      rw [h1]
      have h2 : ∏ π ∈ P, (1 / (gnorm π : ℝ)) ^ (gVal α π) =
          ∏ π ∈ gPrimeFactors α, (1 / (gnorm π : ℝ)) ^ (gVal α π) := by
        symm
        refine Finset.prod_subset hsubP fun π hπP hnot => ?_
        have hπpp := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hπP).1).1
        rw [gVal_eq_zero_of_not_mem hα0 hπpp hnot, pow_zero]
      rw [h2, gnorm_eq_prod_gPrimeFactors hα0]
      push_cast
      rw [one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun π _ => ?_
      rw [one_div, inv_pow]
    calc ∑ α ∈ OddP, (1 : ℝ) / (gnorm α : ℝ)
        = ∑ α ∈ OddP, ∏ π ∈ P.attach, (1 / (gnorm π.1 : ℝ)) ^ (φ α π.1 π.2) :=
            Finset.sum_congr rfl hval_match
      _ = ∑ e ∈ OddP.image φ, ∏ π ∈ P.attach, (1 / (gnorm π.1 : ℝ)) ^ (e π.1 π.2) := by
            symm; exact Finset.sum_image hφ_inj
      _ ≤ ∑ e ∈ E, ∏ π ∈ P.attach, (1 / (gnorm π.1 : ℝ)) ^ (e π.1 π.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hφ_mem)
              (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  -- Step 2: ∑_{w ∈ oddEvenBall (z - 1)} 1 / gnorm w ≤ 2 * ∑_{α ∈ OddP} 1 / gnorm α
  have htwo_to_one : ∑ w ∈ oddEvenBall (z - 1), (1 : ℝ) / (gnorm w : ℝ) ≤
      2 * ∑ α ∈ OddP, (1 : ℝ) / (gnorm α : ℝ) := by
    have hmaps : ∀ w ∈ oddEvenBall (z - 1), primary w ∈ OddP := by
      intro w hw
      rcases Finset.mem_filter.1 hw with ⟨hwB, h2w⟩
      have hpar := (two_dvd_sub_one_iff w).1 h2w
      have hw0 : w ≠ 0 := by intro h0; rw [h0] at hpar; simp at hpar
      have hgn_odd : gnorm w % 2 = 1 := by
        have hgn : (gnorm w : ℤ) = w.re ^ 2 + w.im ^ 2 := gnorm_eq_int w
        have hmod : (w.re ^ 2 + w.im ^ 2) % 2 = 1 := by
          rcases hpar with ⟨hr, hi⟩
          have hr2 : w.re ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hr]; norm_num
          have hi2 : w.im ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hi]; norm_num
          omega
        omega
      refine Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨isPrimary_primary hw0, ?_⟩, ?_⟩
      · rw [gnorm_primary]; exact mem_gBall.1 hwB
      · rw [gnorm_primary]; exact hgn_odd
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα => ?_
    have hconst : ∀ w ∈ (oddEvenBall (z - 1)).filter (fun w => primary w = α),
        (1 : ℝ) / (gnorm w : ℝ) = (1 : ℝ) / (gnorm α : ℝ) := fun w hw => by
      have hpw := (Finset.mem_filter.1 hw).2
      rw [← hpw, gnorm_primary]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    -- Fiber has cardinality ≤ 2: if primary w = α and primary w0 = α, then w = w0 ∨ w = -w0!
    set F := (oddEvenBall (z - 1)).filter (fun w => primary w = α)
    by_cases hne : F.Nonempty
    · obtain ⟨w0, hw0⟩ := hne
      have hsub2 : F ⊆ {w0, -w0} := by
        intro w hw
        have hass : Associated w w0 := associated_iff_primary_eq.2
          ((Finset.mem_filter.1 hw).2.trans (Finset.mem_filter.1 hw0).2.symm)
        rcases hass with ⟨u, hu⟩
        have hu_mem : (u : GaussianInt) ∈ gUnits := by
          have : IsUnit (u : GaussianInt) := u.isUnit
          exact (mem_gUnits_iff _).2 this
        have hpar_w := (two_dvd_sub_one_iff w).1 (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2
        have hpar_w0 := (two_dvd_sub_one_iff w0).1 (Finset.mem_filter.1 (Finset.mem_filter.1 hw0).1).2
        simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with h1 | h2 | h3 | h4
        · rw [h1, mul_one] at hu; exact Finset.mem_insert.2 (Or.inl hu)
        · rw [h2, mul_neg, mul_one] at hu
          have hneg : w = -w0 := by rw [← hu, neg_neg]
          exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 hneg))
        · exfalso
          have hre := congrArg Zsqrtd.re hu
          rw [h3] at hre
          simp only [gmul_re, gi] at hre
          omega
        · exfalso
          have hre := congrArg Zsqrtd.re hu
          have hgi : (-gi).re = 0 ∧ (-gi).im = -1 := ⟨rfl, rfl⟩
          rw [h4, gmul_re, hgi.1, hgi.2] at hre
          omega
      have hc : F.card ≤ ({w0, -w0} : Finset GaussianInt).card := Finset.card_le_card hsub2
      have hc2 : ({w0, -w0} : Finset GaussianInt).card ≤ 2 := Finset.card_le_two
      exact_mod_cast (hc.trans hc2)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; norm_num
  -- Step 3: Abel summation on ∑_{w ∈ oddEvenBall (z - 1)} 1 / gnorm w ≥ (π / 4) * log z - 120
  have habel : (Real.pi / 4) * Real.log (z : ℝ) - 120 ≤
      ∑ w ∈ oddEvenBall (z - 1), (1 : ℝ) / (gnorm w : ℝ) := by
    let B : ℕ → ℝ := fun n => ((oddEvenBall n).card : ℝ)
    have hB0 : B 0 = 0 := by
      simp only [B, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases Finset.mem_filter.1 hw with ⟨hwB, h2w⟩
      have hgn0 : gnorm w = 0 := Nat.le_zero.1 (mem_gBall.1 hwB)
      have hw0 : w = 0 := by
        by_contra hne; have := (gnorm_pos_iff w).2 hne; omega
      have := (two_dvd_sub_one_iff w).1 h2w
      rw [hw0] at this; simp at this
    have hdiff : ∀ n : ℕ, 1 ≤ n →
        (((oddEvenBall (z - 1)).filter (fun w => gnorm w = n)).card : ℝ) =
          if n ≤ z - 1 then B n - B (n - 1) else 0 := by
      intro n hn
      by_cases hle : n ≤ z - 1
      · rw [if_pos hle]
        have hsub : oddEvenBall (n - 1) ⊆ oddEvenBall n := fun w hw => by
          rcases Finset.mem_filter.1 hw with ⟨hwB, h2w⟩
          exact Finset.mem_filter.2 ⟨mem_gBall.2 ((mem_gBall.1 hwB).trans (by omega)), h2w⟩
        have hsdiff : (oddEvenBall (z - 1)).filter (fun w => gnorm w = n) =
            oddEvenBall n \ oddEvenBall (n - 1) := by
          ext w; simp only [oddEvenBall, Finset.mem_filter, Finset.mem_sdiff, mem_gBall]
          constructor
          · rintro ⟨⟨_, h2w⟩, hgn⟩
            exact ⟨⟨hgn.le, h2w⟩, fun h => by omega⟩
          · rintro ⟨⟨hgnn, h2w⟩, hnot⟩
            have hgn : gnorm w = n := by
              by_contra hne
              exact hnot ⟨by omega, h2w⟩
            exact ⟨⟨by omega, h2w⟩, hgn⟩
        rw [hsdiff]
        have hcard_eq : ((oddEvenBall n \ oddEvenBall (n - 1)).card : ℝ) + B (n - 1) = B n := by
          dsimp only [B]; exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
        linarith
      · rw [if_neg hle]; simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hle' := mem_gBall.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1
        have hgn := (Finset.mem_filter.1 hw).2; omega
    have hmaps_n : ∀ w ∈ oddEvenBall (z - 1), gnorm w ∈ Finset.Icc 1 (z - 1) := by
      intro w hw
      rcases Finset.mem_filter.1 hw with ⟨hwB, h2w⟩
      have hpar := (two_dvd_sub_one_iff w).1 h2w
      have hw0 : w ≠ 0 := by intro h0; rw [h0] at hpar; simp at hpar
      exact Finset.mem_Icc.2 ⟨(gnorm_pos_iff w).2 hw0, mem_gBall.1 hwB⟩
    have hsum_eq : ∑ w ∈ oddEvenBall (z - 1), (1 : ℝ) / (gnorm w : ℝ) =
        ∑ n ∈ Finset.Icc 1 (z - 1), (B n - B (n - 1)) * (1 / (n : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_n]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hconst : ∀ w ∈ (oddEvenBall (z - 1)).filter (fun w => gnorm w = n),
          (1 : ℝ) / (gnorm w : ℝ) = (1 : ℝ) / (n : ℝ) := fun w hw => by rw [(Finset.mem_filter.1 hw).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          hdiff n (Finset.mem_Icc.1 hn).1, if_pos (Finset.mem_Icc.1 hn).2]
    rw [hsum_eq]
    have hparts : ∑ n ∈ Finset.Icc 1 (z - 1), (B n - B (n - 1)) * (1 / (n : ℝ)) =
        B (z - 1) / ((z - 1 : ℕ) : ℝ) +
          ∑ n ∈ Finset.Icc 1 (z - 2), B n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
      have hab := abel_sum_diff B (fun n : ℕ => 1 / (n : ℝ)) (a := 1) (b := z - 1) (by omega) (by omega)
      -- Wait: abel_sum_diff uses Icc; prove directly by induction on k = z - 1!
      have hind : ∀ k : ℕ, 2 ≤ k →
          ∑ n ∈ Finset.Icc 1 k, (B n - B (n - 1)) * (1 / (n : ℝ)) =
            B k / (k : ℝ) + ∑ n ∈ Finset.Icc 1 (k - 1), B n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
        intro k hk
        induction k with
        | zero => omega
        | succ m ih =>
          by_cases hm2 : 2 ≤ m
          · have hIcc1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hIcc2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc1, Finset.sum_insert (by simp), ih hm2, Nat.add_sub_cancel, hIcc2,
                Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            ring
          · have hm1 : m = 1 := by omega
            subst hm1
            have h12 : Finset.Icc 1 2 = {1, 2} := by decide
            have h11 : Finset.Icc 1 1 = {1} := by decide
            rw [h12, Finset.sum_pair (by decide), Nat.add_sub_cancel, h11, Finset.sum_singleton]
            simp only [Nat.sub_self, hB0, sub_zero, Nat.add_sub_cancel]
            push_cast; ring
      exact hind (z - 1) (by omega)
    rw [hparts]
    have hB_nn : 0 ≤ B (z - 1) / ((z - 1 : ℕ) : ℝ) := by dsimp only [B]; positivity
    have hB_lo : ∀ n : ℕ, 1 ≤ n → (Real.pi / 4) * (n : ℝ) - 39 * Real.sqrt (n : ℝ) ≤ B n := by
      intro n hn
      have hcard := oddEvenBall_congruence_card n (d := 1) one_ne_zero isCoprime_one_right
      have hfilt : (oddEvenBall n).filter (fun w => (1 : GaussianInt) ∣ w) = oddEvenBall n := by
        ext w; simp
      rw [hfilt, gnorm_one, Nat.cast_one, div_one, div_one] at hcard
      have hlo := (abs_le.1 hcard).1
      have h1sq : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
      dsimp only [B]; linarith
    have hsum_lo : (Real.pi / 4) * (∑ n ∈ Finset.Icc 1 (z - 2), 1 / ((n + 1 : ℕ) : ℝ)) -
        39 * (∑ n ∈ Finset.Icc 1 (z - 2), 1 / ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
        ∑ n ∈ Finset.Icc 1 (z - 2), B n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hdiff_eq : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by linarith)]; ring
      have hdiff_nn : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by rw [hdiff_eq]; positivity
      have hstep := mul_le_mul_of_nonneg_right (hB_lo n hn1) hdiff_nn
      have hterm1 : (Real.pi / 4) * (n : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
          (Real.pi / 4) * (1 / ((n + 1 : ℕ) : ℝ)) := by
        rw [hdiff_eq]; field_simp [hn_pos.ne']
      have hterm2 : 39 * Real.sqrt (n : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
          39 * (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
        rw [hdiff_eq]
        have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
        have hrew : Real.sqrt (n : ℝ) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) =
            1 / (Real.sqrt (n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          field_simp [hn_pos.ne', hsq_pos.ne', (show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity)]
          nlinarith
        have hle : 1 / (Real.sqrt (n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤ 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          push_cast; nlinarith
        linarith
      linarith
    -- Harmonic sum ≥ log z - log 2 ≥ log z - 1
    have hharm : Real.log (z : ℝ) - 1 ≤ ∑ n ∈ Finset.Icc 1 (z - 2), 1 / ((n + 1 : ℕ) : ℝ) := by
      have htele : ∑ n ∈ Finset.Icc 1 (z - 2), (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) =
          Real.log (z : ℝ) - Real.log 2 := by
        have hind : ∀ k : ℕ, 1 ≤ k →
            ∑ n ∈ Finset.Icc 1 k, (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) =
              Real.log ((k + 2 : ℕ) : ℝ) - Real.log 2 := by
          intro k hk
          induction k with
          | zero => omega
          | succ m ih =>
            by_cases hm : 1 ≤ m
            · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp), ih hm]; ring
            · have hm0 : m = 0 := by omega
              subst hm0; simp; norm_num
        have := hind (z - 2) (by omega)
        rwa [show z - 2 + 2 = z by omega] at this
      have hlog_le : ∑ n ∈ Finset.Icc 1 (z - 2), (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) ≤
          ∑ n ∈ Finset.Icc 1 (z - 2), 1 / ((n + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hpos2.ne' hpos1.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
        have hsub : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hpos1.ne']; ring
        linarith
      linarith [Real.log_two_lt_d9]
    -- Error sum ∑ 1 / (n √n) ≤ 3
    have herr_sum : ∑ n ∈ Finset.Icc 1 (z - 2), 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 3 := by
      have hind : ∀ k : ℕ, 1 ≤ k →
          ∑ n ∈ Finset.Icc 1 k, 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 3 - 2 / Real.sqrt (k : ℝ) := by
        intro k hk
        induction k with
        | zero => omega
        | succ m ih =>
          by_cases hm : 1 ≤ m
          · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
            have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm_pos
            have hsm1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hm1_pos
            have hstep : 1 / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
                2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
              have hdiff_sq : Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) =
                  1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by
                have hne : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≠ 0 := by positivity
                rw [eq_div_iff hne]
                have h1 := Real.mul_self_sqrt hm1_pos.le
                have h2 := Real.mul_self_sqrt hm_pos.le
                push_cast at h1 ⊢; nlinarith
              have hrhs : 2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
                  2 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
                    (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by
                have hne1 : Real.sqrt (m : ℝ) ≠ 0 := hsm.ne'
                have hne2 : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := hsm1.ne'
                have hne3 : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≠ 0 := by positivity
                calc 2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ)
                    = 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) /
                        (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by field_simp [hne1, hne2]
                  _ = 2 * (1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) /
                        (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by rw [hdiff_sq]
                  _ = 2 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
                        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by field_simp [hne1, hne2, hne3]
              rw [hrhs]
              have hle_sm : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
                Real.sqrt_le_sqrt (by push_cast; linarith)
              have hden_le : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
                  (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
                  2 * (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
                have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
                  Real.mul_self_sqrt hm1_pos.le
                have h1 : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
                  nlinarith [hle_sm, hsq1]
                have h2 : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
                  linarith
                calc _ ≤ ((m + 1 : ℕ) : ℝ) * (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) :=
                      mul_le_mul h1 h2 (by positivity) (by positivity)
                  _ = _ := by ring
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith [ih hm]
          · have hm0 : m = 0 := by omega
            subst hm0; simp; norm_num
      have h1 := hind (z - 2) (by omega)
      have hpos : 0 ≤ 2 / Real.sqrt ((z - 2 : ℕ) : ℝ) := by positivity
      linarith
    have hpi4 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    nlinarith [Real.pi_pos]
  linarith

/-- Explicit upper bounds on `sieveV0 z` and `sieveProdB z` with exact constant `1.000` (zero `e^{-γ}`!). -/
lemma sieveProdB_upper :
    ∃ z_min : ℕ, 16 ≤ z_min ∧ ∀ z : ℕ, z_min ≤ z →
      (Real.pi / 8) * sieveV0 z ≤ 1 / (Real.log (z : ℝ) - 160) ∧
      (Real.pi / 8) * sieveProdB z ≤ 1 / (Real.log (z : ℝ) - 160) ∧
      sieveV0 z ≤ 6 / Real.log (z : ℝ) ∧
      (160 : ℝ) < Real.log (z : ℝ) := by
  have hev : ∀ᶠ x : ℝ in atTop, (400 : ℝ) ≤ Real.log x := by
    exact Real.tendsto_log_atTop.eventually (eventually_ge_atTop (400 : ℝ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let z_min : ℕ := max 16 ⌈X0⌉₊
  refine ⟨z_min, le_max_left _ _, fun z hz => ?_⟩
  have hz16 : 16 ≤ z := (le_max_left 16 ⌈X0⌉₊).trans hz
  have hlog400 : (400 : ℝ) ≤ Real.log (z : ℝ) :=
    hX0 (z : ℝ) (Nat.le_ceil X0 |>.trans (by exact_mod_cast (le_max_right 16 ⌈X0⌉₊).trans hz))
  have hinv := sieveV0_inv_lower z hz16
  have hV0_pos : 0 < sieveV0 z := sieveV0_pos z
  have hpi8_pos : 0 < Real.pi / 8 := by positivity
  have hden_pos : 0 < Real.log (z : ℝ) - 160 := by linarith
  have h60_le : 60 ≤ (Real.pi / 8) * 160 := by linarith [Real.pi_gt_three]
  have hinv2 : (Real.pi / 8) * (Real.log (z : ℝ) - 160) ≤ (sieveV0 z)⁻¹ := by linarith
  have hmain : (Real.pi / 8) * sieveV0 z ≤ 1 / (Real.log (z : ℝ) - 160) := by
    rw [le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hinv2 hV0_pos.le
    rw [mul_inv_cancel₀ hV0_pos.ne'] at hmul
    linarith
  have hB : (Real.pi / 8) * sieveProdB z ≤ 1 / (Real.log (z : ℝ) - 160) :=
    (mul_le_mul_of_nonneg_left (sieveProdB_le_sieveV0 z) hpi8_pos.le).trans hmain
  have hV0_6 : sieveV0 z ≤ 6 / Real.log (z : ℝ) := by
    have h1 : (Real.pi / 8) * sieveV0 z ≤ 2 / Real.log (z : ℝ) := by
      refine hmain.trans ?_
      rw [div_le_div_iff₀ hden_pos (by linarith)]
      linarith
    have hpi3 : (3 : ℝ) / 8 < Real.pi / 8 := by linarith [Real.pi_gt_three]
    have h2 : (3 / 8 : ℝ) * sieveV0 z ≤ 2 / Real.log (z : ℝ) := by nlinarith
    have h3 : (16 / 3 : ℝ) / Real.log (z : ℝ) ≤ 6 / Real.log (z : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (by linarith)
    have h4 : sieveV0 z ≤ (16 / 3 : ℝ) / Real.log (z : ℝ) := by
      have : (8 / 3 : ℝ) * (2 / Real.log (z : ℝ)) = (16 / 3 : ℝ) / Real.log (z : ℝ) := by ring
      linarith
    linarith
  exact ⟨hmain, hB, hV0_6, by linarith⟩

/-- Upper bound on `|oddEvenPrimes N0 N1|` directly from `oddEvenPrimes_dvd_det_card_le` at `d = 1`! -/
lemma oddEvenPrimes_card_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (N0 N1 : ℕ), 16 ≤ N0 → N0 < N1 →
      ((oddEvenPrimes N0 N1).card : ℝ) * Real.log (N0 : ℝ) ≤
        2 * ((N1 - N0 : ℕ) : ℝ) + C * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) := by
  obtain ⟨Csw, hCsw, hcard⟩ := oddEvenPrimes_dvd_det_card_le
  refine ⟨Csw, hCsw, fun N0 N1 hN0 hN01 => ?_⟩
  by_cases hne : (oddEvenPrimes N0 N1).Nonempty
  · obtain ⟨z1, hz1⟩ := hne
    have hlog2 : (2 : ℝ) ≤ Real.log (N0 : ℝ) := by
      have h16 : (16 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN0
      have hl16 : (2 : ℝ) ≤ Real.log 16 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
        push_cast; linarith [Real.log_two_gt_d9]
      exact hl16.trans (Real.log_le_log (by norm_num) h16)
    have h4le : 4 * ((1 : ℕ) : ℝ) ^ 2 ≤ (Real.log (N0 : ℝ)) ^ (13 : ℝ) := by
      calc 4 * ((1 : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (13 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (Real.log (N0 : ℝ)) ^ (13 : ℝ) := Real.rpow_le_rpow (by norm_num) hlog2 (by norm_num)
    have h1 := hcard N0 N1 1 z1 hN0 hN01 le_rfl squarefree_one rfl (by omega) h4le hz1
    have hfilt : (oddEvenPrimes N0 N1).filter
        (fun z2 => ((1 : ℕ) : ℤ) ∣ z1.re * z2.im - z1.im * z2.re) = oddEvenPrimes N0 N1 := by
      ext z2; simp
    rw [hfilt, Nat.totient_one, Nat.cast_one, Nat.cast_one, gPhi_one, Nat.cast_one, div_one, mul_one, mul_one] at h1
    exact h1
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero, zero_mul]
    have hlog_pos : 0 < Real.log (N0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N0))
    positivity

/-! ### Section 2: Single-Box Dispersion Bound (`dispersion_siftedBall`) -/

lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t); linarith
  have h1pos : 0 < 1 - t := by linarith
  have hinv : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ h1pos]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have h2 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_le_iff_one_le_mul₀' h1pos]
    nlinarith
  exact hinv.trans h2

lemma rpow_neg_log_eventually_lt (C ε : ℝ) (_hC : 0 < C) (hε : 0 < ε) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, C * (a * Real.log x) ^ (-b) ≤ ε := by
  have h1 : Tendsto (fun x : ℝ => a * Real.log x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha Real.tendsto_log_atTop
  have h2 : Tendsto (fun y : ℝ => y ^ b) atTop atTop := tendsto_rpow_atTop hb
  have h3 : Tendsto (fun x : ℝ => (a * Real.log x) ^ b) atTop atTop := h2.comp h1
  filter_upwards [h3.eventually (eventually_ge_atTop (C / ε)), h1.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hpos
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hpos b)]
  have := (div_le_iff₀ hε).1 hx
  linarith

lemma log_pow_div_rpow_eventually_lt (C ε : ℝ) (_hC : 0 < C) (hε : 0 < ε) (k : ℕ) (α : ℝ) (hα : 0 < α) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ k / x ^ α ≤ ε := by
  have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < α / ((k : ℝ) + 1) by positivity)
  have h2 := h1.bound (show (0 : ℝ) < 1 by norm_num)
  have h3 : Tendsto (fun x : ℝ => x ^ (α / ((k : ℝ) + 1))) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  filter_upwards [h2, eventually_ge_atTop (4 : ℝ), h3.eventually (eventually_ge_atTop (C / ε))] with x hx hx4 hbig
  have hxpos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (by positivity), one_mul] at hx
  have hpow : (Real.log x) ^ k ≤ (x ^ (α / ((k : ℝ) + 1))) ^ k := pow_le_pow_left₀ hlog_pos.le hx k
  rw [← Real.rpow_natCast (x ^ _) k, ← Real.rpow_mul hxpos.le] at hpow
  have hexp : α / ((k : ℝ) + 1) * (k : ℝ) + α / ((k : ℝ) + 1) = α := by
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  have hprod : x ^ (α / ((k : ℝ) + 1) * (k : ℝ)) * x ^ (α / ((k : ℝ) + 1)) = x ^ α := by
    rw [← Real.rpow_add hxpos, hexp]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hxpos α), ← hprod]
  have hCε : C ≤ ε * x ^ (α / ((k : ℝ) + 1)) := by
    have := (div_le_iff₀ hε).1 hbig; linarith
  have h1' : C * (Real.log x) ^ k ≤ (ε * x ^ (α / ((k : ℝ) + 1))) * x ^ (α / ((k : ℝ) + 1) * (k : ℝ)) :=
    mul_le_mul hCε hpow (by positivity) (by positivity)
  linarith


end FouvryIwaniec1997
