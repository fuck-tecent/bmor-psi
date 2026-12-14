import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionPrep1
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionPrep2


















namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter Complex
open scoped BigOperators Topology Classical ComplexConjugate

noncomputable section




def convSeq (K L : ℝ) (η lam : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L, if k * ℓ = n then η k * lam ℓ else 0


def sqfreeDyadic (E : ℝ) : Finset ℕ :=
  (dyadicIoc E).filter Squarefree

lemma mul_mem_Ioc_four {K L : ℝ} {k ℓ : ℕ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hk : k ∈ dyadicIoc K) (hℓ : ℓ ∈ dyadicIoc L) :
    k * ℓ ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊ := by
  have hk' := Finset.mem_Ioc.mp hk
  have hℓ' := Finset.mem_Ioc.mp hℓ
  have hk_gt : K < (k : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one K) (by exact_mod_cast Nat.lt_iff_add_one_le.mp hk'.1)
  have hℓ_gt : L < (ℓ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one L) (by exact_mod_cast Nat.lt_iff_add_one_le.mp hℓ'.1)
  have hk_le : (k : ℝ) ≤ 2 * K := (Nat.cast_le.mpr hk'.2).trans (Nat.floor_le (by linarith))
  have hℓ_le : (ℓ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr hℓ'.2).trans (Nat.floor_le (by linarith))
  refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
  · have hkl : K * L < ((k * ℓ : ℕ) : ℝ) := by push_cast; nlinarith
    have hfl : (⌊K * L⌋₊ : ℝ) ≤ K * L := Nat.floor_le (mul_nonneg hK hL)
    exact_mod_cast (lt_of_le_of_lt hfl hkl)
  · apply Nat.le_floor; push_cast; nlinarith

lemma convSeq_eq_zero_of_not_mem {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (η lam : ℕ → ℂ) {n : ℕ} (hn : n ∉ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊) :
    convSeq K L η lam n = 0 := by
  unfold convSeq
  apply Finset.sum_eq_zero; intro k hk
  apply Finset.sum_eq_zero; intro ℓ hℓ
  have hne : k * ℓ ≠ n := fun h => hn (h ▸ mul_mem_Ioc_four hK hL hk hℓ)
  simp [hne]

lemma convSeq_sum_eq {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (η lam : ℕ → ℂ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, convSeq K L η lam n * f n) =
      ∑ k ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L, η k * lam ℓ * f (k * ℓ) := by
  unfold convSeq
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k hk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ℓ hℓ
  have hmem := mul_mem_Ioc_four hK hL hk hℓ
  rw [Finset.sum_eq_single (k * ℓ)]
  · simp
  · intro n _ hne; simp [hne.symm]
  · intro hnot; exact False.elim (hnot hmem)

lemma convSeq_divisorBounded {K L B₀ : ℝ} (hK : 1 ≤ K) (_hL : 1 ≤ L) (hB₀ : 0 ≤ B₀)
    {η lam : ℕ → ℂ} (hη : DivisorBounded B₀ η) (hlam : DivisorBounded B₀ lam) :
    DivisorBounded (2 * B₀ + 1) (convSeq K L η lam) := by
  intro n hn1
  have hn0 : n ≠ 0 := by omega
  have htau1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn1
  have hrew : convSeq K L η lam n =
      ∑ k ∈ n.divisors, if k ∈ dyadicIoc K ∧ n / k ∈ dyadicIoc L then η k * lam (n / k) else 0 := by
    unfold convSeq
    have hinner : ∀ k ∈ dyadicIoc K,
        (∑ ℓ ∈ dyadicIoc L, if k * ℓ = n then η k * lam ℓ else 0) =
          if k ∣ n ∧ n / k ∈ dyadicIoc L then η k * lam (n / k) else 0 := by
      intro k hk
      have hk1 : 1 ≤ k := by
        have := (Finset.mem_Ioc.mp hk).1
        have hfl : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by norm_cast)
        omega
      by_cases hcond : k ∣ n ∧ n / k ∈ dyadicIoc L
      · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (n / k)]
        · simp only [Nat.mul_div_cancel' hcond.1, ↓reduceIte]
        · intro ℓ _ hne
          have hnm : k * ℓ ≠ n := fun hmul =>
            hne (Nat.mul_left_cancel (by omega : 0 < k) (hmul.trans (Nat.mul_div_cancel' hcond.1).symm))
          simp only [hnm, ↓reduceIte]
        · intro hnot; exact False.elim (hnot hcond.2)
      · simp only [hcond, ↓reduceIte]
        apply Finset.sum_eq_zero; intro ℓ hℓ
        have hnm : k * ℓ ≠ n := fun hmul => by
          apply hcond
          refine ⟨⟨ℓ, hmul.symm⟩, ?_⟩
          rwa [← hmul, Nat.mul_div_cancel_left ℓ (by omega : 0 < k)]
        simp only [hnm, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner]
    have h1 : (∑ k ∈ dyadicIoc K, if k ∣ n ∧ n / k ∈ dyadicIoc L then η k * lam (n / k) else 0) =
        ∑ k ∈ dyadicIoc K ∩ n.divisors, if n / k ∈ dyadicIoc L then η k * lam (n / k) else 0 := by
      rw [← Finset.sum_subset Finset.inter_subset_left]
      · apply Finset.sum_congr rfl; intro k hk
        have hdvd : k ∣ n := (Nat.mem_divisors.mp (Finset.mem_inter.mp hk).2).1
        simp only [hdvd, true_and]
      · intro k hk hnot
        have hnd : ¬ (k ∣ n) := fun hd => hnot (Finset.mem_inter.mpr ⟨hk, Nat.mem_divisors.mpr ⟨hd, hn0⟩⟩)
        simp only [hnd, false_and, ↓reduceIte]
    have h2 : (∑ k ∈ n.divisors, if k ∈ dyadicIoc K ∧ n / k ∈ dyadicIoc L then η k * lam (n / k) else 0) =
        ∑ k ∈ dyadicIoc K ∩ n.divisors, if n / k ∈ dyadicIoc L then η k * lam (n / k) else 0 := by
      rw [← Finset.sum_subset Finset.inter_subset_right]
      · apply Finset.sum_congr rfl; intro k hk
        have hkK : k ∈ dyadicIoc K := (Finset.mem_inter.mp hk).1
        simp only [hkK, true_and]
      · intro k hk hnot
        have hnk : k ∉ dyadicIoc K := fun hK' => hnot (Finset.mem_inter.mpr ⟨hK', hk⟩)
        simp only [hnk, false_and, ↓reduceIte]
    rw [h1, h2]
  rw [hrew]
  calc ‖∑ k ∈ n.divisors, if k ∈ dyadicIoc K ∧ n / k ∈ dyadicIoc L then η k * lam (n / k) else 0‖
      ≤ ∑ k ∈ n.divisors, ‖if k ∈ dyadicIoc K ∧ n / k ∈ dyadicIoc L then η k * lam (n / k) else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ n.divisors, ((n.divisors.card : ℝ) ^ (2 * B₀)) := by
        apply Finset.sum_le_sum; intro k hk
        split_ifs
        · have hdvd : k ∣ n := (Nat.mem_divisors.mp hk).1
          have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hdvd (by omega)
          have hnk1 : 1 ≤ n / k := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hk1
          have hsub1 : k.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn0 hdvd
          have hsub2 : (n / k).divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn0 (Nat.div_dvd_of_dvd hdvd)
          have h1 : ‖η k‖ ≤ (n.divisors.card : ℝ) ^ B₀ :=
            (hη k hk1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card hsub1)) hB₀)
          have h2 : ‖lam (n / k)‖ ≤ (n.divisors.card : ℝ) ^ B₀ :=
            (hlam (n / k) hnk1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card hsub2)) hB₀)
          rw [norm_mul]
          calc ‖η k‖ * ‖lam (n / k)‖
              ≤ (n.divisors.card : ℝ) ^ B₀ * (n.divisors.card : ℝ) ^ B₀ :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = (n.divisors.card : ℝ) ^ (2 * B₀) := by
                rw [← Real.rpow_add (by linarith : (0 : ℝ) < (n.divisors.card : ℝ)), two_mul]
        · rw [norm_zero]; positivity
    _ = (n.divisors.card : ℝ) * (n.divisors.card : ℝ) ^ (2 * B₀) := by simp
    _ = (n.divisors.card : ℝ) ^ (2 * B₀ + 1) := by
        rw [Real.rpow_add_one (by linarith : (n.divisors.card : ℝ) ≠ 0), mul_comm]

lemma convSeq_roughSupported {K L z : ℝ} {η lam : ℕ → ℂ}
    (hη : RoughSupported z η) (hlam : RoughSupported z lam) :
    RoughSupported z (convSeq K L η lam) := by
  intro n hne p hp hpn
  have hex : ∃ k ∈ dyadicIoc K, ∃ ℓ ∈ dyadicIoc L, k * ℓ = n ∧ η k ≠ 0 ∧ lam ℓ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    unfold convSeq
    apply Finset.sum_eq_zero; intro k hk
    apply Finset.sum_eq_zero; intro ℓ hℓ
    split_ifs with hmul
    · have h0 := hall k hk ℓ hℓ hmul
      by_cases h1 : η k = 0
      · simp [h1]
      · simp [h0 h1]
    · rfl
  obtain ⟨k, _, ℓ, _, rfl, hηk, hlamℓ⟩ := hex
  rcases hp.dvd_mul.mp hpn with hpk | hpℓ
  · exact hη k hηk p hp hpk
  · exact hlam ℓ hlamℓ p hp hpℓ


lemma sqfreeDyadic_card_ge {E : ℝ} (hE : 1 ≤ E) :
    E / 200 ≤ ((sqfreeDyadic E).card : ℝ) := by
  by_cases hE200 : E < 200
  · have hfl1 : 1 ≤ ⌊E⌋₊ := Nat.le_floor (by norm_cast)
    obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊E⌋₊ (by omega)
    have hmem : p ∈ sqfreeDyadic E := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle.trans ?_⟩, hp.squarefree⟩
      apply Nat.le_floor
      have := Nat.floor_le (by linarith : 0 ≤ E)
      push_cast; linarith
    have hcard1 : 1 ≤ (sqfreeDyadic E).card := Finset.card_pos.mpr ⟨p, hmem⟩
    have h1 : (1 : ℝ) ≤ ((sqfreeDyadic E).card : ℝ) := by exact_mod_cast hcard1
    linarith
  · push Not at hE200
    set a := ⌊E⌋₊
    set b := ⌊2 * E⌋₊
    set S := Nat.sqrt b
    have ha_le : (a : ℝ) ≤ E := Nat.floor_le (by linarith)
    have ha_gt : E - 1 < (a : ℝ) := by linarith [Nat.lt_floor_add_one E]
    have hb_le : (b : ℝ) ≤ 2 * E := Nat.floor_le (by linarith)
    have hb_gt : 2 * E - 1 < (b : ℝ) := by linarith [Nat.lt_floor_add_one (2 * E)]
    have hab : a ≤ b := Nat.floor_mono (by linarith)
    have hba_ge : E - 1 ≤ ((b - a : ℕ) : ℝ) := by rw [Nat.cast_sub hab]; linarith
    have hba_le : ((b - a : ℕ) : ℝ) ≤ E + 1 := by rw [Nat.cast_sub hab]; linarith
    have hS_sq : S * S ≤ b := Nat.sqrt_le b
    have hS_le : (S : ℝ) ≤ E / 10 := by
      have h1 : ((S : ℝ)) ^ 2 ≤ 2 * E := by
        have : ((S * S : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hS_sq
        push_cast at this; nlinarith
      nlinarith
    have hcard_mul : ∀ m : ℕ, 1 ≤ m →
        (((Finset.Ioc a b).filter (fun n => m ∣ n)).card : ℝ) ≤
          ((b - a : ℕ) : ℝ) / (m : ℝ) + 1 := by
      intro m hm
      have hsub : (Finset.Ioc a b).filter (fun n => m ∣ n) ⊆
          (Finset.Ioc (a / m) (b / m)).image (fun j => m * j) := by
        intro n hn
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hnI
        refine Finset.mem_image.mpr ⟨n / m, Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hle⟩,
          Nat.mul_div_cancel' hdvd⟩
        by_contra hle'
        push Not at hle'
        have : n ≤ a := calc
          n = m * (n / m) := (Nat.mul_div_cancel' hdvd).symm
          _ ≤ m * (a / m) := Nat.mul_le_mul_left m hle'
          _ ≤ a := Nat.mul_div_le a m
        omega
      have hc1 : ((Finset.Ioc a b).filter (fun n => m ∣ n)).card ≤ b / m - a / m := by
        calc _ ≤ ((Finset.Ioc (a / m) (b / m)).image (fun j => m * j)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Ioc (a / m) (b / m)).card := Finset.card_image_le
          _ = b / m - a / m := Nat.card_Ioc _ _
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hdiv_le : (b / m : ℕ) * m ≤ b := Nat.div_mul_le_self b m
      have hdiv_gt : a < (a / m + 1) * m := by
        have := Nat.div_add_mod a m
        have := Nat.mod_lt a (by omega : 0 < m)
        nlinarith
      have hsub_le : a / m ≤ b / m := Nat.div_le_div_right hab
      have hreal : ((b / m - a / m : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / (m : ℝ) + 1 := by
        rw [Nat.cast_sub hsub_le, Nat.cast_sub hab]
        have h1 : ((b / m : ℕ) : ℝ) * (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast hdiv_le
        have h2 : (a : ℝ) < (((a / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hdiv_gt
        have h3 : ((b / m : ℕ) : ℝ) - ((a / m : ℕ) : ℝ) - 1 ≤ ((b : ℝ) - (a : ℝ)) / (m : ℝ) := by
          rw [le_div_iff₀ hmpos]; nlinarith
        linarith
      exact (Nat.cast_le.mpr hc1).trans hreal
    have hnon_cov : (dyadicIoc E).filter (fun n => ¬ Squarefree n) ⊆
        (Finset.Icc 2 S).biUnion (fun k => (Finset.Ioc a b).filter (fun n => k * k ∣ n)) := by
      intro n hn
      obtain ⟨hnI, hnsf⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hnI).1
        have : 1 ≤ a := Nat.le_floor (by norm_cast)
        omega
      have hsq : ∃ k : ℕ, 2 ≤ k ∧ k * k ∣ n := by
        by_contra hall
        push Not at hall
        apply hnsf
        intro d hd
        by_contra hnu
        have hd2 : 2 ≤ d := by
          rcases Nat.eq_zero_or_pos d with rfl | hdpos
          · simp at hd; omega
          · by_contra hdlt
            have : d = 1 := by omega
            subst this; exact hnu isUnit_one
        exact hall d hd2 hd
      obtain ⟨k, hk2, hkdvd⟩ := hsq
      have hkle : k ≤ S := Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega) hkdvd).trans (Finset.mem_Ioc.mp hnI).2)
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkle⟩,
        Finset.mem_filter.mpr ⟨hnI, hkdvd⟩⟩
    have hnon_card : (((dyadicIoc E).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
        ((b - a : ℕ) : ℝ) * (25 / 36 : ℝ) + (S : ℝ) := by
      have h1 : (((dyadicIoc E).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
          ∑ k ∈ Finset.Icc 2 S, (((Finset.Ioc a b).filter (fun n => k * k ∣ n)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hnon_cov).trans Finset.card_biUnion_le
      have h2 : (∑ k ∈ Finset.Icc 2 S, (((Finset.Ioc a b).filter (fun n => k * k ∣ n)).card : ℝ)) ≤
          ∑ k ∈ Finset.Icc 2 S, (((b - a : ℕ) : ℝ) / ((k * k : ℕ) : ℝ) + 1) := by
        apply Finset.sum_le_sum; intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        exact hcard_mul (k * k) (by nlinarith)
      have hsum_inv : (∑ k ∈ Finset.Icc 2 S, (1 : ℝ) / ((k * k : ℕ) : ℝ)) ≤ 25 / 36 := by
        have hS4 : 4 ≤ S := Nat.le_sqrt.mpr (by
          have : 400 ≤ b := Nat.le_floor (by norm_cast; linarith)
          omega)
        have hsplit : Finset.Icc 2 S = {2, 3} ∪ Finset.Icc 4 S := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [hsplit, Finset.sum_union (by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
          have := (Finset.mem_Icc.mp hk2).1; omega)]
        have h23 : (∑ k ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / ((k * k : ℕ) : ℝ)) = 1 / 4 + 1 / 9 := by
          rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]; norm_num
        have h4S : (∑ k ∈ Finset.Icc 4 S, (1 : ℝ) / ((k * k : ℕ) : ℝ)) ≤ 1 / 3 := by
          have htele : ∀ n : ℕ, 3 ≤ n →
              (∑ k ∈ Finset.Icc 4 n, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ))) =
                1 / 3 - 1 / (n : ℝ) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ m hm ih =>
              have hIcc : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnotmem : m + 1 ∉ Finset.Icc 4 m := by simp
              rw [hIcc, Finset.sum_insert hnotmem, ih]
              simp only [Nat.add_sub_cancel]; ring
          have hstep : (∑ k ∈ Finset.Icc 4 S, (1 : ℝ) / ((k * k : ℕ) : ℝ)) ≤
              ∑ k ∈ Finset.Icc 4 S, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
            apply Finset.sum_le_sum; intro k hk
            have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
            have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by
              have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
              linarith
            rw [hkm1_eq]
            have hsub_id : (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
              field_simp; ring
            rw [hsub_id]
            push_cast
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          have hS_nn : (0 : ℝ) ≤ 1 / (S : ℝ) := by positivity
          linarith [hstep, htele S (by omega)]
        rw [h23]; linarith
      calc (((dyadicIoc E).filter (fun n => ¬ Squarefree n)).card : ℝ)
          ≤ ∑ k ∈ Finset.Icc 2 S, (((b - a : ℕ) : ℝ) / ((k * k : ℕ) : ℝ) + 1) := h1.trans h2
        _ = ((b - a : ℕ) : ℝ) * (∑ k ∈ Finset.Icc 2 S, (1 : ℝ) / ((k * k : ℕ) : ℝ)) +
              ((Finset.Icc 2 S).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            simp only [div_eq_mul_inv, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((b - a : ℕ) : ℝ) * (25 / 36 : ℝ) + (S : ℝ) := by
            have hcardS : ((Finset.Icc 2 S).card : ℝ) ≤ (S : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast (by omega : S + 1 - 2 ≤ S)
            exact add_le_add (mul_le_mul_of_nonneg_left hsum_inv (Nat.cast_nonneg _)) hcardS
    have htot : (sqfreeDyadic E).card + ((dyadicIoc E).filter (fun n => ¬ Squarefree n)).card = b - a := by
      unfold sqfreeDyadic
      have hsum1 := Finset.sum_filter_add_sum_filter_not (dyadicIoc E) Squarefree (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum1
      exact hsum1.trans (Nat.card_Ioc a b)
    have htotR : ((sqfreeDyadic E).card : ℝ) =
        ((b - a : ℕ) : ℝ) - (((dyadicIoc E).filter (fun n => ¬ Squarefree n)).card : ℝ) := by
      have : ((sqfreeDyadic E).card : ℝ) + (((dyadicIoc E).filter (fun n => ¬ Squarefree n)).card : ℝ) =
          ((b - a : ℕ) : ℝ) := by exact_mod_cast htot
      linarith
    linarith




lemma totient_inv_mul_expand {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) :
    (((q * e : ℕ) : ℝ) / ((q * e).totient : ℝ)) =
      ((e : ℝ) / (e.totient : ℝ)) *
        ∑ d ∈ q.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime d e),
          (1 : ℝ) / (d.totient : ℝ) := by
  have hprod_id : ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) / (n.totient : ℝ)) = ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p.totient : ℝ)) := by
    intro n hn
    have htot := Nat.totient_eq_mul_prod_factors n
    have htotR : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      have hQ : (n.totient : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := htot
      have hR := congrArg (fun x : ℚ => (x : ℝ)) hQ
      simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, one_div] using hR
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hphi_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
    have hprod_ne : (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at htotR; linarith
    have hinv : (n : ℝ) / (n.totient : ℝ) = (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
      rw [htotR]
      field_simp [hn_pos.ne', hprod_ne]
    rw [hinv, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl; intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : 2 ≤ p := hpp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    rw [Nat.totient_prime hpp, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    field_simp
    ring
  rw [hprod_id (q * e) (Nat.mul_pos hq he), hprod_id e he]
  rw [Nat.primeFactors_mul (by omega) (by omega)]
  have hunion : q.primeFactors ∪ e.primeFactors = e.primeFactors ∪ (q.primeFactors \ e.primeFactors) := by
    ext p; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [hunion, Finset.prod_union disjoint_sdiff_self_right]
  congr 1
  set S := q.primeFactors \ e.primeFactors
  rw [Finset.prod_one_add]
  have hprod_tot : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) →
      (∏ p ∈ t, p).totient = ∏ p ∈ t, p.totient := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hpr
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      have hcop : Nat.Coprime p (∏ r ∈ s, r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hpp := hpr p (Finset.mem_insert_self p s)
        have hprr := hpr r (Finset.mem_insert_of_mem hr)
        have hne : p ≠ r := fun h => hps (h ▸ hr)
        exact (Nat.coprime_primes hpp hprr).mpr hne
      rw [Nat.totient_mul hcop, ih (fun r hr => hpr r (Finset.mem_insert_of_mem hr))]
  have hprod_sf : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) → Squarefree (∏ p ∈ t, p) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact squarefree_one
    | @insert p s hps ih =>
      intro hpr
      rw [Finset.prod_insert hps]
      have hpp := hpr p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime p (∏ r ∈ s, r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        exact (Nat.coprime_primes hpp (hpr r (Finset.mem_insert_of_mem hr))).mpr (fun h => hps (h ▸ hr))
      exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih (fun r hr => hpr r (Finset.mem_insert_of_mem hr))⟩
  have hprod_pf : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) → (∏ p ∈ t, p).primeFactors = t := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hpr
      rw [Finset.prod_insert hps]
      have hpp := hpr p (Finset.mem_insert_self p s)
      have hsne : (∏ r ∈ s, r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r hr => (hpr r (Finset.mem_insert_of_mem hr)).ne_zero
      rw [Nat.primeFactors_mul hpp.ne_zero hsne, hpp.primeFactors,
        ih (fun r hr => hpr r (Finset.mem_insert_of_mem hr))]
      simp
  refine Finset.sum_bij (fun t _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · intro t ht
    have hsub : t ⊆ S := Finset.mem_powerset.mp ht
    have hpr : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (hsub hp)).1
    have hdvd : (∏ p ∈ t, p) ∣ q := by
      have hsubq : t ⊆ q.primeFactors := fun p hp => (Finset.mem_sdiff.mp (hsub hp)).1
      exact (Finset.prod_dvd_prod_of_subset t q.primeFactors id hsubq).trans (Nat.prod_primeFactors_dvd q)
    have hcope : Nat.Coprime (∏ p ∈ t, p) e := by
      refine Nat.Coprime.prod_left fun p hp => ?_
      have hne_e : p ∉ e.primeFactors := (Finset.mem_sdiff.mp (hsub hp)).2
      exact (hpr p hp).coprime_iff_not_dvd.mpr fun hd =>
        hne_e (Nat.mem_primeFactors.mpr ⟨hpr p hp, hd, by omega⟩)
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hprod_sf t hpr, hcope⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have hpr1 : ∀ p ∈ t₁, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_powerset.mp ht₁ hp)).1
    have hpr2 : ∀ p ∈ t₂, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_powerset.mp ht₂ hp)).1
    rw [← hprod_pf t₁ hpr1, ← hprod_pf t₂ hpr2, heq]
  · intro d hd
    obtain ⟨hdd, hdsf, hdcop⟩ := Finset.mem_filter.mp hd
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hdd).1
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hdsf⟩
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans hdvd, by omega⟩, ?_⟩
    intro hpe
    have hpe' : p ∣ e := Nat.dvd_of_mem_primeFactors hpe
    have := Nat.dvd_gcd hpd hpe'
    rw [hdcop.gcd_eq_one] at this
    exact hpp.not_dvd_one this
  · intro t ht
    have hpr : ∀ p ∈ t, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_powerset.mp ht hp)).1
    rw [hprod_tot t hpr, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    simp only [one_div]



theorem poisson_ap_bump_finset_any_pow (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (M : ℝ), 0 < M →
      ∀ (N : ℕ), 3 * M ≤ (N : ℝ) → ∀ (H : ℕ),
        ‖(∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => (d : ℤ) ∣ ((m : ℤ) - a)),
            SwitchSqrt.bumpC ((m : ℝ) / M)) -
          ((M / (d : ℝ) : ℝ) : ℂ) *
            (SwitchSqrt.bumpHat 0 +
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
                SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
                  SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)))‖ ≤
          C * ((d : ℝ) / (((H : ℝ) + 1) * M)) ^ K := by
  obtain ⟨C_dec, hCdec, hdec⟩ := SwitchSqrt.bumpHat_decay (K + 2)
  refine ⟨8 * C_dec, by positivity, ?_⟩
  intro d hd a M hM N hN H
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set α : ℝ := M / (d : ℝ)
  have hα : 0 < α := div_pos hM hdpos
  rw [poisson_ap_bump_exact_finset d hd a M hM N hN]
  let f : ℤ → ℂ := fun h =>
    SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) * SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))
  let F : Finset ℤ := Finset.Icc (-(H : ℤ)) (H : ℤ)
  have hf_norm : ∀ h : ℤ, ‖f h‖ ≤ C_dec / (1 + |(h : ℝ)| * α) ^ (K + 2) := by
    intro h
    dsimp [f]
    rw [norm_mul, SwitchSqrt.norm_eC, mul_one]
    have h1 := hdec ((h : ℝ) * M / (d : ℝ))
    have habs : |(h : ℝ) * M / (d : ℝ)| = |(h : ℝ)| * α := by
      dsimp [α]; rw [mul_div_assoc, abs_mul, abs_of_pos hα]
    rwa [habs] at h1
  have hF_sum : (SwitchSqrt.bumpHat 0 + ∑ h ∈ F.erase 0, f h) = ∑ h ∈ F, f h := by
    have h0mem : (0 : ℤ) ∈ F := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hf0 : f 0 = SwitchSqrt.bumpHat 0 := by simp [f, SwitchSqrt.eC]
    rw [← hf0, Finset.add_sum_erase F f h0mem]
  have hsm_base : Summable (fun h : ℤ => (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) := by
    have hpos_min : 0 < min 1 α := lt_min zero_lt_one hα
    have hint : Summable (fun n : ℕ => (1 : ℝ) / ((1 : ℝ) + (n : ℝ) ^ 2)) := by
      have h2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
        simp
      have h0 : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {0}) (fun n hn => by
          have hne : n ≠ 0 := by simpa using hn
          simp [hne])
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h2.add h0)
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
        have hle : (1 : ℝ) / (1 + (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        simp only [hn0, ↓reduceIte, add_zero]
        exact hle
    have hz : Summable (fun h : ℤ => (1 : ℝ) / ((1 : ℝ) + (h : ℝ) ^ 2)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨by simpa using hint, ?_⟩
      simpa [neg_sq] using hint
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun h => ?_) (hz.mul_left (1 / (min 1 α) ^ 2))
    have hsq : (min 1 α) ^ 2 * (1 + (h : ℝ) ^ 2) ≤ (1 + |(h : ℝ)| * α) ^ 2 := by
      have hm1 : min 1 α ≤ 1 := min_le_left _ _
      have hma : min 1 α ≤ α := min_le_right _ _
      have h2 : (min 1 α) * |(h : ℝ)| ≤ |(h : ℝ)| * α := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hma (abs_nonneg _)
      have hsq1 : (min 1 α) ^ 2 ≤ 1 := by nlinarith
      have hsq2 : (min 1 α) ^ 2 * (h : ℝ) ^ 2 ≤ (|(h : ℝ)| * α) ^ 2 := by
        rw [← sq_abs (h : ℝ), ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h2 2
      have hcross : 0 ≤ 2 * (|(h : ℝ)| * α) := by positivity
      nlinarith
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) hsq
  have hsm_norm : Summable (fun h : ℤ => ‖f h‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_) (hsm_base.mul_left C_dec)
    refine (hf_norm h).trans ?_
    have hge1 : (1 : ℝ) ≤ 1 + |(h : ℝ)| * α := by linarith [mul_nonneg (abs_nonneg (h : ℝ)) hα.le]
    have hpow : (1 + |(h : ℝ)| * α) ^ 2 ≤ (1 + |(h : ℝ)| * α) ^ (K + 2) :=
      pow_le_pow_right₀ hge1 (by omega)
    have hbase_pos : 0 < (1 + |(h : ℝ)| * α) ^ 2 := by positivity
    rw [div_eq_mul_inv, mul_one_div]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hbase_pos hpow) hCdec.le
  have hsm_f : Summable f := hsm_norm.of_norm
  rw [show (SwitchSqrt.bumpHat 0 + ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
        SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) * SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))) =
      ∑ h ∈ F, f h from hF_sum]
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
  have htail_eq : (∑' h : ℤ, f h) - (∑ h ∈ F, f h) = ∑' h : ℤ, if h ∈ F then (0 : ℂ) else f h := by
    have hsplit : (∑ h ∈ F, f h) + ∑' x : {h : ℤ // h ∉ F}, f x = ∑' h : ℤ, f h :=
      hsm_f.sum_add_tsum_compl
    have hcompl : (∑' x : {h : ℤ // h ∉ F}, f x) = ∑' h : ℤ, if h ∈ F then (0 : ℂ) else f h := by
      rw [← tsum_subtype_eq_of_support_subset (s := {h : ℤ | h ∉ F}) (f := fun h => if h ∈ F then (0 : ℂ) else f h)]
      · apply tsum_congr; intro x; simp [x.property]
      · intro h hh; simp only [Function.mem_support, ne_eq] at hh
        change h ∉ F
        intro hmem; exact hh (by simp only [hmem, ↓reduceIte])
    rw [← hsplit, add_sub_cancel_left, hcompl]
  rw [htail_eq]
  have htail_norm : ‖∑' h : ℤ, if h ∈ F then (0 : ℂ) else f h‖ ≤
      ∑' h : ℤ, if h ∈ F then (0 : ℝ) else ‖f h‖ := by
    refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_) hsm_norm
      split_ifs <;> [simp; exact le_rfl]
    · apply tsum_congr; intro h; split_ifs <;> simp

  have hsm_rhs : Summable (fun h : ℤ => if h ∈ F then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) :=
    Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity)
      (fun h => by split_ifs <;> [positivity; exact le_rfl]) hsm_base
  have h1d_scaled : α * (∑' h : ℤ, if h ∈ F then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) ≤ 2 := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_of_sum_le (hsm_rhs.mul_left α) fun s => ?_
    set N_s : ℕ := s.sup (fun h => h.natAbs)
    have hsub : s.filter (fun h => h ∉ F) ⊆
        (Finset.Icc 1 N_s).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc 1 N_s).image (fun k : ℕ => -(k : ℤ)) := by
      intro h hh
      obtain ⟨hs, hnotF⟩ := Finset.mem_filter.mp hh
      have hne0 : h ≠ 0 := fun h0 => hnotF (h0 ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hleN : h.natAbs ≤ N_s := Finset.le_sup (f := Int.natAbs) hs
      have hpos : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hne0
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      by_cases hgt : 0 < h
      · left; exact ⟨h.natAbs, ⟨hpos, hleN⟩, Int.natAbs_of_nonneg hgt.le⟩
      · right; exact ⟨h.natAbs, ⟨hpos, hleN⟩, by have := Int.ofNat_natAbs_of_nonpos (by omega : h ≤ 0); omega⟩
    have hstep1 : (∑ h ∈ s, α * (if h ∈ F then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2)) ≤
        2 * ∑ k ∈ Finset.Icc 1 N_s, α * ((1 : ℝ) / (1 + (k : ℝ) * α) ^ 2) := by
      have h1 : (∑ h ∈ s, α * (if h ∈ F then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2)) =
          ∑ h ∈ s.filter (fun h => h ∉ F), α * ((1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro h _; split_ifs <;> simp
      rw [h1]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
      have hdisj : Disjoint ((Finset.Icc 1 N_s).image (fun k : ℕ => (k : ℤ)))
          ((Finset.Icc 1 N_s).image (fun k : ℕ => -(k : ℤ))) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨k₂, hk2, heq⟩ := Finset.mem_image.mp hz2
        have := (Finset.mem_Icc.mp hk1).1; have := (Finset.mem_Icc.mp hk2).1; omega
      rw [Finset.sum_union hdisj,
          Finset.sum_image (g := fun k : ℕ => (k : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h),
          Finset.sum_image (g := fun k : ℕ => -(k : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h))]
      simp only [Int.cast_natCast, Int.cast_neg, abs_neg, Nat.abs_cast, two_mul]
      exact le_rfl
    have htele : (∑ k ∈ Finset.Icc 1 N_s, α * ((1 : ℝ) / (1 + (k : ℝ) * α) ^ 2)) ≤ 1 := by
      have hbij : (∑ k ∈ Finset.Icc 1 N_s, α * ((1 : ℝ) / (1 + (k : ℝ) * α) ^ 2)) =
          ∑ n ∈ Finset.range N_s, α * ((1 : ℝ) / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
        · intro k₁ hk1 k₂ hk2 h; have := Finset.mem_Icc.mp hk1; have := Finset.mem_Icc.mp hk2; omega
        · intro n hn; exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩, by omega⟩
        · intro k hk; have h1 := (Finset.mem_Icc.mp hk).1; rw [Nat.sub_add_cancel h1]
      rw [hbij]
      calc (∑ n ∈ Finset.range N_s, α * ((1 : ℝ) / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2))
          ≤ ∑ n ∈ Finset.range N_s, ((1 : ℝ) / (1 + (n : ℝ) * α) - 1 / (1 + ((n + 1 : ℕ) : ℝ) * α)) := by
            apply Finset.sum_le_sum; intro n _
            have hd1 : 0 < 1 + (n : ℝ) * α := by positivity
            have hd2 : 0 < 1 + ((n + 1 : ℕ) : ℝ) * α := by positivity
            have hsub_id : (1 : ℝ) / (1 + (n : ℝ) * α) - 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) =
                α / ((1 + (n : ℝ) * α) * (1 + ((n + 1 : ℕ) : ℝ) * α)) := by
              push_cast; field_simp; ring
            rw [hsub_id, mul_one_div]
            exact div_le_div_of_nonneg_left hα.le (by positivity) (by push_cast; nlinarith)
        _ = 1 / (1 + (0 : ℝ) * α) - 1 / (1 + (N_s : ℝ) * α) := by
            simpa using Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ) * α)) N_s
        _ ≤ 1 := by
            have : (0 : ℝ) ≤ 1 / (1 + (N_s : ℝ) * α) := by positivity
            simp only [zero_mul, add_zero, div_one]; linarith
    linarith
  have hpt : ∀ h : ℤ, (if h ∈ F then (0 : ℝ) else ‖f h‖) ≤
      (C_dec / (((H : ℝ) + 1) * α) ^ K) * (if h ∈ F then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) := by
    intro h
    split_ifs with hh
    · simp
    · have habs_ge : ((H : ℝ) + 1) ≤ |(h : ℝ)| := by
        simp only [F, Finset.mem_Icc, not_and_or, not_le] at hh
        rcases hh with hlt | hgt
        · have h1 : h ≤ -(H : ℤ) - 1 := by omega
          have hR : (h : ℝ) ≤ -((H : ℝ) + 1) := by
            have : (h : ℝ) ≤ ((-(H : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast h1
            push_cast at this; linarith
          rw [abs_of_nonpos (by linarith)]; linarith
        · have h1 : (H : ℤ) + 1 ≤ h := by omega
          have hR : (H : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast h1
          rw [abs_of_nonneg (by linarith)]; linarith
      have hbase_ge : ((H : ℝ) + 1) * α ≤ 1 + |(h : ℝ)| * α := by
        have := mul_le_mul_of_nonneg_right habs_ge hα.le; linarith
      have hpow_ge : (((H : ℝ) + 1) * α) ^ K ≤ (1 + |(h : ℝ)| * α) ^ K :=
        pow_le_pow_left₀ (by positivity) hbase_ge K
      refine (hf_norm h).trans ?_
      rw [pow_add, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (((H : ℝ) + 1) * α) ^ K * (1 + |(h : ℝ)| * α) ^ 2 ≤
          (1 + |(h : ℝ)| * α) ^ K * (1 + |(h : ℝ)| * α) ^ 2 :=
        mul_le_mul_of_nonneg_right hpow_ge (by positivity)
      nlinarith
  have hstep1 : (∑' h : ℤ, if h ∈ F then (0 : ℝ) else ‖f h‖) ≤
      (C_dec / (((H : ℝ) + 1) * α) ^ K) *
        ∑' h : ℤ, if h ∈ F then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2 := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hpt
      (Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity)
        (fun h => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hsm_norm)
      (hsm_rhs.mul_left _)
  have hα_inv : (((H : ℝ) + 1) * α)⁻¹ = (d : ℝ) / (((H : ℝ) + 1) * M) := by
    dsimp [α]; field_simp
  calc α * ‖∑' h : ℤ, if h ∈ F then (0 : ℂ) else f h‖
      ≤ α * ∑' h : ℤ, if h ∈ F then (0 : ℝ) else ‖f h‖ := mul_le_mul_of_nonneg_left htail_norm hα.le
    _ ≤ α * ((C_dec / (((H : ℝ) + 1) * α) ^ K) *
          ∑' h : ℤ, if h ∈ F then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) :=
        mul_le_mul_of_nonneg_left hstep1 hα.le
    _ = (C_dec / (((H : ℝ) + 1) * α) ^ K) *
          (α * ∑' h : ℤ, if h ∈ F then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) := by ring
    _ ≤ (C_dec / (((H : ℝ) + 1) * α) ^ K) * 2 := mul_le_mul_of_nonneg_left h1d_scaled (by positivity)
    _ ≤ 8 * C_dec * ((d : ℝ) / (((H : ℝ) + 1) * M)) ^ K := by
        rw [div_eq_mul_inv, ← inv_pow, hα_inv]
        have hnn : 0 ≤ C_dec * ((d : ℝ) / (((H : ℝ) + 1) * M)) ^ K := by positivity
        linarith



end
end Conjectures.Goldbach.Maynard11over21
