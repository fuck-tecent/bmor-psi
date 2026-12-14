import Conjectures.Goldbach.Anon03Single.AsDefs

/-!
SPDX-License-Identifier: Apache-2.0
The pool selection and mask calculation are adapted from Goldbach-Proofs
contributors, ChowlaLiouvilleUniformShifts.CuPool and
ChowlaTypicalLiouvilleCancellation. The prime-by-prime calculation below
uses the local multiplication law in Good.
-/

namespace ASingle
open Finset
open scoped Classical

noncomputable section

private lemma selected_mul {ε : ℝ} {H q : ℕ} {F σ : ℕ → ℂ} (hF : Good ε H F σ)
    (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ ∃ j < ChowlaPoolTypeI.poolB ε H, p ∈ ChowlaPoolTypeI.poolH ε H j)
    (hc : (∏ p ∈ s, p).Coprime q) :
    F ((∏ p ∈ s, p) * q) = twist σ (∏ p ∈ s, p) * F q := by
  rw [twist, Nat.primeFactors_prod (fun p hp => (hs p hp).1)]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨hprime, j, hj, hpj⟩ := hs p (mem_insert_self p s)
    rw [Finset.prod_insert hp, Nat.coprime_mul_iff_left] at hc
    have hd : p.Coprime (∏ r ∈ s, r) := by
      refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
      exact (Nat.coprime_primes hprime (hs r (mem_insert_of_mem hr)).1).mpr
        (fun h => hp (h.symm ▸ hr))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, mul_assoc,
      hF.mul j hj p hpj _ (hd.mul_right hc.1),
      ih (fun r hr => hs r (mem_insert_of_mem hr)) hc.2, mul_assoc]

private lemma masked_bd {ε : ℝ} {H : ℕ} {F σ : ℕ → ℂ} (hF : Good ε H F σ)
    (J Avoid : Finset ℕ) (n : ℕ) : ‖masked ε H F J Avoid n‖ ≤ 1 := by
  unfold masked
  split
  · exact hF.bd n
  · simp

lemma build_pool_data_of_3k {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {H h k : ℕ} (hH : 16 ≤ H) (hhdvd : h ∣ H) (hk : 1 ≤ k)
    (J : Finset ℕ) (hJ : J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k))
    (hMertens : ∀ j : ℕ,
      (1 / 4 : ℝ) ≤ (∑ p ∈ ChowlaPoolTypeI.poolH ε H j, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ ChowlaPoolTypeI.poolH ε H j, (1 : ℝ) / (p : ℝ)) ≤ 3) :
    ∃ (P : GoldbachQuasiRh.PrimePoolData k) (lam : Fin k → ℝ) (J_ram : Finset ℕ),
      J_ram ⊆ J ∧
      (∀ i : Fin k, ∃ j₀, P.pool i = ChowlaPoolTypeI.poolH ε H j₀) ∧
      (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) ∧
      (∀ i : Fin k, (1 / 4 : ℝ) ≤ P.V i ∧ P.V i ≤ 3) ∧
      (∀ i : Fin k, ∀ p ∈ P.pool i,
        p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) ∧
      (∀ i : Fin k, (Real.log (H : ℝ)) ^ (ε / 8) ≤ lam i) ∧
      (∀ i1 i2 : Fin k, i1 < i2 → 8 * lam i1 ≤ lam i2) ∧
      (∀ i : Fin k, ((P.pool i).card : ℝ) ≤ Real.exp (2 * lam i)) ∧
      (∀ i : Fin k, ∀ p ∈ P.pool i, Real.exp (lam i) ≤ (p : ℝ)) ∧
      (∀ (F σ : ℕ → ℂ), Good ε H F σ → ∀ (Avoid : Finset ℕ), Disjoint J Avoid →
        Extract P (masked ε H F J Avoid) σ (masked ε H F (J \ J_ram) Avoid)) := by
  rcases mem_powersetCard.mp hJ with ⟨hJsub, hJcard⟩
  let L_J := J.sort (· ≤ ·)
  have hlen : L_J.length = 3 * k := by dsimp [L_J]; rw [Finset.length_sort, hJcard]
  have _hL : 0 < L_J.length := by rw [hlen]; exact Nat.mul_pos (by decide) hk
  have hnd : L_J.Nodup := Finset.sort_nodup _ _
  have hpw : L_J.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hstrict : ∀ a b : ℕ, (ha : a < L_J.length) → (hb : b < L_J.length) → a < b → L_J[a] < L_J[b] := by
    intro a b ha hb hab
    have hle := List.pairwise_iff_getElem.mp hpw a b ha hb hab
    have hne : L_J[a] ≠ L_J[b] := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    omega
  have hstep3 : ∀ a b : ℕ, (ha : a < L_J.length) → (hb : b < L_J.length) → a + 3 ≤ b → L_J[a] + 3 ≤ L_J[b] := by
    intro a b ha hb hab
    have h1 : L_J[a] < L_J[a + 1]'(by omega) := hstrict a (a + 1) ha (by omega) (by omega)
    have h2 : L_J[a + 1]'(by omega) < L_J[a + 2]'(by omega) := hstrict (a + 1) (a + 2) (by omega) (by omega) (by omega)
    have h3 : L_J[a + 2]'(by omega) < L_J[b] := hstrict (a + 2) b (by omega) hb (by omega)
    omega
  let idx : Fin k → ℕ := fun i => L_J[3 * i.1]'(by have := i.2; omega)
  have hidx_mem : ∀ i : Fin k, idx i ∈ J := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (l := L_J) (n := 3 * i.1) (by have := i.2; omega))
  have hidx_ltB : ∀ i : Fin k, idx i < ChowlaPoolTypeI.poolB ε H := fun i =>
    mem_range.mp (hJsub (hidx_mem i))
  have hidx_inj : Function.Injective idx := by
    intro i1 i2 heq
    have h1 := (List.Nodup.getElem_inj_iff hnd).mp heq
    exact Fin.ext (by omega)
  have hidx_step : ∀ i1 i2 : Fin k, i1 < i2 → idx i1 + 3 ≤ idx i2 := fun i1 i2 hlt =>
    hstep3 (3 * i1.1) (3 * i2.1) (by have := i1.2; omega) (by have := i2.2; omega) (by have : i1.1 < i2.1 := hlt; omega)
  let P : GoldbachQuasiRh.PrimePoolData k :=
    { pool := fun i => ChowlaPoolTypeI.poolH ε H (idx i)
      V := fun i => ∑ p ∈ ChowlaPoolTypeI.poolH ε H (idx i), (1 : ℝ) / (p : ℝ)
      prime_mem := fun i p hp => (mem_filter.mp hp).2.1
      disjoint_pools := fun i1 i2 hne =>
        ChowlaPoolTypeI.poolH_disjoint (by omega) (fun heq => hne (hidx_inj heq))
      V_pos := fun i => by linarith [(hMertens (idx i)).1]
      V_mass_le_one := fun i => by
        set Vi : ℝ := ∑ p ∈ ChowlaPoolTypeI.poolH ε H (idx i), (1 : ℝ) / (p : ℝ)
        have hVi_pos : 0 < Vi := by linarith [(hMertens (idx i)).1]
        calc ∑ p ∈ ChowlaPoolTypeI.poolH ε H (idx i), (1 : ℝ) / (Vi * ((p : ℝ) + 1))
            ≤ ∑ p ∈ ChowlaPoolTypeI.poolH ε H (idx i), (1 : ℝ) / (Vi * (p : ℝ)) := by
              refine sum_le_sum fun p hp => ?_
              have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.1.pos
              exact one_div_le_one_div_of_le (mul_pos hVi_pos hp_pos) (by nlinarith)
          _ = (1 / Vi) * Vi := by
              rw [Finset.mul_sum]
              refine sum_congr rfl fun p _ => by ring
          _ = 1 := by field_simp [hVi_pos.ne'] }
  let lam : Fin k → ℝ := fun i => ChowlaPoolTypeI.poolBound ε H (idx i)
  let J_ram : Finset ℕ := univ.image idx
  have hJram_sub : J_ram ⊆ J := by
    intro j hj
    rcases mem_image.mp hj with ⟨i, _, rfl⟩
    exact hidx_mem i
  refine ⟨P, lam, J_ram, hJram_sub, fun i => ⟨idx i, rfl⟩,
    fun _ => rfl, fun i => hMertens (idx i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- pool bounds
    intro i p hp
    have hb := ChowlaPoolTypeI.poolH_mem_bounds hε0 hε1 hH (hidx_ltB i) hp
    exact ⟨hb.2.1.coprime_dvd_right hhdvd, hb.2.2.1, hb.2.2.2⟩
  · -- lam_lo
    intro i
    exact ChowlaPoolTypeI.poolBound_ge_lo hε0 (by omega) (idx i)
  · -- sep: 8 * lam i1 ≤ lam i2
    intro i1 i2 hlt
    dsimp only [lam]; unfold ChowlaPoolTypeI.poolBound
    have hL_nn : 0 ≤ (Real.log (H : ℝ)) ^ (ε / 8) :=
      Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))) _
    have hpow : (2 : ℝ) ^ (idx i1 + 3) ≤ (2 : ℝ) ^ (idx i2) :=
      pow_le_pow_right₀ (by norm_num) (hidx_step i1 i2 hlt)
    rw [pow_add] at hpow
    have h8 : 8 * (2 : ℝ) ^ idx i1 ≤ (2 : ℝ) ^ idx i2 := by linarith
    calc 8 * ((2 : ℝ) ^ idx i1 * (Real.log (H : ℝ)) ^ (ε / 8))
        = (8 * (2 : ℝ) ^ idx i1) * (Real.log (H : ℝ)) ^ (ε / 8) := by ring
      _ ≤ (2 : ℝ) ^ idx i2 * (Real.log (H : ℝ)) ^ (ε / 8) :=
          mul_le_mul_of_nonneg_right h8 hL_nn
  · -- card_lam
    intro i
    have hsub : P.pool i ⊆ Ioc ⌊Real.exp (lam i)⌋₊ ⌊Real.exp (2 * lam i)⌋₊ := filter_subset _ _
    have hcard : (P.pool i).card ≤ ⌊Real.exp (2 * lam i)⌋₊ := by
      calc (P.pool i).card ≤ (Ioc ⌊Real.exp (lam i)⌋₊ ⌊Real.exp (2 * lam i)⌋₊).card := card_le_card hsub
        _ = ⌊Real.exp (2 * lam i)⌋₊ - ⌊Real.exp (lam i)⌋₊ := Nat.card_Ioc _ _
        _ ≤ ⌊Real.exp (2 * lam i)⌋₊ := Nat.sub_le _ _
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (Real.exp_nonneg _))
  · -- lam_p
    intro i p hp
    have hlo := (mem_Ioc.mp (mem_filter.mp hp).1).1
    exact ((Nat.floor_lt (Real.exp_nonneg _)).mp hlo).le
  · intro F σ hF Avoid hDisj
    refine ⟨?_, masked_bd hF J Avoid, hF.weight, masked_bd hF (J \ J_ram) Avoid, ?_, ?_⟩
    · simp [masked, hF.zero]
    · intro v hFv i
      have hcond : (∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
          (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v) := by
        by_contra hn
        exact hFv (ite_eq_right hn)
      have hhit := hcond.1 (idx i) (hidx_mem i)
      obtain ⟨p, hp, hpv⟩ := (ChowlaPoolTypeI.hitH_iff_exists_poolH ε H (idx i) v).mp hhit
      exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hpv⟩⟩
    · intro a ha q _ haq
      rcases mem_image.mp ha with ⟨tup, htup, rfl⟩
      have hmem := Fintype.mem_piFinset.mp htup
      -- Every prime dividing a := ∏ i, tup i equals some tup i
      have hprime_dvd_a : ∀ p : ℕ, p.Prime → p ∣ (∏ i : Fin k, tup i) → ∃ i : Fin k, p = tup i := by
        intro p hp hpa
        obtain ⟨i, _, hi⟩ := ChowlaLiouvilleTop.nat_prime_dvd_finset_prod_top hp hpa
        exact ⟨i, (Nat.prime_dvd_prime_iff_eq hp (P.prime_mem i _ (hmem i))).mp hi⟩
      -- hitH for j ∉ J_ram is unaffected by a
      have hhit_off : ∀ j : ℕ, j ∉ J_ram →
          (ChowlaPoolTypeI.hitH ε H j ((∏ i : Fin k, tup i) * q) ↔ ChowlaPoolTypeI.hitH ε H j q) := by
        intro j hj
        simp_rw [ChowlaPoolTypeI.hitH_iff_exists_poolH]
        constructor
        · rintro ⟨p, hp, hpaq⟩
          have hpr := (mem_filter.mp hp).2.1
          rcases hpr.dvd_mul.mp hpaq with hpa | hpq
          · obtain ⟨i, rfl⟩ := hprime_dvd_a p hpr hpa
            have hne : j ≠ idx i := fun heq => hj (mem_image.mpr ⟨i, mem_univ i, heq.symm⟩)
            exact absurd (hmem i) (Finset.disjoint_left.mp (ChowlaPoolTypeI.poolH_disjoint (by omega) hne) hp)
          · exact ⟨p, hp, hpq⟩
        · rintro ⟨p, hp, hpq⟩
          exact ⟨p, hp, dvd_mul_of_dvd_right hpq _⟩
      -- hitH for j ∈ J_ram ALWAYS holds on a * q
      have hhit_on : ∀ j ∈ J_ram, ChowlaPoolTypeI.hitH ε H j ((∏ i : Fin k, tup i) * q) := by
        intro j hj
        rcases mem_image.mp hj with ⟨i, _, rfl⟩
        exact (ChowlaPoolTypeI.hitH_iff_exists_poolH ε H (idx i) _).mpr
          ⟨tup i, hmem i, dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem tup (mem_univ i)) q⟩
      have hcond_iff :
          ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j ((∏ i : Fin k, tup i) * q)) ∧
            (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j ((∏ i : Fin k, tup i) * q))) ↔
          ((∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH ε H j q) ∧
            (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j q)) := by
        have hJ_iff : (∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j ((∏ i : Fin k, tup i) * q)) ↔
            (∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH ε H j q) := by
          constructor
          · intro hall j hj
            rcases mem_sdiff.mp hj with ⟨hjJ, hjnot⟩
            exact (hhit_off j hjnot).mp (hall j hjJ)
          · intro hall j hj
            by_cases hjr : j ∈ J_ram
            · exact hhit_on j hjr
            · exact (hhit_off j hjr).mpr (hall j (mem_sdiff.mpr ⟨hj, hjr⟩))
        have hAv_iff : (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j ((∏ i : Fin k, tup i) * q)) ↔
            (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j q) := by
          constructor <;> intro hall j hj <;>
            have hjnot : j ∉ J_ram := fun hjr => Finset.disjoint_left.mp hDisj (hJram_sub hjr) hj
          · exact mt (hhit_off j hjnot).mpr (hall j hj)
          · exact mt (hhit_off j hjnot).mp (hall j hj)
        exact and_congr hJ_iff hAv_iff
      have hinj : Set.InjOn tup ↑(univ : Finset (Fin k)) := by
        intro i _ j _ heq
        by_contra hne
        apply Finset.disjoint_left.mp (P.disjoint_pools i j hne) (hmem i)
        rw [heq]
        exact hmem j
      have hprod : (∏ p ∈ univ.image tup, p) = ∏ i : Fin k, tup i :=
        Finset.prod_image hinj
      unfold masked
      by_cases hc : (∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH ε H j q) ∧
          (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j q)
      · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc, ← hprod]
        apply selected_mul hF
        · intro p hp
          obtain ⟨i, _, rfl⟩ := mem_image.mp hp
          exact ⟨P.prime_mem i _ (hmem i), idx i, hidx_ltB i, hmem i⟩
        · rwa [hprod]
      · rw [ite_eq_right (mt hcond_iff.mp hc), ite_eq_right hc, mul_zero]

end
end ASingle
