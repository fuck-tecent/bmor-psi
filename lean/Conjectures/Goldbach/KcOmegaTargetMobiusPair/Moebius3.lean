import Mathlib
import Conjectures.Goldbach.KcOmegaTargetMobiusPair.Moebius2

/-
Adapted from Conjectures.Goldbach.BinaryChowlaMoebius, Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
(commit 3f6f61a2, author xilin3), Conjectures.Goldbach.ChowlaReflectedExceptionalPairs (commit b5245cfb,
author l1ssandra), and the odd-target doubling reduction of Conjectures.Goldbach.KcRadicalChowlaMoebius
(commit cad59ee5, author furdust02), all Apache-2.0.
-/

namespace ChowlaTop

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical

noncomputable section

/-! ### Part 6A: Constructing `PrimePoolData k` and `lam` from a `3 * k`-subset `J` -/

/-- Given a `3 * k`-element subset `J ⊆ range (poolB ε H)`, picking every third index
`L_J[3 * i]` yields `P : PrimePoolData k` and `lam : Fin k → ℝ` satisfying every hypothesis
of `minor_arc_chowla_bound`, `major_arc_chowla_bound`, and `ramare_cs_energy_bound`,
including exact `F_J (a * q) = F_q q` factorization. -/
lemma build_pool_data_of_3k {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {H h k : ℕ} (hH : 16 ≤ H) (hhdvd : h ∣ H) (hk : 1 ≤ k)
    (J : Finset ℕ) (hJ : J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k))
    (hMertens : ∀ j : ℕ,
      (1 / 8 : ℝ) ≤ (∑ p ∈ ChowlaPoolTypeI.poolH ε H j, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ ChowlaPoolTypeI.poolH ε H j, (1 : ℝ) / (p : ℝ)) ≤ 3) :
    ∃ (P : GoldbachQuasiRh.PrimePoolData k) (lam : Fin k → ℝ) (J_ram : Finset ℕ),
      J_ram ⊆ J ∧
      (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) ∧
      (∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i ∧ P.V i ≤ 3) ∧
      (∀ i : Fin k, ∀ p ∈ P.pool i,
        p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) ∧
      (∀ i : Fin k, (Real.log (H : ℝ)) ^ (ε / 8) ≤ lam i) ∧
      (∀ i1 i2 : Fin k, i1 < i2 → 8 * lam i1 ≤ lam i2) ∧
      (∀ i : Fin k, ((P.pool i).card : ℝ) ≤ Real.exp (2 * lam i)) ∧
      (∀ i : Fin k, ∀ p ∈ P.pool i, Real.exp (lam i) ≤ (p : ℝ)) ∧
      (∀ (g_sm : Finset ℕ), (∀ p ∈ g_sm, p.Prime ∧ p ∣ H) →
       ∀ (Avoid : Finset ℕ), Disjoint J Avoid →
        let F_J : ℕ → ℂ := fun v =>
          if (∀ p ∈ g_sm, ¬ p ∣ v) ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v))
          then ((moebius v : ℤ) : ℂ) else 0
        let F_q : ℕ → ℂ := fun q =>
          if (∀ p ∈ g_sm, ¬ p ∣ q) ∧
             ((∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH ε H j q) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j q))
          then ((-1 : ℂ) ^ k) * ((moebius q : ℤ) : ℂ) else 0
        (∀ v, ‖F_J v‖ ≤ 1) ∧
        (∀ q, ‖F_q q‖ ≤ 1) ∧
        (∀ v, F_J v ≠ 0 →
          (∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card) ∧
          (∀ i : Fin k, ∀ p ∈ P.pool i, ¬ p ^ 2 ∣ v)) ∧
        (∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F_J (a * q) = F_q q)) := by
  rcases mem_powersetCard.mp hJ with ⟨hJsub, hJcard⟩
  let L_J := J.sort (· ≤ ·)
  have hlen : L_J.length = 3 * k := by dsimp [L_J]; rw [Finset.length_sort, hJcard]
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
  refine ⟨P, lam, J_ram, hJram_sub, fun _ => rfl, fun i => hMertens (idx i), ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · -- Factorization F_J (a * q) = F_q q
    intro g_sm hg_sm Avoid hDisj F_J F_q
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v; dsimp only [F_J]
      split_ifs
      · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := v)
      · rw [norm_zero]; norm_num
    · intro q; dsimp only [F_q]
      split_ifs
      · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
      · rw [norm_zero]; norm_num
    · intro v hFv
      have hcond : (∀ p ∈ g_sm, ¬ p ∣ v) ∧
          ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
           (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v)) ∧ moebius v ≠ 0 := by
        dsimp only [F_J] at hFv
        split_ifs at hFv with hc
        · exact ⟨hc.1, hc.2, fun h0 => hFv (by simp [h0])⟩
        · exact absurd rfl hFv
      refine ⟨fun i => ?_, fun i p hp hp2 => ?_⟩
      · have hhit := hcond.2.1.1 (idx i) (hidx_mem i)
        obtain ⟨p, hp, hpv⟩ := (ChowlaPoolTypeI.hitH_iff_exists_poolH ε H (idx i) v).mp hhit
        exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hpv⟩⟩
      · have hsqv : Squarefree v := by
          by_contra hnsq; exact hcond.2.2 (moebius_eq_zero_of_not_squarefree hnsq)
        have hpr := P.prime_mem i p hp
        exact (Nat.squarefree_iff_prime_squarefree.mp hsqv p hpr) (by rwa [← sq])
    · -- F_J (a * q) = F_q q
      intro a ha q hq1 haq
      rcases mem_image.mp ha with ⟨tup, htup, rfl⟩
      have hmem := Fintype.mem_piFinset.mp htup
      have htup_inj : Function.Injective tup := by
        intro i1 i2 heq
        by_contra hne
        exact Finset.disjoint_left.mp (P.disjoint_pools i1 i2 hne) (hmem i1) (heq ▸ hmem i2)
      -- Every prime dividing a := ∏ i, tup i equals some tup i
      have hprime_dvd_a : ∀ p : ℕ, p.Prime → p ∣ (∏ i : Fin k, tup i) → ∃ i : Fin k, p = tup i := by
        intro p hp hpa
        obtain ⟨i, _, hi⟩ := nat_prime_dvd_finset_prod_top hp hpa
        exact ⟨i, (Nat.prime_dvd_prime_iff_eq hp (P.prime_mem i _ (hmem i))).mp hi⟩
      -- Condition 1: g_sm coprime to a
      have hg_iff : (∀ p ∈ g_sm, ¬ p ∣ (∏ i : Fin k, tup i) * q) ↔ (∀ p ∈ g_sm, ¬ p ∣ q) := by
        constructor
        · intro hall p hp hpq; exact hall p hp (dvd_mul_of_dvd_right hpq _)
        · intro hall p hp hpaq
          have hpr := (hg_sm p hp).1
          rcases hpr.dvd_mul.mp hpaq with hpa | hpq
          · obtain ⟨i, rfl⟩ := hprime_dvd_a p hpr hpa
            exact (mem_filter.mp (hmem i)).2.2 (hg_sm _ hp).2
          · exact hall p hp hpq
      -- Condition 2: hitH for j ∉ J_ram is unaffected by a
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
      -- Condition 3: hitH for j ∈ J_ram ALWAYS holds on a * q
      have hhit_on : ∀ j ∈ J_ram, ChowlaPoolTypeI.hitH ε H j ((∏ i : Fin k, tup i) * q) := by
        intro j hj
        rcases mem_image.mp hj with ⟨i, _, rfl⟩
        exact (ChowlaPoolTypeI.hitH_iff_exists_poolH ε H (idx i) _).mpr
          ⟨tup i, hmem i, dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem tup (mem_univ i)) q⟩
      have hcond_iff :
          ((∀ p ∈ g_sm, ¬ p ∣ (∏ i : Fin k, tup i) * q) ∧
           ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j ((∏ i : Fin k, tup i) * q)) ∧
            (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j ((∏ i : Fin k, tup i) * q)))) ↔
          ((∀ p ∈ g_sm, ¬ p ∣ q) ∧
           ((∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH ε H j q) ∧
            (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j q))) := by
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
        exact and_congr hg_iff (and_congr hJ_iff hAv_iff)
      -- Value of moebius (a * q) = (-1)^k * moebius q
      have hμa : moebius (∏ i : Fin k, tup i) = (-1 : ℤ) ^ k := by
        have hgen : ∀ s : Finset (Fin k), moebius (∏ i ∈ s, tup i) = (-1 : ℤ) ^ s.card := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.prod_insert hi, card_insert_of_notMem hi, pow_succ']
            have hcop : (tup i).Coprime (∏ j ∈ s, tup j) :=
              Nat.Coprime.prod_right fun j hj =>
                (Nat.coprime_primes (P.prime_mem i _ (hmem i)) (P.prime_mem j _ (hmem j))).mpr
                  fun heq => Finset.disjoint_left.mp (P.disjoint_pools i j (fun h => hi (h ▸ hj))) (hmem i) (heq ▸ hmem j)
            rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime (P.prime_mem i _ (hmem i)), ih]
        simpa using hgen univ
      have hμaq : ((moebius ((∏ i : Fin k, tup i) * q) : ℤ) : ℂ) =
          ((-1 : ℂ) ^ k) * ((moebius q : ℤ) : ℂ) := by
        rw [isMultiplicative_moebius.map_mul_of_coprime haq, hμa]
        push_cast; rfl
      dsimp only [F_J, F_q]
      by_cases hc : (∀ p ∈ g_sm, ¬ p ∣ q) ∧
          ((∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH ε H j q) ∧
           (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j q))
      · rw [if_pos (hcond_iff.mpr hc), if_pos hc, hμaq]
      · rw [if_neg (mt hcond_iff.mp hc), if_neg hc]

/-! ### Part 6B: Single dyadic box closure (`Ramare + Major + Minor` or trivial if `M*N` small) -/

lemma typeII_single_dyadic_box_bound {ε A0 A_pos C_beta : ℝ} {H h M N k : ℕ}
    (hε0 : 0 < ε) (hH : 100 ≤ H) (hh : 1 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M * N ≤ h)
    (hApos : 0 < A_pos) (hCb : 0 ≤ C_beta)
    (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_bd : ∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i ∧ P.V i ≤ 3)
    (hpool_hi : ∀ i : Fin k, ∀ p ∈ P.pool i,
      p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ≤ M)
    (hpMin4 : 4 ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ (⌊2 * Real.log (H : ℝ)⌋₊ + 1))
    (β F_J F_q : ℕ → ℂ)
    (hβ_bd : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta)
    (hmn_lt : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → m * n < h)
    (hF_bd : ∀ v, ‖F_J v‖ ≤ 1) (hFq_bd : ∀ q, ‖F_q q‖ ≤ 1)
    (hF_supp : ∀ v, F_J v ≠ 0 →
      (∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card) ∧
      (∀ i : Fin k, ∀ p ∈ P.pool i, ¬ p ^ 2 ∣ v))
    (hF_fac : ∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F_J (a * q) = F_q q)
    (hMaj :
      let L : ℝ := Real.log (H : ℝ)
      let Z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
      ∀ j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ),
        ‖ChowlaMajor.majSum P h M N Z j A0 L β‖ ≤ (h : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos))
    (hMin :
      let L : ℝ := Real.log (H : ℝ)
      let Z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
      let α : ℕ → ℂ := fun m =>
        (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m
      (h : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
      ∀ j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ),
        ‖ChowlaMinor.minorSum P h M N α β j A0 L‖ ≤ ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) :
    let L : ℝ := Real.log (H : ℝ)
    let Z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
    let α : ℕ → ℂ := fun m =>
      (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m
    ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F_J (h - m * n)‖ ≤
      6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2) +
      4 * (k : ℝ) * L ^ C_beta * (h : ℝ) / Real.exp (L ^ (ε / 8)) +
      (h : ℝ) * L ^ (C_beta - A_pos - 5) := by
  intro L Z α
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ 1 := fun m _ => by
    dsimp only [α]
    rw [norm_mul, norm_mul]
    have h1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    have h2 : ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    have h3 : ‖GoldbachQuasiRh.q25 Z m‖ ≤ 1 := by
      unfold GoldbachQuasiRh.q25; split_ifs <;> simp
    have h12 : ‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc _ ≤ 1 * 1 := mul_le_mul h12 h3 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  by_cases hMN_big : (h : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ)
  · -- Large M * N: Ramare + Major + Minor
    set K_j : ℕ := ⌊2 * L⌋₊ + 1
    set E_bd : ℝ := 2 * (h : ℝ) * L ^ (-A_pos)
    have hEbd_nn : 0 ≤ E_bd := by dsimp [E_bd]; positivity
    have hmaj_eq : ∀ j : ℤ,
        ChowlaMinor.majSumGen P h M N α β j A0 L = ChowlaMajor.majSum P h M N Z j A0 L β := by
      intro j; rfl
    have henergy : ∀ j ∈ Icc (-1 : ℤ) (K_j : ℤ),
        ‖ChowlaMinor.ramareEnergy P h M N α β j‖ ≤ E_bd * (2 : ℝ) ^ j := by
      intro j hj
      have hsplit : ChowlaMinor.ramareEnergy P h M N α β j =
          ChowlaMajor.majSum P h M N Z j A0 L β + ChowlaMinor.minorSum P h M N α β j A0 L := by
        unfold ChowlaMinor.minorSum; rw [hmaj_eq j]; ring
      rw [hsplit]
      have h1 := hMaj j hj
      have h2 := hMin hMN_big j hj
      have hMN_R : ((M * N : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hMN
      have h2' : ‖ChowlaMinor.minorSum P h M N α β j A0 L‖ ≤ (h : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos) :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMN_R (by positivity)) (by positivity))
      calc ‖ChowlaMajor.majSum P h M N Z j A0 L β + ChowlaMinor.minorSum P h M N α β j A0 L‖
          ≤ ‖ChowlaMajor.majSum P h M N Z j A0 L β‖ + ‖ChowlaMinor.minorSum P h M N α β j A0 L‖ :=
            norm_add_le _ _
        _ ≤ (h : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos) + (h : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos) := by
            exact add_le_add h1 h2'
        _ = E_bd * (2 : ℝ) ^ j := by dsimp [E_bd]; ring
    have hram := ramare_cs_energy_bound P hh hM hN hMN (Cβ := L ^ C_beta)
      (pMin := Real.exp (L ^ (ε / 8))) (E_bd := E_bd) (by positivity) hpMin4 hEbd_nn
      (fun i => by linarith [(hV_bd i).1])
      (fun i p hp => ⟨(hpool_hi i p hp).1, (hpool_hi i p hp).2.1.le, (hpool_hi i p hp).2.2⟩)
      ha_lt α β F_J F_q hα_bd hβ_bd hmn_lt hF_bd hFq_bd hF_supp hF_fac henergy
    dsimp only at hram
    have hV_le : (∏ i : Fin k, P.V i) ≤ (3 : ℝ) ^ k := by
      have hgen : ∀ s : Finset (Fin k), (∏ i ∈ s, P.V i) ≤ (3 : ℝ) ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.prod_insert hi, card_insert_of_notMem hi, pow_succ']
          have h1 := (hV_bd i).2
          exact mul_le_mul h1 ih (Finset.prod_nonneg fun j _ => by linarith [(hV_bd j).1]) (by norm_num)
      simpa using hgen univ
    have hsqrt_le : Real.sqrt ((h : ℝ) * E_bd) ≤ 2 * (h : ℝ) * L ^ (-A_pos / 2) := by
      have heq : (h : ℝ) * E_bd = 2 * ((h : ℝ) * L ^ (-A_pos / 2)) ^ 2 := by
        dsimp [E_bd]
        have hsq : (L ^ (-A_pos / 2)) ^ 2 = L ^ (-A_pos) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
        rw [mul_pow, hsq]; ring
      rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc Real.sqrt 2 * ((h : ℝ) * L ^ (-A_pos / 2))
          ≤ 2 * ((h : ℝ) * L ^ (-A_pos / 2)) := mul_le_mul_of_nonneg_right hs2 (by positivity)
        _ = 2 * (h : ℝ) * L ^ (-A_pos / 2) := by ring
    have hterm1 :
        3 * ((K_j + 2 : ℕ) : ℝ) * (∏ i : Fin k, P.V i) * Real.sqrt ((h : ℝ) * E_bd) ≤
        6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2) := by
      have hKj : K_j + 2 = ⌊2 * L⌋₊ + 3 := rfl
      rw [hKj]
      have h1 : 3 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (∏ i : Fin k, P.V i) * Real.sqrt ((h : ℝ) * E_bd) ≤
          3 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (2 * (h : ℝ) * L ^ (-A_pos / 2)) := by
        have hVnn : 0 ≤ ∏ i : Fin k, P.V i := Finset.prod_nonneg fun i _ => by linarith [(hV_bd i).1]
        gcongr
      linarith
    have hterm2 :
        4 * (k : ℝ) * L ^ C_beta * ((M * N : ℕ) : ℝ) / Real.exp (L ^ (ε / 8)) ≤
        4 * (k : ℝ) * L ^ C_beta * (h : ℝ) / Real.exp (L ^ (ε / 8)) := by
      have hMN_R : ((M * N : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hMN
      gcongr
    have hnn3 : 0 ≤ (h : ℝ) * L ^ (C_beta - A_pos - 5) := by positivity
    linarith
  · -- Small M * N < h / L^(A_pos + 5): trivial triangle inequality!
    push Not at hMN_big
    have htri :
        ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F_J (h - m * n)‖ ≤
        ((M * N : ℕ) : ℝ) * L ^ C_beta := by
      calc ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F_J (h - m * n)‖
          ≤ ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ‖α m * β n * F_J (h - m * n)‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _m ∈ Ioc M (2 * M), ∑ _n ∈ Ioc N (2 * N), L ^ C_beta := by
            refine sum_le_sum fun m hm => sum_le_sum fun n hn => ?_
            rw [norm_mul, norm_mul]
            have h1 := hα_bd m hm; have h2 := hβ_bd n hn; have h3 := hF_bd (h - m * n)
            have h12 : ‖α m‖ * ‖β n‖ ≤ L ^ C_beta := by
              calc ‖α m‖ * ‖β n‖ ≤ 1 * L ^ C_beta := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
                _ = L ^ C_beta := one_mul _
            calc ‖α m‖ * ‖β n‖ * ‖F_J (h - m * n)‖ ≤ L ^ C_beta * 1 :=
                  mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
              _ = L ^ C_beta := mul_one _
        _ = ((M * N : ℕ) : ℝ) * L ^ C_beta := by
            simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_mul]
            have h1 : 2 * M - M = M := by omega
            have h2 : 2 * N - N = N := by omega
            rw [h1, h2]; ring
    have hsmall : ((M * N : ℕ) : ℝ) * L ^ C_beta ≤ (h : ℝ) * L ^ (C_beta - A_pos - 5) := by
      have hrew : (h : ℝ) / L ^ (A_pos + 5) * L ^ C_beta = (h : ℝ) * L ^ (C_beta - A_pos - 5) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hLpos.le, mul_assoc, ← Real.rpow_add hLpos]
        congr 2; ring
      calc ((M * N : ℕ) : ℝ) * L ^ C_beta
          ≤ ((h : ℝ) / L ^ (A_pos + 5)) * L ^ C_beta :=
            mul_le_mul_of_nonneg_right hMN_big.le (by positivity)
        _ = (h : ℝ) * L ^ (C_beta - A_pos - 5) := hrew
    have hnn1 : 0 ≤ 6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2) := by positivity
    have hnn2 : 0 ≤ 4 * (k : ℝ) * L ^ C_beta * (h : ℝ) / Real.exp (L ^ (ε / 8)) := by positivity
    linarith

/-! ### Part 6C: Complete Type II total bound (box split + dyadic halving + bottom remainder) -/

set_option maxHeartbeats 1200000 in
lemma typeII_total_bound {ε A0 A_pos A_t A_box C_beta : ℝ} {H h z S₀ W k : ℕ}
    (hε0 : 0 < ε) (hH : 100 ≤ H) (hh : 4 ≤ h) (hh_le_H : h ≤ H)
    (hS₀ : 1 ≤ S₀) (hS₀_le_H : S₀ ≤ H) (hW4 : 4 ≤ W) (h2W_le_H : 2 * W ≤ H)
    (hW_ge : (h : ℝ) ^ (1 / 50 : ℝ) ≤ (W : ℝ))
    (hprod_le : (((2 * W) * S₀ * W : ℕ) : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ))
    (hApos : 0 < A_pos) (hCb : 0 ≤ C_beta) (hAbox : 1 ≤ A_box)
    (hL4 : 4 ≤ Real.log (H : ℝ))
    (hTdiv_ge : 2 ≤ ⌊(Real.log (H : ℝ)) ^ C_beta⌋₊)
    (hκW : 2 / (W : ℝ) ≤ 1 / (Real.log (H : ℝ)) ^ A_box)
    (hz_eq : z = ⌊Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 16))⌋₊)
    (hP : GoldbachQuasiRh.PrimePoolData k)
    (hV_bd : ∀ i : Fin k, (1 / 8 : ℝ) ≤ hP.V i ∧ hP.V i ≤ 3)
    (hpool_hi : ∀ i : Fin k, ∀ p ∈ hP.pool i,
      p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ≤ W)
    (hpMin4 : 4 ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet hP, a < 2 ^ (⌊2 * Real.log (H : ℝ)⌋₊ + 1))
    (g_sm : Finset ℕ) (hg_sm : ∀ p ∈ g_sm, p.Prime ∧ p.Coprime h ∧ p ≤ z)
    (Qs : ℕ → Prop) [DecidablePred Qs]
    (J Avoid : Finset ℕ) (hJsub : J ⊆ range (ChowlaPoolTypeI.poolB ε H))
    (hJcard : J.card = 3 * k) (hAvoid : Avoid ⊆ range (ChowlaPoolTypeI.poolB ε H))
    (F_q : ℕ → ℂ) (hFq_bd : ∀ q, ‖F_q q‖ ≤ 1)
    (hF_supp :
      let F_J : ℕ → ℂ := fun v =>
        if (∀ p ∈ g_sm, ¬ p ∣ v) ∧ ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
          (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v)) then ((moebius v : ℤ) : ℂ) else 0
      ∀ v, F_J v ≠ 0 →
        (∀ i : Fin k, 1 ≤ ((hP.pool i).filter (fun p => p ∣ v)).card) ∧
        (∀ i : Fin k, ∀ p ∈ hP.pool i, ¬ p ^ 2 ∣ v))
    (hF_fac :
      let F_J : ℕ → ℂ := fun v =>
        if (∀ p ∈ g_sm, ¬ p ∣ v) ∧ ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
          (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v)) then ((moebius v : ℤ) : ℂ) else 0
      ∀ a ∈ ChowlaMinor.prodSet hP, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F_J (a * q) = F_q q)
    (hTypeI :
      let L : ℝ := Real.log (H : ℝ)
      let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
      ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime h → (q : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ) →
        N₁ ≤ N₂ → q * N₂ < h →
        |∑ r ∈ Ioc N₁ N₂,
          if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - q * r) ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - q * r)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - q * r)))
          then (moebius (h - q * r) : ℝ) else 0| ≤
          ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (h : ℝ) ^ (85 / 100 : ℝ))
    (hMaj :
      let L : ℝ := Real.log (H : ℝ)
      ∀ (M N : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W ≤ M → W ≤ N → M * N ≤ h →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ L ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ChowlaMajor.majSum hP h M N z j A0 L β‖ ≤ (h : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos))
    (hMin :
      let L : ℝ := Real.log (H : ℝ)
      let α : ℕ → ℂ := fun m =>
        (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 z m
      ∀ (M N : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W ≤ M → W ≤ N → M * N ≤ h →
        (h : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ L ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ChowlaMinor.minorSum hP h M N α β j A0 L‖ ≤ ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) :
    let L : ℝ := Real.log (H : ℝ)
    let κ : ℝ := 1 / L ^ A_box
    let K : ℕ := ⌈Real.log (h : ℝ) / Real.log (1 + κ)⌉₊ + 1
    let isGoodS : ℕ → Prop := fun s =>
      ChowlaCore.isSmooth z s ∧ s ≤ S₀ ∧ s.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ s) ∧ Qs s
    let α₀ : ℕ → ℝ := fun m => if m.Coprime h ∧ ChowlaCore.isRough z m then (moebius m : ℝ) else 0
    let β_raw : ℕ → ℝ := fun n =>
      if n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n then
        (moebius (ChowlaCore.smoothPart z n) : ℝ) *
          (-(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0))
      else 0
    let F_J_R : ℕ → ℝ := fun v =>
      if (∀ p ∈ g_sm, ¬ p ∣ v) ∧ ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
        (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v)) then (moebius v : ℝ) else 0
    |∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_raw n * F_J_R (h - m * n) else 0| ≤
      4 * (h : ℝ) * (1 + L) ^ 7 / L ^ C_beta +
      L ^ C_beta * (h : ℝ) * Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3) +
      (K : ℝ) * (2 * L) *
        (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2) +
         4 * (k : ℝ) * L ^ C_beta * (h : ℝ) / Real.exp (L ^ (ε / 8)) +
         (h : ℝ) * L ^ (C_beta - A_pos - 5)) +
      (2 * L) * L ^ C_beta * ((h : ℝ) / (W : ℝ)) +
      (h : ℝ) * (1 + L) ^ 3 / L ^ A_t + (K : ℝ) * (h : ℝ) ^ (91 / 100 : ℝ) := by
  intro L κ K isGoodS α₀ β_raw F_J_R
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLCb_nn : 0 ≤ L ^ C_beta := Real.rpow_nonneg hLpos.le C_beta
  have hh1 : 1 ≤ h := by omega
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
  have hW1 : 1 ≤ W := by omega
  have hW_le_h : W ≤ h := by
    have h1 : W ≤ (2 * W) * S₀ * W := by
      calc W = 1 * 1 * W := by ring
        _ ≤ (2 * W) * S₀ * W := Nat.mul_le_mul_right W (Nat.mul_le_mul (by omega) hS₀)
    have h2 : (W : ℝ) ≤ (h : ℝ) := by
      calc (W : ℝ) ≤ (((2 * W) * S₀ * W : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ (h : ℝ) ^ (3 / 50 : ℝ) := hprod_le
        _ ≤ (h : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh1) (by norm_num)
        _ = (h : ℝ) := Real.rpow_one _
    exact_mod_cast h2
  have hlogh_le_L : Real.log (h : ℝ) ≤ L :=
    Real.log_le_log hhpos (by exact_mod_cast hh_le_H)
  have hlogh_nn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast hh1)
  have hκ0 : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 / 4 := by
    dsimp [κ]
    have h4 : (4 : ℝ) ≤ L ^ A_box := by
      calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hL4 zero_le_one
        _ ≤ L ^ A_box := Real.rpow_le_rpow_of_exponent_le hL1 hAbox
    exact (one_div_le_one_div_of_le (by norm_num) h4)
  -- Basic pointwise bounds on α₀, β_raw, F_J_R
  have hα₀_bd : ∀ m, |α₀ m| ≤ 1 := fun m => by
    dsimp only [α₀]; split_ifs
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    · rw [abs_zero]; norm_num
  have hF_bdR : ∀ v, |F_J_R v| ≤ 1 := fun v => by
    dsimp only [F_J_R]; split_ifs
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := v)
    · rw [abs_zero]; norm_num
  have hβraw_bd : ∀ n, |β_raw n| ≤ (n.divisors.card : ℝ) := fun n => by
    dsimp only [β_raw]
    split_ifs with hc
    · rw [abs_mul, abs_neg]
      have hμs : |(moebius (ChowlaCore.smoothPart z n) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := ChowlaCore.smoothPart z n)
      have hsum : |∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0| ≤
          (n.divisors.card : ℝ) := by
        have hn1 : 1 ≤ n := by
          have hr1 : 1 ≤ ChowlaCore.roughPart z n := (ChowlaCore.roughPart_isRough z n).1
          by_contra hn0; have : n = 0 := by omega
          subst this
          have : ChowlaCore.roughPart z 0 = 1 := by simp [ChowlaCore.roughPart]
          have := hc.2.2; omega
        have hdvd : ChowlaCore.roughPart z n ∣ n :=
          ⟨ChowlaCore.smoothPart z n, by rw [mul_comm, ChowlaCore.smoothPart_mul_roughPart z n hn1]⟩
        have hsub : (ChowlaCore.roughPart z n).divisors ⊆ n.divisors :=
          Nat.divisors_subset_of_dvd (by omega) hdvd
        calc _ ≤ ∑ d ∈ (ChowlaCore.roughPart z n).divisors, |if d ≤ W then (moebius d : ℝ) else 0| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ (ChowlaCore.roughPart z n).divisors, (1 : ℝ) := sum_le_sum fun d _ => by
              split_ifs
              · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
              · rw [abs_zero]; norm_num
          _ = ((ChowlaCore.roughPart z n).divisors.card : ℝ) := by simp
          _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast card_le_card hsub
      calc _ ≤ 1 * (n.divisors.card : ℝ) := mul_le_mul hμs hsum (abs_nonneg _) zero_le_one
        _ = (n.divisors.card : ℝ) := one_mul _
    · rw [abs_zero]; exact Nat.cast_nonneg _
  -- Step 1: Global divisor truncation β_raw → β_good
  set T_div : ℕ := ⌊L ^ C_beta⌋₊
  have hTdiv_pos : (0 : ℝ) < (T_div : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTdiv_ge_half : L ^ C_beta / 2 ≤ (T_div : ℝ) := by
    have hfl : L ^ C_beta - 1 < (T_div : ℝ) := by linarith [Nat.lt_floor_add_one (L ^ C_beta)]
    have h2 : (2 : ℝ) ≤ (T_div : ℝ) := by exact_mod_cast hTdiv_ge
    linarith
  have hdiv_T_le : (h : ℝ) * (1 + L) ^ 7 / (T_div : ℝ) ≤ 2 * (h : ℝ) * (1 + L) ^ 7 / L ^ C_beta := by
    have h1 : (h : ℝ) * (1 + L) ^ 7 / (T_div : ℝ) ≤ (h : ℝ) * (1 + L) ^ 7 / (L ^ C_beta / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hTdiv_ge_half
    linarith [show (h : ℝ) * (1 + L) ^ 7 / (L ^ C_beta / 2) = 2 * (h : ℝ) * (1 + L) ^ 7 / L ^ C_beta by ring]
  let β_good : ℕ → ℝ := fun n => if n.divisors.card ≤ T_div then β_raw n else 0
  have hβgood_bd : ∀ n, |β_good n| ≤ L ^ C_beta := fun n => by
    dsimp only [β_good]
    split_ifs with hc
    · exact (hβraw_bd n).trans ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity)))
    · rw [abs_zero]; positivity
  have htrunc_global :
      |(∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_raw n * F_J_R (h - m * n) else 0) -
       (∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_good n * F_J_R (h - m * n) else 0)| ≤
      2 * (h : ℝ) * (1 + L) ^ 7 / L ^ C_beta := by
    let S_all : Finset (ℕ × ℕ) := (Ioc W h ×ˢ Ioc W h).filter (fun mn => mn.1 * mn.2 < h)
    have heq :
        (∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_raw n * F_J_R (h - m * n) else 0) -
        (∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_good n * F_J_R (h - m * n) else 0) =
        ∑ mn ∈ S_all, if T_div < mn.2.divisors.card then α₀ mn.1 * β_raw mn.2 * F_J_R (h - mn.1 * mn.2) else 0 := by
      dsimp only [S_all]
      rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_product]
      refine sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      dsimp only [β_good]
      by_cases hmn : m * n < h
      · rw [if_pos hmn, if_pos hmn, if_pos hmn]
        by_cases hc : n.divisors.card ≤ T_div
        · rw [if_pos hc, if_neg (by omega), sub_self]
        · rw [if_neg hc, if_pos (by omega)]; ring
      · rw [if_neg hmn, if_neg hmn, if_neg hmn, sub_self]
    rw [heq]
    have hbd := divisor_truncation_bound hh1 (by omega : 1 ≤ T_div) S_all
      (fun mn hmn => by
        rcases mem_filter.mp hmn with ⟨hP, hlt⟩
        rcases mem_product.mp hP with ⟨hm, hn⟩
        exact ⟨by have := (mem_Ioc.mp hm).1; omega, by have := (mem_Ioc.mp hn).1; omega, hlt⟩)
      α₀ β_raw F_J_R hα₀_bd hβraw_bd hF_bdR
    have hlog_mono : (h : ℝ) * (1 + Real.log (h : ℝ)) ^ 7 / (T_div : ℝ) ≤
        (h : ℝ) * (1 + L) ^ 7 / (T_div : ℝ) := by gcongr
    exact hbd.trans (hlog_mono.trans hdiv_T_le)
  -- Step 2: (1 + κ)-box split on the β_good sum
  set pt := ChowlaBoxRamare.geomPt W κ
  have hW_le_pt : ∀ j : ℕ, W ≤ pt j := fun j => by
    dsimp [pt]
    calc W = ChowlaBoxRamare.geomPt W κ 0 := (ChowlaBoxRamare.geomPt_zero W κ).symm
      _ ≤ ChowlaBoxRamare.geomPt W κ j := ChowlaBoxRamare.geomPt_mono hκ0.le (Nat.zero_le j)
  let Ibox : ℕ → Finset ℕ := fun b => (Ioc (pt b) (pt (b + 1))).filter (fun n => n ≤ h)
  have hHK : h ≤ pt K := by
    dsimp [pt, ChowlaBoxRamare.geomPt]
    refine Nat.le_floor ?_
    have hlog1κ : 0 < Real.log (1 + κ) := Real.log_pos (by linarith)
    have hK_ge : Real.log (h : ℝ) / Real.log (1 + κ) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [K]; push_cast; linarith)
    have hmul : Real.log (h : ℝ) ≤ (K : ℝ) * Real.log (1 + κ) := (div_le_iff₀ hlog1κ).mp hK_ge
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log hhpos, ← Real.log_pow (1 + κ) K, Real.exp_log (by positivity)] at hexp
    have hW1R : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
    calc (h : ℝ) ≤ 1 * (1 + κ) ^ K := by linarith
      _ ≤ (W : ℝ) * (1 + κ) ^ K := mul_le_mul_of_nonneg_right hW1R (by positivity)
  let αC : ℕ → ℂ := fun m => (α₀ m : ℂ)
  let βC : ℕ → ℂ := fun n => (β_good n : ℂ)
  let F_J_C : ℕ → ℂ := fun v => (F_J_R v : ℂ)
  have hbox := ChowlaBoxRamare.box_decomp_interior_boundary (W := W) (H' := h) (K := K) (u₁ := 0) (u₂ := h - 1)
    hW4 hκ0 hκ1 hκW hHK (Nat.zero_le _) (Nat.sub_le h 1) αC βC (fun n => F_J_C (h - n))
    (fun n => by dsimp [F_J_C]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hF_bdR _)
    (fun m => by dsimp [αC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hα₀_bd m)
    (by positivity : 0 ≤ L ^ C_beta)
    (fun n => by dsimp [βC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hβgood_bd n)
  dsimp only at hbox
  -- Rewrite LHS of hbox to match our real sum (cast to ℂ)
  have hlhs_box_eq :
      (∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if 0 < m * n ∧ m * n ≤ h - 1 then αC m * βC n * F_J_C (h - m * n) else 0) =
      (((∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_good n * F_J_R (h - m * n) else 0) : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
    have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
    have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
    have hiff : (0 < m * n ∧ m * n ≤ h - 1) ↔ m * n < h := by
      have : 0 < m * n := Nat.mul_pos hm1 hn1; omega
    by_cases hmn : m * n < h
    · rw [if_pos (hiff.mpr hmn), if_pos hmn]; dsimp [αC, βC, F_J_C]; push_cast; rfl
    · rw [if_neg (mt hiff.mp hmn), if_neg hmn]; simp
  -- Bound boundary sum L^C_beta * ∑ n ∈ BndN, τ(n) via CS
  set BndN : Finset ℕ :=
    (Icc 1 h).filter (fun n =>
      ((0 : ℝ) < (1 + 3 * κ) ^ 2 * (n : ℝ) ∧ (n : ℝ) ≤ (1 + 3 * κ) ^ 2 * (0 : ℝ)) ∨
      (((h - 1 : ℕ) : ℝ) < (1 + 3 * κ) ^ 2 * (n : ℝ) ∧ (n : ℝ) ≤ (1 + 3 * κ) ^ 2 * ((h - 1 : ℕ) : ℝ)))
  have hBnd_bound : L ^ C_beta * ∑ n ∈ BndN, (n.divisors.card : ℝ) ≤
      L ^ C_beta * (h : ℝ) * Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3) := by
    have hBnd_card : (BndN.card : ℝ) ≤ (12 * κ + 3 / (h : ℝ)) * (h : ℝ) := by
      let lo : ℕ := h - (⌊12 * κ * (h : ℝ)⌋₊ + 2)
      have hsub : BndN ⊆ Icc lo h := by
        intro n hn
        rcases mem_filter.mp hn with ⟨hnI, hdisj⟩
        rcases mem_Icc.mp hnI with ⟨hn1, hnh⟩
        refine mem_Icc.mpr ⟨?_, hnh⟩
        rcases hdisj with ⟨_, hle0⟩ | ⟨hlt, _⟩
        · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith
        · have hsq_le : (1 + 3 * κ) ^ 2 ≤ 1 + 9 * κ := by nlinarith
          have h1 : ((h - 1 : ℕ) : ℝ) < (1 + 9 * κ) * (n : ℝ) :=
            hlt.trans_le (mul_le_mul_of_nonneg_right hsq_le (Nat.cast_nonneg n))
          have h2 : (h : ℝ) - 1 < (n : ℝ) + 9 * κ * (h : ℝ) := by
            have hnhR : (n : ℝ) ≤ (h : ℝ) := by exact_mod_cast hnh
            have hh_sub : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := Nat.cast_sub hh1
            rw [hh_sub] at h1
            nlinarith
          have hfl : 12 * κ * (h : ℝ) < (⌊12 * κ * (h : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hdiff : (h : ℝ) - ((⌊12 * κ * (h : ℝ)⌋₊ : ℝ) + 2) ≤ (n : ℝ) := by nlinarith
          have hnat : h - (⌊12 * κ * (h : ℝ)⌋₊ + 2) ≤ n := by
            by_cases hbig : ⌊12 * κ * (h : ℝ)⌋₊ + 2 ≤ h
            · have : ((h - (⌊12 * κ * (h : ℝ)⌋₊ + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
                rw [Nat.cast_sub hbig]; push_cast; linarith
              exact_mod_cast this
            · omega
          exact hnat
      have hcard_nat : BndN.card ≤ ⌊12 * κ * (h : ℝ)⌋₊ + 3 := by
        calc BndN.card ≤ (Icc lo h).card := card_le_card hsub
          _ = h + 1 - lo := Nat.card_Icc lo h
          _ ≤ ⌊12 * κ * (h : ℝ)⌋₊ + 3 := by dsimp [lo]; omega
      calc (BndN.card : ℝ) ≤ (⌊12 * κ * (h : ℝ)⌋₊ : ℝ) + 3 := by exact_mod_cast hcard_nat
        _ ≤ 12 * κ * (h : ℝ) + 3 := by linarith [Nat.floor_le (show 0 ≤ 12 * κ * (h : ℝ) by positivity)]
        _ = (12 * κ + 3 / (h : ℝ)) * (h : ℝ) := by field_simp [hhpos.ne']
    have hcs : (∑ n ∈ BndN, (n.divisors.card : ℝ)) ^ 2 ≤
        (BndN.card : ℝ) * ∑ n ∈ BndN, (n.divisors.card : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsum_sq : ∑ n ∈ BndN, (n.divisors.card : ℝ) ^ 2 ≤ (h : ℝ) * (1 + L) ^ 3 := by
      calc ∑ n ∈ BndN, (n.divisors.card : ℝ) ^ 2
          ≤ ∑ n ∈ Icc 1 h, (n.divisors.card : ℝ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ (h : ℝ) * (1 + Real.log (h : ℝ)) ^ 3 := ChowlaCore.sum_divisors_card_sq_le h hh1
        _ ≤ (h : ℝ) * (1 + L) ^ 3 := by gcongr
    have hsq_le : (∑ n ∈ BndN, (n.divisors.card : ℝ)) ^ 2 ≤
        ((h : ℝ) * Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (∑ n ∈ BndN, (n.divisors.card : ℝ)) ^ 2
          ≤ (BndN.card : ℝ) * ∑ n ∈ BndN, (n.divisors.card : ℝ) ^ 2 := hcs
        _ ≤ ((12 * κ + 3 / (h : ℝ)) * (h : ℝ)) * ((h : ℝ) * (1 + L) ^ 3) :=
            mul_le_mul hBnd_card hsum_sq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (h : ℝ) ^ 2 * ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3) := by ring
    have hsum_le : ∑ n ∈ BndN, (n.divisors.card : ℝ) ≤
        (h : ℝ) * Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3) :=
      (sq_le_sq₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)).mp hsq_le
    calc L ^ C_beta * ∑ n ∈ BndN, (n.divisors.card : ℝ)
        ≤ L ^ C_beta * ((h : ℝ) * Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3)) :=
          mul_le_mul_of_nonneg_left hsum_le hLCb_nn
      _ = L ^ C_beta * (h : ℝ) * Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3) := by ring
  -- Step 3: Collapse interior boxes per b < K into ONE interval Ioc W (M_max b)
  let isInt : ℕ × ℕ → Prop := fun ab =>
    0 < (pt ab.1 + 1) * (pt ab.2 + 1) ∧ pt (ab.1 + 1) * pt (ab.2 + 1) ≤ h - 1
  let A_of : ℕ → Finset ℕ := fun b => (range K).filter (fun a => pt (a + 1) * pt (b + 1) ≤ h - 1)
  let M_max : ℕ → ℕ := fun b =>
    if hne : (A_of b).Nonempty then pt ((A_of b).max' hne + 1) else W
  have hMmax_prod : ∀ b < K, W < M_max b → M_max b * pt (b + 1) < h := by
    intro b _ hgt
    dsimp only [M_max] at hgt ⊢
    split_ifs at hgt ⊢ with hne
    · have hmem := (mem_filter.mp (Finset.max'_mem (A_of b) hne)).2
      omega
    · omega
  have hMmax_le_h : ∀ b < K, M_max b ≤ h := by
    intro b hb
    by_cases hgt : W < M_max b
    · have hp := hMmax_prod b hb hgt
      have hpt1 : 1 ≤ pt (b + 1) := by have := hW_le_pt (b + 1); omega
      have h1 : M_max b * 1 ≤ M_max b * pt (b + 1) := Nat.mul_le_mul_left _ hpt1
      omega
    · dsimp only [M_max] at hgt ⊢
      split_ifs with hne
      · have hmem := (mem_filter.mp (Finset.max'_mem (A_of b) hne)).2
        have hpt1 : 1 ≤ pt (b + 1) := by have := hW_le_pt (b + 1); omega
        have h1 : pt ((A_of b).max' hne + 1) * 1 ≤ pt ((A_of b).max' hne + 1) * pt (b + 1) := Nat.mul_le_mul_left _ hpt1
        omega
      · exact hW_le_h
  have hcollapse :
      (∑ ab ∈ (range K ×ˢ range K).filter isInt,
        ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J_C (h - m * n)) =
      ∑ b ∈ range K, ∑ m ∈ Ioc W (M_max b), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n) := by
    have hsw :
        (∑ ab ∈ (range K ×ˢ range K).filter isInt,
          ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J_C (h - m * n)) =
        ∑ b ∈ range K, ∑ a ∈ A_of b,
          ∑ m ∈ Ibox a, ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n) := by
      rw [Finset.sum_filter, Finset.sum_product_right]
      refine sum_congr rfl fun b _ => ?_
      dsimp only [A_of]; rw [Finset.sum_filter]
      refine sum_congr rfl fun a _ => ?_
      have hpos_int : 0 < (pt a + 1) * (pt b + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      by_cases hle : pt (a + 1) * pt (b + 1) ≤ h - 1
      · rw [if_pos ⟨hpos_int, hle⟩, if_pos hle]
      · rw [if_neg (fun hc => hle hc.2), if_neg hle]
    rw [hsw]
    refine sum_congr rfl fun b _ => ?_
    dsimp only [M_max]
    split_ifs with hne
    · set a_max := (A_of b).max' hne
      have hAb_eq : A_of b = range (a_max + 1) := by
        ext a; simp only [A_of, mem_filter, mem_range]
        constructor
        · intro ha
          have hle : a ≤ a_max := Finset.le_max' (A_of b) a (mem_filter.mpr ⟨mem_range.mpr ha.1, ha.2⟩)
          omega
        · intro ha
          have hmax_mem := mem_filter.mp (Finset.max'_mem (A_of b) hne)
          have haK : a < K := by have := mem_range.mp hmax_mem.1; omega
          have hmono : pt (a + 1) ≤ pt (a_max + 1) := ChowlaBoxRamare.geomPt_mono hκ0.le (by omega)
          exact ⟨haK, (Nat.mul_le_mul_right _ hmono).trans hmax_mem.2⟩
      rw [hAb_eq]
      have hmax_mem := (mem_filter.mp (Finset.max'_mem (A_of b) hne)).2
      have hpt_le_h : pt (a_max + 1) ≤ h := by
        have hpt1 : 1 ≤ pt (b + 1) := by have := hW_le_pt (b + 1); omega
        have hmax_mem' : pt (a_max + 1) * pt (b + 1) ≤ h - 1 := hmax_mem
        have h1 : pt (a_max + 1) * 1 ≤ pt (a_max + 1) * pt (b + 1) := Nat.mul_le_mul_left _ hpt1
        omega
      -- Ioc_partition_geomPt on H' = pt (a_max + 1) with K = a_max + 1
      have hpart := ChowlaBoxRamare.Ioc_partition_geomPt (W := W) (H' := pt (a_max + 1)) (K := a_max + 1)
        hκ0.le le_rfl (fun m => ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n))
      rw [hpart]
      refine sum_congr rfl fun a ha => ?_
      have hIeq : Ibox a = (Ioc (pt a) (pt (a + 1))).filter (fun m => m ≤ pt (a_max + 1)) := by
        ext m; simp only [Ibox, mem_filter, mem_Ioc]
        have hmono : pt (a + 1) ≤ pt (a_max + 1) :=
          ChowlaBoxRamare.geomPt_mono hκ0.le (Nat.succ_le_of_lt (mem_range.mp ha))
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, h2⟩, h2.trans hmono⟩
        · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, h2⟩, (h2.trans hmono).trans hpt_le_h⟩
      rw [hIeq]
    · have hempty : A_of b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, sum_empty]
      have hIempty : Ioc W W = ∅ := by ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
      rw [hIempty, sum_empty]
  -- Step 4: Dyadic halving decomposition of Ioc W (M_max b) for each b ∈ range K
  let T_of : ℕ → ℕ := fun b => if W ≤ M_max b then Nat.log 2 (M_max b / W) else 0
  let u_of : ℕ → ℕ → ℕ := fun b t => M_max b / 2 ^ t
  let uT : ℕ → ℕ := fun b => if W < M_max b then u_of b (T_of b) else 0
  have hdyad_split :
      (∑ b ∈ range K, ∑ m ∈ Ioc W (M_max b), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n)) =
      (∑ b ∈ range K, ∑ t ∈ range (T_of b),
        ∑ m ∈ Ioc (u_of b (t + 1)) (2 * u_of b (t + 1)), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n)) +
      (∑ b ∈ range K, ∑ t ∈ range (T_of b),
        if Odd (u_of b t) then ∑ n ∈ Ibox b, αC (u_of b t) * βC n * F_J_C (h - u_of b t * n) else 0) +
      (∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    have hd := dyadic_halving_decomp W (M_max b) hW1 (fun m => ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n))
    dsimp only at hd
    rw [hd.2.2]
    congr 1
    by_cases hgt : W < M_max b
    · simp only [uT, u_of, T_of, if_pos hgt, if_pos hgt.le]
    · have hMle : M_max b ≤ W := by omega
      have hI1 : Ioc W (M_max b / 2 ^ (if W ≤ M_max b then Nat.log 2 (M_max b / W) else 0)) = ∅ := by
        ext x; simp only [mem_Ioc, notMem_empty, iff_false]
        have : M_max b / 2 ^ (if W ≤ M_max b then Nat.log 2 (M_max b / W) else 0) ≤ M_max b := Nat.div_le_self _ _
        omega
      have hI2 : Ioc W (uT b) = ∅ := by
        dsimp only [uT]; rw [if_neg hgt]
        ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
      rw [hI1, hI2]
  -- Bound on T_of b ≤ 2 * L
  have hT_le_2L : ∀ b < K, (T_of b : ℝ) ≤ 2 * L := fun b hb => by
    dsimp only [T_of]
    split_ifs with hle
    · have hdiv_le : M_max b / W ≤ h := (Nat.div_le_self _ _).trans (hMmax_le_h b hb)
      have hlog2 : Nat.log 2 (M_max b / W) ≤ Nat.log 2 h := Nat.log_mono_right hdiv_le
      have hpow : (2 : ℝ) ^ Nat.log 2 h ≤ (h : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hln := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hln
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]; linarith [Real.exp_one_lt_d9]
        have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
          _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
      have h1 : (Nat.log 2 (M_max b / W) : ℝ) ≤ (Nat.log 2 h : ℝ) := by exact_mod_cast hlog2
      nlinarith
    · positivity
  -- Piece 4a: Exact dyadic blocks
  have hpiece4a :
      ‖∑ b ∈ range K, ∑ t ∈ range (T_of b),
        ∑ m ∈ Ioc (u_of b (t + 1)) (2 * u_of b (t + 1)), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n)‖ ≤
      (K : ℝ) * (2 * L) *
        (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2) +
         4 * (k : ℝ) * L ^ C_beta * (h : ℝ) / Real.exp (L ^ (ε / 8)) +
         (h : ℝ) * L ^ (C_beta - A_pos - 5)) := by
    set Bbox : ℝ :=
      6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2) +
      4 * (k : ℝ) * L ^ C_beta * (h : ℝ) / Real.exp (L ^ (ε / 8)) +
      (h : ℝ) * L ^ (C_beta - A_pos - 5)
    have hBbox_nn : 0 ≤ Bbox := by dsimp [Bbox]; positivity
    have hper_bt : ∀ b ∈ range K, ∀ t ∈ range (T_of b),
        ‖∑ m ∈ Ioc (u_of b (t + 1)) (2 * u_of b (t + 1)), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n)‖ ≤
        Bbox := by
      intro b hb t ht
      have hbK : b < K := mem_range.mp hb
      have htT : t < T_of b := mem_range.mp ht
      have hd := dyadic_halving_decomp W (M_max b) hW1 (fun m => ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n))
      dsimp only at hd
      have hM_props := hd.1 t htT
      set M := u_of b (t + 1)
      set N := pt b
      have hWM : W ≤ M := hM_props.1
      have h2M_le : 2 * M ≤ M_max b := hM_props.2
      have hWN : W ≤ N := hW_le_pt b
      have hMgt : W < M_max b := by omega
      have hprod_lt : M_max b * pt (b + 1) < h := hMmax_prod b hbK hMgt
      have hMN_le : M * N ≤ h := by
        have h1 : M ≤ M_max b := by omega
        have h2 : N ≤ pt (b + 1) := ChowlaBoxRamare.geomPt_mono hκ0.le (Nat.le_succ b)
        exact (Nat.mul_le_mul h1 h2).trans hprod_lt.le
      let β_b : ℕ → ℂ := fun n => if n ∈ Ibox b then βC n else 0
      let α_std : ℕ → ℂ := fun m =>
        (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 z m
      have hIbox_sub : Ibox b ⊆ Ioc N (2 * N) := fun n hn => by
        have h1 := mem_Ioc.mp (mem_filter.mp hn).1
        exact mem_Ioc.mpr ⟨h1.1, h1.2.trans (ChowlaBoxRamare.geomPt_succ_le_two_mul hW4 hκ0.le (by linarith) b)⟩
      have hα_eq : ∀ m ∈ Ioc M (2 * M), αC m = α_std m := fun m hm => by
        have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
        dsimp only [αC, α₀, α_std]; unfold GoldbachQuasiRh.q25
        have hite : ∀ (P : Prop) [Decidable P], (((if P then (1 : ℝ) else 0) : ℝ) : ℂ) = if P then 1 else 0 := by
          intro P _; split_ifs <;> simp
        refine Eq.trans ?_ (by rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_intCast, hite, hite] :
          ((((if m.Coprime h then (1 : ℝ) else 0) * (moebius m : ℝ) * (if ∀ p ∈ m.primeFactors, z < p then (1 : ℝ) else 0)) : ℝ) : ℂ) = _)
        congr 1
        split_ifs with h1 h2 h3 h4 h5 <;> dsimp only [ChowlaCore.isRough] at * <;> first | (exfalso; tauto) | ring
      have hsum_eq :
          (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n)) =
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α_std m * β_b n * F_J_C (h - m * n) := by
        refine sum_congr rfl fun m hm => ?_
        rw [← Finset.sum_subset hIbox_sub]
        · refine sum_congr rfl fun n hn => by dsimp [β_b]; rw [if_pos hn, hα_eq m hm]
        · intro n _ hnot; dsimp [β_b]; rw [if_neg hnot]; ring
      rw [hsum_eq]
      have hβb_bd : ∀ n ∈ Ioc N (2 * N), ‖β_b n‖ ≤ L ^ C_beta := fun n _ => by
        dsimp only [β_b]; split_ifs
        · dsimp [βC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hβgood_bd n
        · rw [norm_zero]; positivity
      have hβb_cop : ∀ n ∈ Ioc N (2 * N), β_b n ≠ 0 → n.Coprime h := fun n _ hnz => by
        dsimp only [β_b, βC, β_good, β_raw] at hnz
        split_ifs at hnz with h1 h2 h3
        · exact h3.1
        all_goals simp at hnz
      have hmn_lt : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), β_b n ≠ 0 → m * n < h := fun m hm n _ hnz => by
        have hnBox : n ∈ Ibox b := by
          dsimp only [β_b] at hnz; by_contra hnot; rw [if_neg hnot] at hnz; exact hnz rfl
        have hm2 := (mem_Ioc.mp hm).2
        have hn2 := (mem_Ioc.mp (mem_filter.mp hnBox).1).2
        exact (Nat.mul_le_mul (hm2.trans h2M_le) hn2).trans_lt hprod_lt
      have hF_J_C_eq : F_J_C = (fun v =>
          if (∀ p ∈ g_sm, ¬ p ∣ v) ∧ ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
            (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v)) then ((moebius v : ℤ) : ℂ) else 0) := by
        funext v; dsimp only [F_J_C, F_J_R]; split_ifs <;> simp
      have hbox_bd := typeII_single_dyadic_box_bound (ε := ε) (A0 := A0) (A_pos := A_pos) (C_beta := C_beta)
        (H := H) (h := h) (M := M) (N := N) (k := k)
        hε0 hH hh1 (by omega) (by omega) hMN_le hApos hCb hP hV_bd
        (fun i p hp => ⟨(hpool_hi i p hp).1, (hpool_hi i p hp).2.1, (hpool_hi i p hp).2.2.trans hWM⟩)
        hpMin4 ha_lt β_b F_J_C F_q hβb_bd hmn_lt
        (fun v => by dsimp [F_J_C]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hF_bdR v)
        hFq_bd (by rw [hF_J_C_eq]; exact hF_supp) (by rw [hF_J_C_eq]; exact hF_fac)
        (fun j hj => by rw [← hz_eq]; exact hMaj M N β_b j hWM hWN hMN_le hβb_bd hβb_cop hj)
        (fun hMN_big j hj => by rw [← hz_eq]; exact hMin M N β_b j hWM hWN hMN_le hMN_big hβb_bd hβb_cop hj)
      dsimp only at hbox_bd
      simpa only [← hz_eq] using hbox_bd
    calc ‖∑ b ∈ range K, ∑ t ∈ range (T_of b),
            ∑ m ∈ Ioc (u_of b (t + 1)) (2 * u_of b (t + 1)), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n)‖
        ≤ ∑ b ∈ range K, ∑ t ∈ range (T_of b),
            ‖∑ m ∈ Ioc (u_of b (t + 1)) (2 * u_of b (t + 1)), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n)‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ b ∈ range K, ∑ _t ∈ range (T_of b), Bbox :=
          sum_le_sum fun b hb => sum_le_sum fun t ht => hper_bt b hb t ht
      _ = ∑ b ∈ range K, (T_of b : ℝ) * Bbox := by simp
      _ ≤ ∑ _b ∈ range K, (2 * L) * Bbox :=
          sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hT_le_2L b (mem_range.mp hb)) hBbox_nn
      _ = (K : ℝ) * (2 * L) * Bbox := by simp; ring
  -- Piece 4b: Singletons {u_of b t}
  have hpiece4b :
      ‖∑ b ∈ range K, ∑ t ∈ range (T_of b),
        if Odd (u_of b t) then ∑ n ∈ Ibox b, αC (u_of b t) * βC n * F_J_C (h - u_of b t * n) else 0‖ ≤
      (2 * L) * L ^ C_beta * ((h : ℝ) / (W : ℝ)) := by
    have hper_b : ∀ b ∈ range K,
        ‖∑ t ∈ range (T_of b),
          if Odd (u_of b t) then ∑ n ∈ Ibox b, αC (u_of b t) * βC n * F_J_C (h - u_of b t * n) else 0‖ ≤
        (2 * L) * L ^ C_beta * (if W < M_max b then ((Ibox b).card : ℝ) else 0) := by
      intro b hb
      by_cases hgt : W < M_max b
      · rw [if_pos hgt]
        have hper_t : ∀ t ∈ range (T_of b),
            ‖if Odd (u_of b t) then ∑ n ∈ Ibox b, αC (u_of b t) * βC n * F_J_C (h - u_of b t * n) else 0‖ ≤
            L ^ C_beta * ((Ibox b).card : ℝ) := fun t _ => by
          split_ifs
          · calc _ ≤ ∑ n ∈ Ibox b, ‖αC (u_of b t) * βC n * F_J_C (h - u_of b t * n)‖ := norm_sum_le _ _
              _ ≤ ∑ _n ∈ Ibox b, L ^ C_beta := sum_le_sum fun n _ => by
                  rw [norm_mul, norm_mul]
                  have h1 : ‖αC (u_of b t)‖ ≤ 1 := by dsimp [αC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hα₀_bd _
                  have h2 : ‖βC n‖ ≤ L ^ C_beta := by dsimp [βC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hβgood_bd n
                  have h3 : ‖F_J_C (h - u_of b t * n)‖ ≤ 1 := by dsimp [F_J_C]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hF_bdR _
                  have h12 : ‖αC (u_of b t)‖ * ‖βC n‖ ≤ L ^ C_beta :=
                    (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
                  exact (mul_le_mul h12 h3 (norm_nonneg _) hLCb_nn).trans_eq (mul_one _)
              _ = L ^ C_beta * ((Ibox b).card : ℝ) := by simp [mul_comm]
          · rw [norm_zero]; exact mul_nonneg hLCb_nn (Nat.cast_nonneg _)
        calc _ ≤ ∑ t ∈ range (T_of b), _ := norm_sum_le _ _
          _ ≤ ∑ _t ∈ range (T_of b), (L ^ C_beta * ((Ibox b).card : ℝ)) := sum_le_sum hper_t
          _ = (T_of b : ℝ) * (L ^ C_beta * ((Ibox b).card : ℝ)) := by simp
          _ ≤ (2 * L) * (L ^ C_beta * ((Ibox b).card : ℝ)) :=
              mul_le_mul_of_nonneg_right (hT_le_2L b (mem_range.mp hb)) (mul_nonneg hLCb_nn (Nat.cast_nonneg _))
          _ = (2 * L) * L ^ C_beta * ((Ibox b).card : ℝ) := by ring
      · rw [if_neg hgt, mul_zero]
        have hT0 : T_of b = 0 := by
          dsimp only [T_of]
          split_ifs with hle
          · have heq : M_max b = W := by omega
            rw [heq, Nat.div_self hW1]; simp
          · rfl
        rw [hT0, range_zero, sum_empty, norm_zero]
    -- Disjoint union of Ibox b for b with W < M_max b lies inside Icc 1 (h / W)
    have hsum_Ibox :
        (∑ b ∈ range K, if W < M_max b then ((Ibox b).card : ℝ) else 0) ≤ (h : ℝ) / (W : ℝ) := by
      rw [← Finset.sum_filter, ← Nat.cast_sum]
      have hdisj : Set.PairwiseDisjoint (((range K).filter (fun b => W < M_max b)) : Set ℕ) Ibox := by
        intro b1 _ b2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
        have hI1 := mem_Ioc.mp (mem_filter.mp h1).1
        have hI2 := mem_Ioc.mp (mem_filter.mp h2).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := ChowlaBoxRamare.geomPt_mono hκ0.le (show b1 + 1 ≤ b2 by omega) (W := W)
          dsimp [pt] at hI1 hI2; omega
        · have := ChowlaBoxRamare.geomPt_mono hκ0.le (show b2 + 1 ≤ b1 by omega) (W := W)
          dsimp [pt] at hI1 hI2; omega
      have hsub_hW : ((range K).filter (fun b => W < M_max b)).biUnion Ibox ⊆ Icc 1 (h / W) := by
        intro n hn
        rcases mem_biUnion.mp hn with ⟨b, hb, hnB⟩
        rcases mem_filter.mp hb with ⟨hbK, hgt⟩
        have hI := mem_Ioc.mp (mem_filter.mp hnB).1
        have hp := hMmax_prod b (mem_range.mp hbK) hgt
        have hWn : W * n < h := (Nat.mul_le_mul hgt.le hI.2).trans_lt hp
        have hn1 : 1 ≤ n := by have := hW_le_pt b; omega
        exact mem_Icc.mpr ⟨hn1, (Nat.le_div_iff_mul_le hW1).mpr (by rw [mul_comm]; exact hWn.le)⟩
      have hcard_nat : ∑ b ∈ (range K).filter (fun b => W < M_max b), (Ibox b).card ≤ h / W := by
        rw [← Finset.card_biUnion hdisj]
        exact (card_le_card hsub_hW).trans (by simp [Nat.card_Icc])
      calc ((∑ b ∈ (range K).filter (fun b => W < M_max b), (Ibox b).card : ℕ) : ℝ)
          ≤ ((h / W : ℕ) : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ (h : ℝ) / (W : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hW1)).mpr (by exact_mod_cast Nat.div_mul_le_self h W)
    calc ‖∑ b ∈ range K, ∑ t ∈ range (T_of b),
            if Odd (u_of b t) then ∑ n ∈ Ibox b, αC (u_of b t) * βC n * F_J_C (h - u_of b t * n) else 0‖
        ≤ ∑ b ∈ range K, ((2 * L) * L ^ C_beta * (if W < M_max b then ((Ibox b).card : ℝ) else 0)) :=
          (norm_sum_le _ _).trans (sum_le_sum hper_b)
      _ = (2 * L) * L ^ C_beta * ∑ b ∈ range K, (if W < M_max b then ((Ibox b).card : ℝ) else 0) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * L) * L ^ C_beta * ((h : ℝ) / (W : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_Ibox (mul_nonneg (by linarith) hLCb_nn)
  -- Piece 4c: Bottom remainder (restore β_good → β_raw ONCE on disjoint union, then typeII_bottom_remainder_bound)
  have huT_lt : ∀ b < K, uT b < 2 * W := fun b _ => by
    dsimp only [uT]
    split_ifs with hgt
    · have hd := dyadic_halving_decomp W (M_max b) hW1 (fun _ => (0 : ℂ))
      exact (hd.2.1 hgt.le).2
    · omega
  have huT_prod : ∀ b < K, uT b * pt (b + 1) < h := fun b hb => by
    dsimp only [uT]
    split_ifs with hgt
    · have hle : u_of b (T_of b) ≤ M_max b := Nat.div_le_self _ _
      exact (Nat.mul_le_mul_right _ hle).trans_lt (hMmax_prod b hb hgt)
    · simp; omega
  have hpiece4c :
      ‖∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n)‖ ≤
      2 * (h : ℝ) * (1 + L) ^ 7 / L ^ C_beta +
      (h : ℝ) * (1 + L) ^ 3 / L ^ A_t + (K : ℝ) * (h : ℝ) ^ (91 / 100 : ℝ) := by
    have hcast_eq :
        (∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n)) =
        (((∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_good n * F_J_R (h - m * n)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast_eq, Complex.norm_real, Real.norm_eq_abs]
    -- Restore β_good → β_raw on disjoint union S_bot
    let S_bot : Finset (ℕ × ℕ) := (range K).biUnion fun b => Ioc W (uT b) ×ˢ Ibox b
    have hdisj_bot : Set.PairwiseDisjoint (range K : Set ℕ) (fun b => Ioc W (uT b) ×ˢ Ibox b) := by
      intro b1 _ b2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro mn h1 h2
      have hI1 := mem_Ioc.mp (mem_filter.mp (mem_product.mp h1).2).1
      have hI2 := mem_Ioc.mp (mem_filter.mp (mem_product.mp h2).2).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := ChowlaBoxRamare.geomPt_mono hκ0.le (show b1 + 1 ≤ b2 by omega) (W := W)
        dsimp [pt] at hI1 hI2; omega
      · have := ChowlaBoxRamare.geomPt_mono hκ0.le (show b2 + 1 ≤ b1 by omega) (W := W)
        dsimp [pt] at hI1 hI2; omega
    have hrestore :
        |(∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_raw n * F_J_R (h - m * n)) -
         (∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_good n * F_J_R (h - m * n))| ≤
        2 * (h : ℝ) * (1 + L) ^ 7 / L ^ C_beta := by
      have heq :
          (∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_raw n * F_J_R (h - m * n)) -
          (∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_good n * F_J_R (h - m * n)) =
          ∑ mn ∈ S_bot, if T_div < mn.2.divisors.card then α₀ mn.1 * β_raw mn.2 * F_J_R (h - mn.1 * mn.2) else 0 := by
        dsimp only [S_bot]
        rw [Finset.sum_biUnion hdisj_bot, ← Finset.sum_sub_distrib]
        refine sum_congr rfl fun b _ => ?_
        rw [Finset.sum_product, ← Finset.sum_sub_distrib]
        refine sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine sum_congr rfl fun n _ => ?_
        dsimp only [β_good]
        by_cases hc : n.divisors.card ≤ T_div
        · rw [if_pos hc, if_neg (by omega), sub_self]
        · rw [if_neg hc, if_pos (by omega)]; ring
      rw [heq]
      have hbd := divisor_truncation_bound hh1 (by omega : 1 ≤ T_div) S_bot
        (fun mn hmn => by
          rcases mem_biUnion.mp hmn with ⟨b, hb, hP⟩
          rcases mem_product.mp hP with ⟨hm, hn⟩
          have hmI := mem_Ioc.mp hm
          have hnI := mem_Ioc.mp (mem_filter.mp hn).1
          have hn1 : 1 ≤ mn.2 := by have := hW_le_pt b; omega
          exact ⟨by omega, hn1, (Nat.mul_le_mul hmI.2 hnI.2).trans_lt (huT_prod b (mem_range.mp hb))⟩)
        α₀ β_raw F_J_R hα₀_bd hβraw_bd hF_bdR
      have hlog_mono : (h : ℝ) * (1 + Real.log (h : ℝ)) ^ 7 / (T_div : ℝ) ≤
          (h : ℝ) * (1 + L) ^ 7 / (T_div : ℝ) := by gcongr
      exact hbd.trans (hlog_mono.trans hdiv_T_le)
    have hbot_raw := typeII_bottom_remainder_bound (ε := ε) (A_t := A_t) (κ := κ) (K := K) (k := k)
      (by omega : 16 ≤ H) hh1 hS₀ hW1 hκ0.le hLpos hS₀_le_H h2W_le_H hprod_le
      g_sm hg_sm Qs J Avoid hJsub hJcard hAvoid uT huT_lt huT_prod hTypeI
    dsimp only at hbot_raw
    have htri :
        |∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_good n * F_J_R (h - m * n)| ≤
        |∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_raw n * F_J_R (h - m * n)| +
        |(∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_raw n * F_J_R (h - m * n)) -
         (∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_good n * F_J_R (h - m * n))| := by
      have h := abs_sub_abs_le_abs_sub
        (∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_good n * F_J_R (h - m * n))
        (∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_raw n * F_J_R (h - m * n))
      rw [abs_sub_comm] at h; linarith
    linarith
  -- Final triangle inequality combining Step 1 + Step 2 + Step 3/4 (Pieces 4a, 4b, 4c)
  have hgood_bound :
      |∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_good n * F_J_R (h - m * n) else 0| ≤
      L ^ C_beta * (h : ℝ) * Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3) +
      (K : ℝ) * (2 * L) *
        (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2) +
         4 * (k : ℝ) * L ^ C_beta * (h : ℝ) / Real.exp (L ^ (ε / 8)) +
         (h : ℝ) * L ^ (C_beta - A_pos - 5)) +
      (2 * L) * L ^ C_beta * ((h : ℝ) / (W : ℝ)) +
      2 * (h : ℝ) * (1 + L) ^ 7 / L ^ C_beta +
      (h : ℝ) * (1 + L) ^ 3 / L ^ A_t + (K : ℝ) * (h : ℝ) ^ (91 / 100 : ℝ) := by
    have hnorm_eq :
        |∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_good n * F_J_R (h - m * n) else 0| =
        ‖∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if 0 < m * n ∧ m * n ≤ h - 1 then αC m * βC n * F_J_C (h - m * n) else 0‖ := by
      rw [hlhs_box_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    have htri1 :
        ‖∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if 0 < m * n ∧ m * n ≤ h - 1 then αC m * βC n * F_J_C (h - m * n) else 0‖ ≤
        ‖(∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if 0 < m * n ∧ m * n ≤ h - 1 then αC m * βC n * F_J_C (h - m * n) else 0) -
          ∑ ab ∈ (range K ×ˢ range K).filter isInt, ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J_C (h - m * n)‖ +
        ‖∑ ab ∈ (range K ×ˢ range K).filter isInt, ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J_C (h - m * n)‖ := by
      have := norm_add_le
        ((∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if 0 < m * n ∧ m * n ≤ h - 1 then αC m * βC n * F_J_C (h - m * n) else 0) -
          ∑ ab ∈ (range K ×ˢ range K).filter isInt, ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J_C (h - m * n))
        (∑ ab ∈ (range K ×ˢ range K).filter isInt, ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J_C (h - m * n))
      rwa [sub_add_cancel] at this
    have hint_bd :
        ‖∑ ab ∈ (range K ×ˢ range K).filter isInt, ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J_C (h - m * n)‖ ≤
        ‖∑ b ∈ range K, ∑ t ∈ range (T_of b),
          ∑ m ∈ Ioc (u_of b (t + 1)) (2 * u_of b (t + 1)), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n)‖ +
        ‖∑ b ∈ range K, ∑ t ∈ range (T_of b),
          if Odd (u_of b t) then ∑ n ∈ Ibox b, αC (u_of b t) * βC n * F_J_C (h - u_of b t * n) else 0‖ +
        ‖∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, αC m * βC n * F_J_C (h - m * n)‖ := by
      rw [hcollapse, hdyad_split]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hbox' :
        ‖(∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if 0 < m * n ∧ m * n ≤ h - 1 then αC m * βC n * F_J_C (h - m * n) else 0) -
          ∑ ab ∈ (range K ×ˢ range K).filter isInt, ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J_C (h - m * n)‖ ≤
        L ^ C_beta * (h : ℝ) * Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3) :=
      hbox.trans hBnd_bound
    linarith
  have htri_all :
      |∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_raw n * F_J_R (h - m * n) else 0| ≤
      |∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_good n * F_J_R (h - m * n) else 0| +
      |(∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_raw n * F_J_R (h - m * n) else 0) -
       (∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_good n * F_J_R (h - m * n) else 0)| := by
    have := abs_add_le
      (∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_good n * F_J_R (h - m * n) else 0)
      ((∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_raw n * F_J_R (h - m * n) else 0) -
       (∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h, if m * n < h then α₀ m * β_good n * F_J_R (h - m * n) else 0))
    rwa [add_sub_cancel] at this
  exact htri_all.trans ((add_le_add hgood_bound htrunc_global).trans_eq (by ring))

end
end ChowlaTop
