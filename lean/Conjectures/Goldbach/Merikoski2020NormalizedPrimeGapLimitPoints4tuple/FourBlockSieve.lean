import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.PairUpper
import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.WeightBoundsR
import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.MaynardDiag

open Finset BigOperators
open scoped Classical

namespace Merikoski4

/-!
Four-block Paley-Zygmund prime sieve and consecutive-prime gap extraction for
`Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple`.
-/

/-- Block Paley-Zygmund lower bound: if `S1 / (m * S2_lo) + S1 * S3_hi / S2_lo^2 < 4`,
then the weighted probability of hitting at least one prime in the block exceeds `1 / 4`. -/
lemma paley_zygmund_block_prob {m : ℕ} (hm : 1 ≤ m) (N0 : Finset ℕ) (w : ℕ → ℝ)
    (hw_nn : ∀ n ∈ N0, 0 ≤ w n) (h : Fin m → ℕ)
    {S2_lo S3_hi : ℝ} (hS1_pos : 0 < ∑ n ∈ N0, w n) (hS2_pos : 0 < S2_lo) (hS3_nn : 0 ≤ S3_hi)
    (hS2_ge : ∀ k : Fin m, S2_lo ≤ ∑ n ∈ N0.filter (fun n => (n + h k).Prime), w n)
    (hS3_le : ∀ k1 k2 : Fin m, k1 ≠ k2 →
      (∑ n ∈ N0.filter (fun n => (n + h k1).Prime ∧ (n + h k2).Prime), w n) ≤ S3_hi)
    (hratio : (∑ n ∈ N0, w n) / ((m : ℝ) * S2_lo) + (∑ n ∈ N0, w n) * S3_hi / S2_lo ^ 2 < 4) :
    (1 / 4 : ℝ) * (∑ n ∈ N0, w n) <
      ∑ n ∈ N0.filter (fun n => ∃ k : Fin m, (n + h k).Prime), w n := by
  set S1 := ∑ n ∈ N0, w n
  set N_hit := N0.filter (fun n => ∃ k : Fin m, (n + h k).Prime)
  let Z : ℕ → ℝ := fun n => ∑ k : Fin m, if (n + h k).Prime then (1 : ℝ) else 0
  have hZ_nn : ∀ n, 0 ≤ Z n := fun n => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hZ_zero : ∀ n ∈ N0, n ∉ N_hit → Z n = 0 := fun n hn hnot => by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnp : ¬ (n + h k).Prime := fun hp => hnot (Finset.mem_filter.mpr ⟨hn, k, hp⟩)
    simp [hnp]
  -- First moment `T = ∑ n ∈ N0, w n * Z n = ∑ k, S2_k ≥ m * S2_lo`
  set T := ∑ n ∈ N0, w n * Z n
  have hT_eq : T = ∑ k : Fin m, ∑ n ∈ N0.filter (fun n => (n + h k).Prime), w n := by
    dsimp only [T, Z]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  have hT_ge : (m : ℝ) * S2_lo ≤ T := by
    rw [hT_eq]
    calc (m : ℝ) * S2_lo = ∑ _k : Fin m, S2_lo := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k : Fin m, ∑ n ∈ N0.filter (fun n => (n + h k).Prime), w n := Finset.sum_le_sum fun k _ => hS2_ge k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hT_pos : 0 < T := lt_of_lt_of_le (mul_pos hm_pos hS2_pos) hT_ge
  -- Second moment `∑ n ∈ N0, w n * (Z n)^2 ≤ T + m^2 * S3_hi`
  have h2_le : (∑ n ∈ N0, w n * (Z n) ^ 2) ≤ T + (m : ℝ) ^ 2 * S3_hi := by
    have hexp : (∑ n ∈ N0, w n * (Z n) ^ 2) =
        ∑ k1 : Fin m, ∑ k2 : Fin m, ∑ n ∈ N0.filter (fun n => (n + h k1).Prime ∧ (n + h k2).Prime), w n := by
      have hpt : ∀ n ∈ N0, w n * (Z n) ^ 2 =
          ∑ k1 : Fin m, ∑ k2 : Fin m, if (n + h k1).Prime ∧ (n + h k2).Prime then w n else 0 := fun n _ => by
        dsimp only [Z]; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k1 _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k2 _ => by by_cases h1 : (n + h k1).Prime <;> by_cases h2 : (n + h k2).Prime <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k1 _ => ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k2 _ => (Finset.sum_filter _ _).symm
    rw [hexp]
    have hsplit : (∑ k1 : Fin m, ∑ k2 : Fin m, ∑ n ∈ N0.filter (fun n => (n + h k1).Prime ∧ (n + h k2).Prime), w n) =
        T + ∑ k1 : Fin m, ∑ k2 ∈ Finset.univ.erase k1,
          ∑ n ∈ N0.filter (fun n => (n + h k1).Prime ∧ (n + h k2).Prime), w n := by
      rw [hT_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k1)]
      congr 1; exact Finset.sum_congr (by ext n; simp [and_self]) fun _ _ => rfl
    rw [hsplit]
    have hoff : (∑ k1 : Fin m, ∑ k2 ∈ Finset.univ.erase k1,
          ∑ n ∈ N0.filter (fun n => (n + h k1).Prime ∧ (n + h k2).Prime), w n) ≤ (m : ℝ) ^ 2 * S3_hi := by
      calc _ ≤ ∑ k1 : Fin m, ∑ _k2 ∈ Finset.univ.erase k1, S3_hi :=
            Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 hk2 => hS3_le k1 k2 (Finset.mem_erase.mp hk2).1.symm
        _ ≤ ∑ _k1 : Fin m, ∑ _k2 : Fin m, S3_hi :=
            Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hS3_nn
        _ = (m : ℝ) ^ 2 * S3_hi := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith
  -- Cauchy-Schwarz: `T^2 ≤ (∑_{n ∈ N_hit} w n) * (∑_{n ∈ N0} w n * (Z n)^2)`
  have hT_hit : T = ∑ n ∈ N_hit, Real.sqrt (w n) * (Real.sqrt (w n) * Z n) := by
    dsimp only [T]
    rw [← Finset.sum_subset (Finset.filter_subset _ N0) fun n hn hnot => by rw [hZ_zero n hn hnot, mul_zero]]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnn := hw_nn n (Finset.mem_filter.mp hn).1
    rw [← mul_assoc, Real.mul_self_sqrt hnn]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq N_hit (fun n => Real.sqrt (w n)) (fun n => Real.sqrt (w n) * Z n)
  rw [← hT_hit] at hcs
  have hcs1 : (∑ n ∈ N_hit, (Real.sqrt (w n)) ^ 2) = ∑ n ∈ N_hit, w n :=
    Finset.sum_congr rfl fun n hn => Real.sq_sqrt (hw_nn n (Finset.mem_filter.mp hn).1)
  have hcs2 : (∑ n ∈ N_hit, (Real.sqrt (w n) * Z n) ^ 2) ≤ ∑ n ∈ N0, w n * (Z n) ^ 2 := by
    have heq : (∑ n ∈ N_hit, (Real.sqrt (w n) * Z n) ^ 2) = ∑ n ∈ N_hit, w n * (Z n) ^ 2 :=
      Finset.sum_congr rfl fun n hn => by rw [mul_pow, Real.sq_sqrt (hw_nn n (Finset.mem_filter.mp hn).1)]
    rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ N0) fun n hn _ => mul_nonneg (hw_nn n hn) (sq_nonneg _)
  rw [hcs1] at hcs
  have hcs_fin : T ^ 2 ≤ (∑ n ∈ N_hit, w n) * (T + (m : ℝ) ^ 2 * S3_hi) :=
    hcs.trans (mul_le_mul_of_nonneg_left (hcs2.trans h2_le) (Finset.sum_nonneg fun n hn => hw_nn n (Finset.mem_filter.mp hn).1))
  -- Compare `S1 * (T + m^2 * S3_hi) < 4 * T^2`
  have hlt_main : S1 * (T + (m : ℝ) ^ 2 * S3_hi) < 4 * T ^ 2 := by
    have h1 : S1 / T ≤ S1 / ((m : ℝ) * S2_lo) := div_le_div_of_nonneg_left hS1_pos.le (mul_pos hm_pos hS2_pos) hT_ge
    have h2 : S1 * ((m : ℝ) ^ 2 * S3_hi) / T ^ 2 ≤ S1 * S3_hi / S2_lo ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_pos hm_pos hS2_pos).le hT_ge 2
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ S1 * ((m : ℝ) ^ 2 * S3_hi)) (pow_pos (mul_pos hm_pos hS2_pos) 2) hsq
      refine hdiv.trans_eq ?_; rw [mul_pow]; field_simp [hm_pos.ne', hS2_pos.ne']
    have hsum_lt : S1 / T + S1 * ((m : ℝ) ^ 2 * S3_hi) / T ^ 2 < 4 := by linarith
    have hmul := mul_lt_mul_of_pos_right hsum_lt (pow_pos hT_pos 2)
    have hre : (S1 / T + S1 * ((m : ℝ) ^ 2 * S3_hi) / T ^ 2) * T ^ 2 = S1 * (T + (m : ℝ) ^ 2 * S3_hi) := by
      field_simp [hT_pos.ne']
    linarith
  have hden_pos : 0 < T + (m : ℝ) ^ 2 * S3_hi := by positivity
  nlinarith

/-- Pigeonhole over 4 blocks: if each block has weighted hit probability `> 1 / 4`,
then some `n ∈ N0` hits primes in at least two distinct blocks `r1 < r2`. -/
lemma exists_two_blocks_hit_of_quarter_prob {m : ℕ} (N0 : Finset ℕ) (w : ℕ → ℝ)
    (hw_nn : ∀ n ∈ N0, 0 ≤ w n) (h : Fin 4 → Fin m → ℕ)
    (hprob : ∀ r : Fin 4, (1 / 4 : ℝ) * (∑ n ∈ N0, w n) <
      ∑ n ∈ N0.filter (fun n => ∃ k : Fin m, (n + h r k).Prime), w n) :
    ∃ n ∈ N0, ∃ r1 r2 : Fin 4, r1 < r2 ∧
      (∃ k1 : Fin m, (n + h r1 k1).Prime) ∧ (∃ k2 : Fin m, (n + h r2 k2).Prime) := by
  have hsum4 : (∑ n ∈ N0, w n) <
      ∑ r : Fin 4, ∑ n ∈ N0.filter (fun n => ∃ k : Fin m, (n + h r k).Prime), w n := by
    have h1 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 4)))
      (Finset.univ_nonempty) fun r _ => hprob r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  have hswap : (∑ r : Fin 4, ∑ n ∈ N0.filter (fun n => ∃ k : Fin m, (n + h r k).Prime), w n) =
      ∑ n ∈ N0, w n * (((Finset.univ.filter (fun r : Fin 4 => ∃ k : Fin m, (n + h r k).Prime)).card : ℕ) : ℝ) := by
    have h1 : ∀ r : Fin 4, (∑ n ∈ N0.filter (fun n => ∃ k : Fin m, (n + h r k).Prime), w n) =
        ∑ n ∈ N0, if (∃ k : Fin m, (n + h r k).Prime) then w n else 0 := fun r => Finset.sum_filter _ _
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap] at hsum4
  by_contra hnone; push Not at hnone
  have hle1 : ∀ n ∈ N0, ((Finset.univ.filter (fun r : Fin 4 => ∃ k : Fin m, (n + h r k).Prime)).card : ℝ) ≤ 1 := fun n hn => by
    have hnat : (Finset.univ.filter (fun r : Fin 4 => ∃ k : Fin m, (n + h r k).Prime)).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨r1, hr1, r2, hr2, hne⟩ := Finset.one_lt_card.mp hgt
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · obtain ⟨k2, hk2⟩ := (Finset.mem_filter.mp hr2).2
        exact hnone n hn r1 r2 hlt (Finset.mem_filter.mp hr1).2 k2 hk2
      · obtain ⟨k1, hk1⟩ := (Finset.mem_filter.mp hr1).2
        exact hnone n hn r2 r1 hgt' (Finset.mem_filter.mp hr2).2 k1 hk1
    exact_mod_cast hnat
  have hle_S1 : (∑ n ∈ N0, w n * (((Finset.univ.filter (fun r : Fin 4 => ∃ k : Fin m, (n + h r k).Prime)).card : ℕ) : ℝ)) ≤
      ∑ n ∈ N0, w n := Finset.sum_le_sum fun n hn => by
    simpa [mul_one] using mul_le_mul_of_nonneg_left (hle1 n hn) (hw_nn n hn)
  linarith

/-- Extract consecutive primes `p < q` from a 2-block hit `n` under a Rankin cover of `[1, Hmax]`. -/
lemma extract_consecutive_primes_from_hit {m X X₀ Hmax W' v0 n : ℕ}
    {β : Fin 4 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hβ : ∀ i j : Fin 4, i < j → β i < β j)
    (hX_X0 : max X₀ 3 ≤ X) (hH_lt_X : Hmax < X) (hnI : n ∈ Finset.Icc X (2 * X))
    (hnW : n % W' = v0 % W') (hlogX_pos : 0 < Real.log (X : ℝ))
    (hlog_close : (β 3 - β 0 + 2) * (2 / Real.log (X : ℝ)) < ε / 4)
    {h : Fin 4 → Fin m → ℕ}
    (hh : ∀ r k, (β r - β 0 + 1) * Real.log (X : ℝ) < (h r k : ℝ) ∧
      (h r k : ℝ) < (β r - β 0 + 1 + min (ε / 4) (min ((min (β 1 - β 0) (min (β 2 - β 1) (β 3 - β 2))) / 4) ((10 : ℝ)⁻¹ ^ 8 / 2))) * Real.log (X : ℝ) ∧
      h r k ≤ Hmax)
    (hcov : ∀ t ∈ Finset.Icc 1 Hmax, (∀ r k, t ≠ h r k) →
      ∃ d : ℕ, d.Prime ∧ d ∣ W' ∧ d ∣ v0 + t ∧ d ≤ Hmax)
    (r1 r2 : Fin 4) (hr12 : r1 < r2)
    (hk1 : ∃ k1 : Fin m, (n + h r1 k1).Prime) (hk2 : ∃ k2 : Fin m, (n + h r2 k2).Prime) :
    ∃ (i j : Fin 4), i < j ∧ ∃ p q : ℕ,
      max X₀ 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      (∀ m ∈ Finset.Ioc p (q - 1), ¬ m.Prime) ∧
      |(((q - p : ℕ) : ℝ) / Real.log (p : ℝ)) - (β j - β i)| < ε := by
  set β' : Fin 4 → ℝ := fun r => β r - β 0 + 1
  set gapMin : ℝ := min (β 1 - β 0) (min (β 2 - β 1) (β 3 - β 2))
  set ε' : ℝ := min (ε / 4) (min (gapMin / 4) ((10 : ℝ)⁻¹ ^ 8 / 2))
  have hβ'_sep : ∀ a b : Fin 4, a < b → gapMin ≤ β b - β a := fun a b hab => by
    have h01 : gapMin ≤ β ⟨1, by decide⟩ - β ⟨0, by decide⟩ := min_le_left _ _
    have h12 : gapMin ≤ β ⟨2, by decide⟩ - β ⟨1, by decide⟩ := (min_le_right _ _).trans (min_le_left _ _)
    have h23 : gapMin ≤ β ⟨3, by decide⟩ - β ⟨2, by decide⟩ := (min_le_right _ _).trans (min_le_right _ _)
    have h01p : 0 < β ⟨1, by decide⟩ - β ⟨0, by decide⟩ := sub_pos.mpr (hβ 0 1 (by decide))
    have h12p : 0 < β ⟨2, by decide⟩ - β ⟨1, by decide⟩ := sub_pos.mpr (hβ 1 2 (by decide))
    have h23p : 0 < β ⟨3, by decide⟩ - β ⟨2, by decide⟩ := sub_pos.mpr (hβ 2 3 (by decide))
    fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide)) <;> linarith only [h01, h12, h23, h01p, h12p, h23p]
  have hε'_gap : ∀ a b : Fin 4, a < b → ε' < β b - β a := fun a b hab => by
    have h1 := hβ'_sep a b hab
    have h2 : 0 < β b - β a := sub_pos.mpr (hβ a b hab)
    have h3 : ε' ≤ gapMin / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hh_lt : ∀ a b : Fin 4, a < b → ∀ k1 k2 : Fin m, h a k1 < h b k2 := fun a b hab k1 k2 => by
    have h1 := (hh a k1).2.1
    have h2 := (hh b k2).1
    have h3 := hε'_gap a b hab
    have hltR : (h a k1 : ℝ) < (h b k2 : ℝ) := by
      have hm := mul_lt_mul_of_pos_right (show β a - β 0 + 1 + ε' < β b - β 0 + 1 by linarith) hlogX_pos
      linarith
    exact_mod_cast hltR
  set S := Finset.univ.filter (fun r : Fin 4 => ∃ k : Fin m, (n + h r k).Prime)
  have hr1S : r1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩
  have hr2S : r2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2⟩
  set i := S.min' ⟨r1, hr1S⟩
  have hiS : i ∈ S := Finset.min'_mem S ⟨r1, hr1S⟩
  have hi_le : ∀ r ∈ S, i ≤ r := fun r hr => Finset.min'_le S r hr
  have hS2_ne : (S.erase i).Nonempty := ⟨r2, Finset.mem_erase.mpr ⟨(lt_of_le_of_lt (hi_le r1 hr1S) hr12).ne', hr2S⟩⟩
  set j := (S.erase i).min' hS2_ne
  have hjS2 : j ∈ S.erase i := Finset.min'_mem (S.erase i) hS2_ne
  have hjS : j ∈ S := (Finset.mem_erase.mp hjS2).2
  have hij : i < j := lt_of_le_of_ne (hi_le j hjS) (Finset.mem_erase.mp hjS2).1.symm
  have hno_mid : ∀ r : Fin 4, i < r → r < j → r ∉ S := fun r hir hrj hrS => by
    have hle := Finset.min'_le (S.erase i) r (Finset.mem_erase.mpr ⟨hir.ne', hrS⟩)
    exact not_lt.mpr hle hrj
  -- Pick max prime shift `t1` in block `i`, min prime shift `t2` in block `j`
  set Ti := (Finset.univ.filter (fun k : Fin m => (n + h i k).Prime)).image (h i)
  set Tj := (Finset.univ.filter (fun k : Fin m => (n + h j k).Prime)).image (h j)
  have hTi_ne : Ti.Nonempty := by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hiS).2
    exact ⟨h i k, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩⟩
  have hTj_ne : Tj.Nonempty := by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hjS).2
    exact ⟨h j k, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩⟩
  set t1 := Ti.max' hTi_ne
  set t2 := Tj.min' hTj_ne
  obtain ⟨k1, hk1_f, ht1_eq⟩ := Finset.mem_image.mp (Finset.max'_mem Ti hTi_ne)
  obtain ⟨k2, hk2_f, ht2_eq⟩ := Finset.mem_image.mp (Finset.min'_mem Tj hTj_ne)
  change h i k1 = t1 at ht1_eq
  change h j k2 = t2 at ht2_eq
  have hp_pr : (n + t1).Prime := ht1_eq ▸ (Finset.mem_filter.mp hk1_f).2
  have hq_pr : (n + t2).Prime := ht2_eq ▸ (Finset.mem_filter.mp hk2_f).2
  have ht12 : t1 < t2 := by rw [← ht1_eq, ← ht2_eq]; exact hh_lt i j hij k1 k2
  refine ⟨i, j, hij, n + t1, n + t2, ?_, by omega, hp_pr, hq_pr, ?_, ?_⟩
  · have := (Finset.mem_Icc.mp hnI).1; omega
  · intro m hm hmp
    obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hm
    have hm_gt_n : n < m := by omega
    set t := m - n
    have hmt : m = n + t := by omega
    have ht_lo : t1 < t := by omega
    have ht_hi : t < t2 := by omega
    have ht_H : t ≤ Hmax := by have := (hh j k2).2.2; rw [ht2_eq] at this; omega
    have ht_1 : 1 ≤ t := by omega
    by_cases hex : ∃ r k, t = h r k
    · obtain ⟨r, k, htrk⟩ := hex
      rcases lt_trichotomy r i with hri | rfl | hir
      · have := hh_lt r i hri k k1; omega
      · have hmem : h i k ∈ Ti := Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← htrk, ← hmt]⟩, rfl⟩
        have := Finset.le_max' Ti (h i k) hmem; omega
      · rcases lt_trichotomy r j with hrj | rfl | hjr
        · exact hno_mid r hir hrj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, by rwa [← htrk, ← hmt]⟩)
        · have hmem : h j k ∈ Tj := Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← htrk, ← hmt]⟩, rfl⟩
          have := Finset.min'_le Tj (h j k) hmem; omega
        · have := hh_lt j r hjr k2 k; omega
    · push Not at hex
      obtain ⟨d, hdp, hdW, hdv, hdH⟩ := hcov t (Finset.mem_Icc.mpr ⟨ht_1, ht_H⟩) hex
      have hdm : d ∣ m := by
        rw [hmt, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
        have hnv : n % d = v0 % d := by
          rw [← Nat.mod_mod_of_dvd n hdW, hnW, Nat.mod_mod_of_dvd v0 hdW]
        rw [hnv, ← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]; exact hdv
      have hd_lt_m : d < m := by have := (Finset.mem_Icc.mp hnI).1; omega
      exact (Nat.prime_dvd_prime_iff_eq hdp hmp).mp hdm |> fun h => by omega
  · -- Gap accuracy: `|(t2 - t1) / log(n + t1) - (β j - β i)| < ε`
    have hsub : n + t2 - (n + t1) = t2 - t1 := by omega
    rw [hsub]
    have hgap_lo : (β j - β i - ε') * Real.log (X : ℝ) < ((t2 - t1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub ht12.le, ← ht1_eq, ← ht2_eq]
      have h1 := (hh i k1).2.1; have h2 := (hh j k2).1
      linarith [show (β j - β i - ε') * Real.log (X : ℝ) = (β j - β 0 + 1) * Real.log (X : ℝ) - (β i - β 0 + 1 + ε') * Real.log (X : ℝ) by ring]
    have hgap_hi : ((t2 - t1 : ℕ) : ℝ) < (β j - β i + ε') * Real.log (X : ℝ) := by
      rw [Nat.cast_sub ht12.le, ← ht1_eq, ← ht2_eq]
      have h1 := (hh i k1).1; have h2 := (hh j k2).2.1
      linarith [show (β j - β i + ε') * Real.log (X : ℝ) = (β j - β 0 + 1 + ε') * Real.log (X : ℝ) - (β i - β 0 + 1) * Real.log (X : ℝ) by ring]
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hlogp_ge : Real.log (X : ℝ) ≤ Real.log ((n + t1 : ℕ) : ℝ) :=
      Real.log_le_log hX_pos (by have := (Finset.mem_Icc.mp hnI).1; exact_mod_cast (show X ≤ n + t1 by omega))
    have hlogp_le : Real.log ((n + t1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) + 2 := by
      have hle3 : ((n + t1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by
        have := (Finset.mem_Icc.mp hnI).2; have := (hh i k1).2.2; rw [ht1_eq] at this
        exact_mod_cast (show n + t1 ≤ 3 * X by omega)
      have hl := Real.log_le_log (by exact_mod_cast hp_pr.pos) hle3
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at hl
      have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
      linarith
    have hlogp_pos : 0 < Real.log ((n + t1 : ℕ) : ℝ) := lt_of_lt_of_le hlogX_pos hlogp_ge
    have hgap_X : |((t2 - t1 : ℕ) : ℝ) / Real.log (X : ℝ) - (β j - β i)| < ε / 4 := by
      have hε'_le : ε' ≤ ε / 4 := min_le_left _ _
      rw [abs_lt]
      constructor
      · have h1 := (lt_div_iff₀ hlogX_pos).mpr hgap_lo; linarith
      · have h1 := (div_lt_iff₀ hlogX_pos).mpr hgap_hi; linarith
    have hdiff_log : |((t2 - t1 : ℕ) : ℝ) / Real.log ((n + t1 : ℕ) : ℝ) - ((t2 - t1 : ℕ) : ℝ) / Real.log (X : ℝ)| < ε / 4 := by
      have hnn : 0 ≤ ((t2 - t1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hle_t : ((t2 - t1 : ℕ) : ℝ) / Real.log ((n + t1 : ℕ) : ℝ) ≤ ((t2 - t1 : ℕ) : ℝ) / Real.log (X : ℝ) :=
        div_le_div_of_nonneg_left hnn hlogX_pos hlogp_ge
      rw [abs_of_nonpos (sub_nonpos.mpr hle_t), neg_sub]
      have hre : ((t2 - t1 : ℕ) : ℝ) / Real.log (X : ℝ) - ((t2 - t1 : ℕ) : ℝ) / Real.log ((n + t1 : ℕ) : ℝ) =
          (((t2 - t1 : ℕ) : ℝ) / Real.log (X : ℝ)) * ((Real.log ((n + t1 : ℕ) : ℝ) - Real.log (X : ℝ)) / Real.log ((n + t1 : ℕ) : ℝ)) := by
        field_simp [hlogX_pos.ne', hlogp_pos.ne']
      rw [hre]
      have h1 : ((t2 - t1 : ℕ) : ℝ) / Real.log (X : ℝ) ≤ β 3 - β 0 + 2 := by
        have hbj : β j ≤ β 3 := by rcases eq_or_lt_of_le (show j ≤ (3 : Fin 4) from Fin.le_last j) with h3 | h3; rw [h3]; exact (hβ j 3 h3).le
        have hbi : β 0 ≤ β i := by rcases eq_or_lt_of_le (show (0 : Fin 4) ≤ i from Fin.zero_le i) with h0 | h0; rw [← h0]; exact (hβ 0 i h0).le
        have hε1 : ε' ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)
        have hhi := (div_lt_iff₀ hlogX_pos).mpr hgap_hi
        linarith
      have h2 : (Real.log ((n + t1 : ℕ) : ℝ) - Real.log (X : ℝ)) / Real.log ((n + t1 : ℕ) : ℝ) ≤ 2 / Real.log (X : ℝ) :=
        div_le_div₀ (by norm_num) (by linarith) hlogX_pos hlogp_ge
      have hprod := mul_le_mul h1 h2 (by positivity) (by have := hβ 0 3 (by decide); linarith)
      linarith
    have htri := abs_sub_le (((t2 - t1 : ℕ) : ℝ) / Real.log ((n + t1 : ℕ) : ℝ))
      (((t2 - t1 : ℕ) : ℝ) / Real.log (X : ℝ)) (β j - β i)
    linarith

/-- Pure algebraic verification that the Paley-Zygmund ratio `S1/(m*S2_lo) + S1*S3_hi/S2_lo^2 < 4`. -/
lemma sieve_ratio_lt_four {X W' phiW' W phiW logX logR I1 J1 S1 S2_lo S3_hi : ℝ}
    (hX : 0 < X) (hW' : 0 < W') (hphiW' : 0 < phiW') (hW : 0 < W) (hphiW : 0 < phiW)
    (hlogX : 0 < logX) (hlogR : (4 / (10 ^ 8 : ℝ)) * logX ≤ logR)
    (hI1_pos : 0 < I1) (hJ1_pos : 0 < J1)
    (hI1_hi : I1 ≤ 2 * (phiW / W) * logR / A_fixed)
    (hJ1_lo : (phiW / W) * logR * Real.log (1 + A_fixed / 4) / (2 * A_fixed) ≤ J1)
    (heul : (phiW' / W') * (W / phiW) ≤ 25)
    (hS1_hi : S1 ≤ (1 + 2 / (10 ^ 7 : ℝ)) * (X / W') * I1 ^ K_fixed)
    (hS2_eq : S2_lo = (1 - 12 / (10 ^ 7 : ℝ)) * (X / (phiW' * logX)) * J1 ^ 2 * I1 ^ (K_fixed - 1))
    (hS3_eq : S3_hi = (3999979 / 1000000 : ℝ) * (W' / phiW') * (X / (phiW' * logX ^ 2)) * J1 ^ 4 * I1 ^ (K_fixed - 2)) :
    S1 / ((m_fixed : ℝ) * S2_lo) + S1 * S3_hi / S2_lo ^ 2 < 4 := by
  have hm2 : 2 ≤ m_fixed := m_fixed_bounds.1
  have hK2 : 2 ≤ K_fixed := by unfold K_fixed; omega
  have hA_pos : 0 < A_fixed := by linarith only [A_fixed_ge_100]
  have hlogA := log_one_add_A_fixed_bounds
  have hlogA_pos : 0 < Real.log (1 + A_fixed / 4) := by linarith [hlogA.1, show (0 : ℝ) < (10 : ℝ) ^ 25 by norm_num]
  have hlogR_pos : 0 < logR := lt_of_lt_of_le (by positivity) hlogR
  have hS2_pos : 0 < S2_lo := by rw [hS2_eq]; positivity
  have hS3_nn : 0 ≤ S3_hi := by rw [hS3_eq]; positivity
  have hm_pos : (0 : ℝ) < (m_fixed : ℝ) := by exact_mod_cast (show 0 < m_fixed by omega)
  -- Term 2: `S1 * S3_hi / S2_lo^2 ≤ 3.999991`
  have hterm2 : S1 * S3_hi / S2_lo ^ 2 ≤ 3999991 / 1000000 := by
    have hnum : S1 * S3_hi ≤ ((1 + 2 / (10 ^ 7 : ℝ)) * (X / W') * I1 ^ K_fixed) * S3_hi :=
      mul_le_mul_of_nonneg_right hS1_hi hS3_nn
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg S2_lo)
    have hI_pow : I1 ^ K_fixed * I1 ^ (K_fixed - 2) = (I1 ^ (K_fixed - 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    have hcancel : (((1 + 2 / (10 ^ 7 : ℝ)) * (X / W') * I1 ^ K_fixed) * S3_hi) / S2_lo ^ 2 =
        ((1 + 2 / (10 ^ 7 : ℝ)) * (3999979 / 1000000 : ℝ)) / (1 - 12 / (10 ^ 7 : ℝ)) ^ 2 := by
      rw [hS2_eq, hS3_eq]
      have hIp : (I1 ^ (K_fixed - 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ hI1_pos.ne')
      have hJ4 : J1 ^ 4 ≠ 0 := pow_ne_zero 4 hJ1_pos.ne'
      have hLHS : ((1 + 2 / (10 ^ 7 : ℝ)) * (X / W') * I1 ^ K_fixed) *
            ((3999979 / 1000000 : ℝ) * (W' / phiW') * (X / (phiW' * logX ^ 2)) * J1 ^ 4 * I1 ^ (K_fixed - 2)) =
          ((1 + 2 / (10 ^ 7 : ℝ)) * (3999979 / 1000000 : ℝ)) *
            ((X / W') * (W' / phiW') * (X / (phiW' * logX ^ 2))) * J1 ^ 4 * (I1 ^ K_fixed * I1 ^ (K_fixed - 2)) := by ring
      have hDEN : ((1 - 12 / (10 ^ 7 : ℝ)) * (X / (phiW' * logX)) * J1 ^ 2 * I1 ^ (K_fixed - 1)) ^ 2 =
          (1 - 12 / (10 ^ 7 : ℝ)) ^ 2 * (X / (phiW' * logX)) ^ 2 * J1 ^ 4 * (I1 ^ (K_fixed - 1)) ^ 2 := by ring
      rw [hLHS, hI_pow, hDEN]
      field_simp [hX.ne', hW'.ne', hphiW'.ne', hlogX.ne', hIp, hJ4]
    rw [hcancel] at hdiv
    exact hdiv.trans (by norm_num)
  -- Term 1: `S1 / (m * S2_lo) ≤ 2 / 10^6`
  have hterm1 : S1 / ((m_fixed : ℝ) * S2_lo) ≤ 2 / (10 ^ 6 : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hS1_hi (mul_pos hm_pos hS2_pos).le
    have hI_split : I1 ^ K_fixed = I1 * I1 ^ (K_fixed - 1) := by
      conv_lhs => rw [show K_fixed = (K_fixed - 1) + 1 by omega, pow_succ, mul_comm]
    have hsimp : ((1 + 2 / (10 ^ 7 : ℝ)) * (X / W') * I1 ^ K_fixed) / ((m_fixed : ℝ) * S2_lo) =
        ((1 + 2 / (10 ^ 7 : ℝ)) / (1 - 12 / (10 ^ 7 : ℝ))) * ((phiW' / W') * logX) / ((m_fixed : ℝ) * (J1 ^ 2 / I1)) := by
      rw [hS2_eq, hI_split]
      have hIp : I1 ^ (K_fixed - 1) ≠ 0 := pow_ne_zero _ hI1_pos.ne'
      field_simp [hX.ne', hW'.ne', hphiW'.ne', hlogX.ne', hI1_pos.ne', hJ1_pos.ne', hIp, hm_pos.ne']
    rw [hsimp] at hdiv
    -- Lower bound `m_fixed * (J1^2 / I1) ≥ (phiW / W) * logX * (10^9 / 64)`
    have hJ2_div_I : (phiW / W) * logR * (Real.log (1 + A_fixed / 4)) ^ 2 / (8 * A_fixed) ≤ J1 ^ 2 / I1 := by
      have hJ2 := pow_le_pow_left₀ (by positivity) hJ1_lo 2
      have h1 := div_le_div₀ (by positivity) hJ2 hI1_pos hI1_hi
      refine le_trans ?_ h1
      exact le_of_eq (by field_simp [hphiW.ne', hW.ne', hlogR_pos.ne', hA_pos.ne']; ring)
    have hm_lo := m_fixed_bounds.2.1
    have hprod_m : (phiW / W) * logX * ((10 : ℝ) ^ 9 / 64) ≤ (m_fixed : ℝ) * (J1 ^ 2 / I1) := by
      have h1 := mul_le_mul hm_lo hJ2_div_I (by positivity) (by positivity)
      have hre : ((1 / (10 ^ 8 : ℝ)) * A_fixed / (32 * Real.log (1 + A_fixed / 4))) *
            ((phiW / W) * logR * (Real.log (1 + A_fixed / 4)) ^ 2 / (8 * A_fixed)) =
          (phiW / W) * logR * Real.log (1 + A_fixed / 4) / (256 * (10 ^ 8 : ℝ)) := by
        field_simp [hA_pos.ne', hlogA_pos.ne']; ring
      rw [hre] at h1
      have h2 : (phiW / W) * ((4 / (10 ^ 8 : ℝ)) * logX) * (10 : ℝ) ^ 25 / (256 * (10 ^ 8 : ℝ)) ≤
          (phiW / W) * logR * Real.log (1 + A_fixed / 4) / (256 * (10 ^ 8 : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hlogR (by positivity)) hlogA.1 (by positivity) (by positivity)) (by norm_num)
      refine (le_of_eq (by ring)).trans (h2.trans h1)
    have hrat_le : ((1 + 2 / (10 ^ 7 : ℝ)) / (1 - 12 / (10 ^ 7 : ℝ))) * ((phiW' / W') * logX) / ((m_fixed : ℝ) * (J1 ^ 2 / I1)) ≤
        ((1 + 2 / (10 ^ 7 : ℝ)) / (1 - 12 / (10 ^ 7 : ℝ))) * ((phiW' / W') * (W / phiW)) * (64 / (10 : ℝ) ^ 9) := by
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ ((1 + 2 / (10 ^ 7 : ℝ)) / (1 - 12 / (10 ^ 7 : ℝ))) * ((phiW' / W') * logX))
        (by positivity : 0 < (phiW / W) * logX * ((10 : ℝ) ^ 9 / 64)) hprod_m
      refine h1.trans_eq ?_
      field_simp [hphiW.ne', hW.ne', hphiW'.ne', hW'.ne', hlogX.ne']
    have hnum_le : ((1 + 2 / (10 ^ 7 : ℝ)) / (1 - 12 / (10 ^ 7 : ℝ))) * ((phiW' / W') * (W / phiW)) * (64 / (10 : ℝ) ^ 9) ≤
        2 / (10 ^ 6 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heul (by norm_num : 0 ≤ (1 + 2 / (10 ^ 7 : ℝ)) / (1 - 12 / (10 ^ 7 : ℝ))))
        (by norm_num : (0 : ℝ) ≤ 64 / (10 : ℝ) ^ 9)
      exact h1.trans (by norm_num)
    exact hdiv.trans (hrat_le.trans hnum_le)
  linarith

/-- Uniform `H2 W' u` upper bound for Rankin modulus `W' = primorial D * Wbad` with all prime factors `≤ Hmax`. -/
lemma H2_uniform_upper_for_rankin {W' D Hmax X : ℕ}
    (hW1 : 1 ≤ W') (hD : 20000 ≤ D) (hH4 : 4 ≤ Hmax)
    (hW_lo : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W')
    (hW_hi : ∀ p ∈ W'.primeFactors, p ≤ Hmax)
    (hlogX : (10 ^ 10 : ℝ) ≤ Real.log (X : ℝ))
    (hlog_sm : 3 * Real.log (X : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / (10 ^ 5 : ℝ))
    (hlogH_le : Real.log (Hmax : ℝ) ≤ Real.log (X : ℝ) / (10 ^ 8 : ℝ))
    (hH_le_exp : (Hmax : ℝ) ≤ Real.exp (Real.log (X : ℝ) / (10 ^ 5 : ℝ)) / (4 * (10 ^ 5 : ℝ))) :
    ∀ u : ℕ, 1 ≤ u → u ≤ X →
      H2 W' u ≤ (1 + 1 / (10 ^ 4 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) *
        (Real.log (u : ℝ) + Real.log (X : ℝ) / (10 ^ 5 : ℝ) + 1) := by
  intro u hu huX
  set v : ℕ := Nat.floor (Real.exp (Real.log (X : ℝ) / (10 ^ 5 : ℝ)))
  have hE_ge : (10 ^ 5 : ℝ) ≤ Real.log (X : ℝ) / (10 ^ 5 : ℝ) := by linarith
  have hexp_ge : (10 ^ 5 : ℝ) ≤ Real.exp (Real.log (X : ℝ) / (10 ^ 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (Real.log (X : ℝ) / (10 ^ 5 : ℝ))]
  have hv_half : Real.exp (Real.log (X : ℝ) / (10 ^ 5 : ℝ)) / 2 ≤ (v : ℝ) := by
    have h1 : Real.exp (Real.log (X : ℝ) / (10 ^ 5 : ℝ)) - 1 < (v : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hv_pos : 1 ≤ v := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hv_le_exp : (v : ℝ) ≤ Real.exp (Real.log (X : ℝ) / (10 ^ 5 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
  have hlogv_le : Real.log (v : ℝ) ≤ Real.log (X : ℝ) / (10 ^ 5 : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (by exact_mod_cast hv_pos) hv_le_exp
  have hlogv_ge : Real.log (X : ℝ) / (2 * (10 ^ 5 : ℝ)) ≤ Real.log (v : ℝ) := by
    have hl := Real.log_le_log (by positivity) hv_half
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hl
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hcard_W' : (W'.primeFactors.card : ℝ) ≤ (Hmax : ℝ) := by
    have hsub : W'.primeFactors ⊆ Finset.Icc 1 Hmax := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le, hW_hi p hp⟩
    have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
    exact_mod_cast (show W'.primeFactors.card ≤ Hmax by omega)
  have ht1 : (W'.primeFactors.card : ℝ) / (2 : ℝ) ^ v ≤ 1 / (2 * (10 ^ 5 : ℝ)) := by
    have hv_le2v : (v : ℝ) ≤ (2 : ℝ) ^ v := by exact_mod_cast (Nat.lt_two_pow_self (n := v)).le
    have h1 : 2 * (10 ^ 5 : ℝ) * (W'.primeFactors.card : ℝ) ≤ (2 : ℝ) ^ v := by linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlogH_ge1 : (1 : ℝ) ≤ Real.log (Hmax : ℝ) := by
    have h4 : (4 : ℝ) ≤ (Hmax : ℝ) := by exact_mod_cast hH4
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he1.trans h4)
  have ht2 : (v : ℝ) ^ (-(1 / (4 * Real.log (Hmax : ℝ)))) *
      Real.exp (6 * (1 / (4 * Real.log (Hmax : ℝ))) * (Real.log (Hmax : ℝ) + 6)) ≤ 1 / (2 * (10 ^ 5 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast hv_pos), ← Real.exp_add]
    have hdiv_ge : (125 : ℝ) ≤ Real.log (v : ℝ) / (4 * Real.log (Hmax : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hre1 : Real.log (v : ℝ) * -(1 / (4 * Real.log (Hmax : ℝ))) = -(Real.log (v : ℝ) / (4 * Real.log (Hmax : ℝ))) := by ring
    have hre2 : 6 * (1 / (4 * Real.log (Hmax : ℝ))) * (Real.log (Hmax : ℝ) + 6) = 3 / 2 + 9 / Real.log (Hmax : ℝ) := by
      field_simp [(by linarith : Real.log (Hmax : ℝ) ≠ 0)]; ring
    have h9 : 9 / Real.log (Hmax : ℝ) ≤ 9 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hexp_arg : Real.log (v : ℝ) * -(1 / (4 * Real.log (Hmax : ℝ))) +
        6 * (1 / (4 * Real.log (Hmax : ℝ))) * (Real.log (Hmax : ℝ) + 6) ≤ -20 := by linarith
    have hexp20 : (2 * (10 ^ 5 : ℝ)) ≤ Real.exp 20 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow := pow_le_pow_left₀ (by norm_num) he1 20
      rw [← Real.exp_nat_mul] at hpow
      have h20 : ((20 : ℕ) : ℝ) * 1 = 20 := by norm_num
      rw [h20] at hpow; linarith [show (2 * (10 ^ 5 : ℝ)) ≤ (2 : ℝ) ^ 20 by norm_num]
    calc Real.exp _ ≤ Real.exp (-20) := Real.exp_le_exp.mpr hexp_arg
      _ = 1 / Real.exp 20 := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / (2 * (10 ^ 5 : ℝ)) := one_div_le_one_div_of_le (by norm_num) hexp20
  have hlog_u : 3 * Real.log (u : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / (10 ^ 5 : ℝ) := by
    have hlu := Real.log_le_log (by exact_mod_cast (show 0 < u by omega) : (0 : ℝ) < (u : ℝ)) (by exact_mod_cast huX : (u : ℝ) ≤ (X : ℝ))
    exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans hlog_sm
  have hH := H2_le_asymp hW1 (by omega) hH4 hu hv_pos hW_lo hW_hi hlog_u (by linarith)
  exact hH.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

set_option maxHeartbeats 1600000 in
/-- Collapse all three additive error terms (`S1`, `S2`, `S3`) below `10⁻⁷` of their main terms. -/
lemma sieve_additive_errors_small {X W' R R0 zStar Wbad : ℕ} {C_grh C_p : ℝ}
    (hX6 : 10 ^ 6 ≤ X) (hlogX : (10 ^ 6 : ℝ) ≤ Real.log (X : ℝ))
    (hW1 : 1 ≤ W') (hW'_hi : (W' : ℝ) ≤ (X : ℝ) ^ ((7 : ℝ) / (10 ^ 8 : ℝ)))
    (hR2 : 2 ≤ R) (hR_hi : (R : ℝ) ≤ (X : ℝ) ^ ((5 : ℝ) / (10 ^ 8 : ℝ))) (hR_lt_X : R < X)
    (hR0 : 2 ≤ R0) (hR0_hi : (R0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ))) (hR0_lt_X : R0 < X)
    (hC_grh : 0 < C_grh) (hC_p : 1 ≤ C_p)
    (hcard : ((TZPS.TupleBox K_fixed R (Wz zStar Wbad)).card : ℝ) ≤ (R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 10))
    (hdom : (Real.log (X : ℝ)) ^ (2 * K_fixed + 20) ≤
      (1 / (10 ^ 32 * (C_grh + 1) * C_p ^ 5 * (9 : ℝ) ^ K_fixed)) * (X : ℝ) ^ ((2 : ℝ) / (10 ^ 8 : ℝ))) :
    let W := Wz zStar Wbad
    let B : ℝ := 2 * (2 * Real.log (R : ℝ) + 2) ^ K_fixed
    (3 * ((TZPS.TupleBox K_fixed R W).card : ℝ) ^ 2 * B ^ 2 ≤ (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / (W' : ℝ))) ∧
    (((TZPS.TupleBox K_fixed R W).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
          4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) ≤
      (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / (W' : ℝ))) ∧
    (((TZPS.TupleBox K_fixed R W).card : ℝ) ^ 2 * B ^ 2 *
        (81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
            (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) +
          (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) *
            (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) +
          2 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2 +
          10 * (X : ℝ) ^ ((24 : ℝ) / 25) +
          (102 * Real.log (X : ℝ) + 2) ^ 4 *
            ((648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
                ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (15 * (X : ℝ) ^ ((24 : ℝ) / 25)) +
              81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
                (C_p ^ 5 * Real.sqrt (3 * (X : ℝ)) *
                  (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10))) ≤
      (1 / (10 ^ 7 : ℝ)) * ((X : ℝ) / ((W' : ℝ) * (Real.log (X : ℝ)) ^ 2))) := by
  dsimp only
  set W := Wz zStar Wbad
  set B : ℝ := 2 * (2 * Real.log (R : ℝ) + 2) ^ K_fixed
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hW_pos : (0 : ℝ) < (W' : ℝ) := by exact_mod_cast hW1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hcard2 : ((TZPS.TupleBox K_fixed R W).card : ℝ) ^ 2 ≤ (X : ℝ) ^ ((11 : ℝ) / (10 ^ 8 : ℝ)) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
    have h2 : ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 = (R : ℝ) ^ ((11 : ℝ) / 5) := by
      calc ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 10)) ^ 2
          = ((R : ℝ) ^ (1 : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 := by rw [Real.rpow_one]
        _ = ((R : ℝ) ^ ((11 : ℝ) / 10)) ^ (2 : ℕ) := by rw [← Real.rpow_add hR_pos]; norm_num
        _ = (R : ℝ) ^ ((11 : ℝ) / 5) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; norm_num
    rw [h2] at h1
    refine h1.trans ((Real.rpow_le_rpow hR_pos.le hR_hi (by norm_num)).trans_eq ?_)
    rw [← Real.rpow_mul hXpos.le]; norm_num
  have hB2 : B ^ 2 ≤ 4 * (9 : ℝ) ^ K_fixed * (Real.log (X : ℝ)) ^ (2 * K_fixed) := by
    dsimp only [B]
    have hlogR : Real.log (R : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hR_pos (by exact_mod_cast hR_lt_X.le)
    have hbase : 2 * Real.log (R : ℝ) + 2 ≤ 3 * Real.log (X : ℝ) := by linarith
    have hp := pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega) : (1 : ℝ) ≤ (R : ℝ)); linarith) hbase K_fixed
    have hsq := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)) 2
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm K_fixed 2, pow_mul]
    norm_num; ring
  have hR0_sq : (R0 : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R0) hR0_hi 2
    rw [← Real.rpow_natCast ((X : ℝ) ^ _) 2, ← Real.rpow_mul hXpos.le] at hsq
    rwa [show ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)) * (2 : ℕ) = 1 / 2 - 2 / (10 ^ 7 : ℝ) by push_cast; ring] at hsq
  have hsqrt3X : Real.sqrt (3 * (X : ℝ)) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (X : ℝ)]
    have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hXpos.le _)
  have hR0_sqrt : (R0 : ℝ) ^ 2 * Real.sqrt (3 * (X : ℝ)) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) := by
    have hm := mul_le_mul hR0_sq hsqrt3X (Real.sqrt_nonneg _) (Real.rpow_nonneg hXpos.le _)
    refine hm.trans_eq ?_
    rw [show (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) * (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) =
      2 * ((X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 2)) by ring, ← Real.rpow_add hXpos]; norm_num
  have hX12_sqrt : (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) * Real.sqrt (3 * (X : ℝ)) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hsqrt3X (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)))
    refine hm.trans_eq ?_
    rw [show (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) * (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) =
      2 * ((X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 2)) by ring, ← Real.rpow_add hXpos]; norm_num
  have hX2425_le : (X : ℝ) ^ ((24 : ℝ) / 25) ≤ (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)
  have hX12_le : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)
  have hXge1_rpow : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) := Real.one_le_rpow hXgt1.le (by norm_num)
  have hlogR0_le : Real.log (R0 : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < R0 by omega) : (0 : ℝ) < (R0 : ℝ)) (by exact_mod_cast hR0_lt_X.le : (R0 : ℝ) ≤ (X : ℝ)); linarith
  have hlogR0_nn : 0 ≤ Real.log (R0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R0 by omega))
  have hW'_le_X : (W' : ℝ) ≤ (X : ℝ) :=
    hW'_hi.trans (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num : (7 : ℝ) / (10 ^ 8 : ℝ) ≤ 1))
  have hlog_arg_le : ∀ Y : ℝ, 0 < Y → Y ≤ (X : ℝ) ^ (8 : ℕ) → Real.log Y ≤ 8 * Real.log (X : ℝ) := fun Y hY hYX => by
    have h1 := Real.log_le_log hY hYX; rwa [Real.log_pow] at h1
  have h6_le_X : (6 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 6 ≤ X by omega)
  have hlog_a1 : Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) ≤ 8 * Real.log (X : ℝ) :=
    hlog_arg_le _ (by positivity) (by
      have hRle : (R : ℝ) ≤ (X : ℝ) := by exact_mod_cast hR_lt_X.le
      have h6W : 6 * (W' : ℝ) ≤ (X : ℝ) * (X : ℝ) := mul_le_mul h6_le_X hW'_le_X hW_pos.le hXpos.le
      have hR2' : (R : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRle 2
      have ha := mul_le_mul h6W hR2' (sq_nonneg _) (by positivity)
      have hb := mul_le_mul_of_nonneg_right ha hXpos.le
      exact hb.trans (by rw [show (X : ℝ) * (X : ℝ) * (X : ℝ) ^ 2 * (X : ℝ) = (X : ℝ) ^ (5 : ℕ) by ring]; exact pow_le_pow_right₀ hXgt1.le (by omega)))
  have hlog_a2 : Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ)) ≤ 8 * Real.log (X : ℝ) :=
    hlog_arg_le _ (by positivity) (by
      have hRle : (R : ℝ) ≤ (X : ℝ) := by exact_mod_cast hR_lt_X.le
      have hR0le : (R0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hR0_lt_X.le
      have h1 : 6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ) ≤ (X : ℝ) * (X : ℝ) * (X : ℝ) ^ 2 * (X : ℝ) ^ 2 * (X : ℝ) := by
        have hR02 : (R0 : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR0le 2
        have hR2' : (R : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRle 2
        have h6W : 6 * (W' : ℝ) ≤ (X : ℝ) * (X : ℝ) := mul_le_mul h6_le_X hW'_le_X hW_pos.le hXpos.le
        have ha := mul_le_mul h6W hR02 (sq_nonneg _) (by positivity)
        have hb := mul_le_mul ha hR2' (sq_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right hb hXpos.le
      exact h1.trans (by rw [show (X : ℝ) * (X : ℝ) * (X : ℝ) ^ 2 * (X : ℝ) ^ 2 * (X : ℝ) = (X : ℝ) ^ (7 : ℕ) by ring]; exact pow_le_pow_right₀ hXgt1.le (by omega)))
  have hlog_a3 : Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) ≤ 8 * Real.log (X : ℝ) :=
    hlog_arg_le _ (by positivity) (by
      have hRle : (R : ℝ) ≤ (X : ℝ) := by exact_mod_cast hR_lt_X.le
      have hR2' : (R : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRle 2
      have h6W : 6 * (W' : ℝ) ≤ (X : ℝ) * (X : ℝ) := mul_le_mul h6_le_X hW'_le_X hW_pos.le hXpos.le
      have ha := mul_le_mul_of_nonneg_right h6W hXpos.le
      have hb := mul_le_mul ha hR2' (sq_nonneg _) (by positivity)
      have hc := mul_le_mul_of_nonneg_right hb hXpos.le
      exact hc.trans (by rw [show (X : ℝ) * (X : ℝ) * (X : ℝ) * (X : ℝ) ^ 2 * (X : ℝ) = (X : ℝ) ^ (6 : ℕ) by ring]; exact pow_le_pow_right₀ hXgt1.le (by omega)))
  have hlog_a4 : Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ))) ≤ 8 * Real.log (X : ℝ) := by
    have heq : 2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)) = 6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ) := by push_cast; ring
    rw [heq]; exact hlog_a2
  have hlog3X : Real.log (3 * (X : ℝ)) ≤ 8 * Real.log (X : ℝ) :=
    hlog_arg_le _ (by positivity) (by nlinarith [pow_le_pow_right₀ hXgt1.le (show 2 ≤ 8 by omega)])
  have hNatLog : ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) ≤ 12 * Real.log (X : ℝ) := by
    have hpos_m : 0 < W' * R0 ^ 2 * R ^ 2 := Nat.mul_pos (Nat.mul_pos hW1 (pow_pos (by omega) 2)) (pow_pos (by omega) 2)
    have hpow : (2 : ℝ) ^ (Nat.log 2 (W' * R0 ^ 2 * R ^ 2)) ≤ ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hpos_m.ne'
    have hle5 : ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ (5 : ℕ) := by
      push_cast
      have hRle : (R : ℝ) ≤ (X : ℝ) := by exact_mod_cast hR_lt_X.le
      have hR0le : (R0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hR0_lt_X.le
      have ha := mul_le_mul hW'_le_X (pow_le_pow_left₀ (Nat.cast_nonneg _) hR0le 2) (sq_nonneg _) hXpos.le
      have hb := mul_le_mul ha (pow_le_pow_left₀ (Nat.cast_nonneg _) hRle 2) (sq_nonneg _) (by positivity)
      exact hb.trans_eq (by ring)
    have hl := Real.log_le_log (by positivity) (hpow.trans hle5)
    rw [Real.log_pow, Real.log_pow] at hl
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast at hl ⊢; nlinarith only [hl, hlog2, hlogX_ge1]
  have hphi_ge1 : (1 : ℝ) ≤ (W'.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW1
  have hlogX_pow_mono : ∀ a ≤ 18, (Real.log (X : ℝ)) ^ a ≤ (Real.log (X : ℝ)) ^ 18 := fun a ha =>
    pow_le_pow_right₀ hlogX_ge1 ha
  -- Master bound: `TupleBox.card^2 * B^2 * (10^22 * (C_grh + 1) * C_p^5 * (log X)^18 * X^(1 - 20/10^8)) ≤ (1/10^8) * X / (W' * (log X)^2)`
  have hmaster : ((TZPS.TupleBox K_fixed R W).card : ℝ) ^ 2 * B ^ 2 *
        ((10 ^ 22 : ℝ) * (C_grh + 1) * C_p ^ 5 * (Real.log (X : ℝ)) ^ 18 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) ≤
      (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / ((W' : ℝ) * (Real.log (X : ℝ)) ^ 2)) := by
    have h1 := mul_le_mul hcard2 hB2 (sq_nonneg B) (Real.rpow_nonneg hXpos.le _)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (10 ^ 22 : ℝ) * (C_grh + 1) * C_p ^ 5 * (Real.log (X : ℝ)) ^ 18 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)))
    have hpow_comb : (X : ℝ) ^ ((11 : ℝ) / (10 ^ 8 : ℝ)) * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) =
        (X : ℝ) ^ ((1 : ℝ) - 9 / (10 ^ 8 : ℝ)) := by rw [← Real.rpow_add hXpos]; norm_num
    have hrew1 : (X : ℝ) ^ ((11 : ℝ) / (10 ^ 8 : ℝ)) * (4 * (9 : ℝ) ^ K_fixed * (Real.log (X : ℝ)) ^ (2 * K_fixed)) *
          ((10 ^ 22 : ℝ) * (C_grh + 1) * C_p ^ 5 * (Real.log (X : ℝ)) ^ 18 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) =
        (4 * (10 ^ 22 : ℝ) * (C_grh + 1) * C_p ^ 5 * (9 : ℝ) ^ K_fixed) *
          ((Real.log (X : ℝ)) ^ (2 * K_fixed + 18) * (X : ℝ) ^ ((1 : ℝ) - 9 / (10 ^ 8 : ℝ))) := by
      rw [pow_add, ← hpow_comb]; ring
    rw [hrew1] at h2
    have hdom_div : (4 * (10 ^ 22 : ℝ) * (C_grh + 1) * C_p ^ 5 * (9 : ℝ) ^ K_fixed) * (Real.log (X : ℝ)) ^ (2 * K_fixed + 20) ≤
        (1 / (10 ^ 8 : ℝ)) * (X : ℝ) ^ ((2 : ℝ) / (10 ^ 8 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hdom (by positivity : 0 ≤ 4 * (10 ^ 22 : ℝ) * (C_grh + 1) * C_p ^ 5 * (9 : ℝ) ^ K_fixed)
      have hne : (C_grh + 1) * C_p ^ 5 * (9 : ℝ) ^ K_fixed ≠ 0 := by positivity
      have hsimp : 4 * (10 ^ 22 : ℝ) * (C_grh + 1) * C_p ^ 5 * (9 : ℝ) ^ K_fixed *
            (1 / (10 ^ 32 * (C_grh + 1) * C_p ^ 5 * (9 : ℝ) ^ K_fixed) * (X : ℝ) ^ ((2 : ℝ) / (10 ^ 8 : ℝ))) =
          (4 / (10 ^ 10 : ℝ)) * (X : ℝ) ^ ((2 : ℝ) / (10 ^ 8 : ℝ)) := by field_simp [hne]
      rw [hsimp] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hXpos.le _))
    have hW_log2_pos : 0 < (W' : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    refine h2.trans ?_
    rw [← mul_div_assoc, le_div_iff₀ hW_log2_pos]
    have hWX : (W' : ℝ) * (X : ℝ) ^ ((1 : ℝ) - 9 / (10 ^ 8 : ℝ)) ≤
        (X : ℝ) ^ ((7 : ℝ) / (10 ^ 8 : ℝ)) * (X : ℝ) ^ ((1 : ℝ) - 9 / (10 ^ 8 : ℝ)) :=
      mul_le_mul_of_nonneg_right hW'_hi (Real.rpow_nonneg hXpos.le _)
    have hmul := mul_le_mul hdom_div hWX (by positivity) (by positivity)
    have hL_eq : 4 * (10 ^ 22 : ℝ) * (C_grh + 1) * C_p ^ 5 * (9 : ℝ) ^ K_fixed *
          ((Real.log (X : ℝ)) ^ (2 * K_fixed + 18) * (X : ℝ) ^ ((1 : ℝ) - 9 / (10 ^ 8 : ℝ))) *
          ((W' : ℝ) * (Real.log (X : ℝ)) ^ 2) =
        4 * (10 ^ 22 : ℝ) * (C_grh + 1) * C_p ^ 5 * (9 : ℝ) ^ K_fixed *
          (Real.log (X : ℝ)) ^ (2 * K_fixed + 20) * ((W' : ℝ) * (X : ℝ) ^ ((1 : ℝ) - 9 / (10 ^ 8 : ℝ))) := by
      rw [show 2 * K_fixed + 20 = (2 * K_fixed + 18) + 2 by omega, pow_add]; ring
    have hR_eq : 1 / (10 ^ 8 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / (10 ^ 8 : ℝ)) *
          ((X : ℝ) ^ ((7 : ℝ) / (10 ^ 8 : ℝ)) * (X : ℝ) ^ ((1 : ℝ) - 9 / (10 ^ 8 : ℝ))) =
        1 / (10 ^ 8 : ℝ) * (X : ℝ) := by
      have hp1 : (X : ℝ) ^ ((2 : ℝ) / (10 ^ 8 : ℝ)) *
            ((X : ℝ) ^ ((7 : ℝ) / (10 ^ 8 : ℝ)) * (X : ℝ) ^ ((1 : ℝ) - 9 / (10 ^ 8 : ℝ))) = (X : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        norm_num
      rw [mul_assoc, hp1]
    rw [hL_eq]; exact hmul.trans_eq hR_eq
  set U : ℝ := (C_grh + 1) * C_p ^ 5 * (Real.log (X : ℝ)) ^ 18 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))
  have hCgrh_ge1 : (1 : ℝ) ≤ C_grh + 1 := by linarith
  have hCp5_ge1 : (1 : ℝ) ≤ C_p ^ 5 := one_le_pow₀ hC_p
  have hlog18_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 18 := one_le_pow₀ hlogX_ge1
  have hU_ge1 : (1 : ℝ) ≤ U := by
    dsimp only [U]
    have h1 := mul_le_mul hCgrh_ge1 hCp5_ge1 (by norm_num) (by linarith)
    have h2 := mul_le_mul h1 hlog18_ge1 (by norm_num) (by positivity)
    have h3 := mul_le_mul h2 hXge1_rpow (by norm_num) (by positivity)
    simpa using h3
  have hU_nn : 0 ≤ U := by linarith
  have hX_Wlog2_le : (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / ((W' : ℝ) * (Real.log (X : ℝ)) ^ 2)) ≤
      (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / (W' : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hXpos.le hW_pos ?_) (by norm_num)
    nlinarith [one_le_pow₀ hlogX_ge1 (n := 2)]
  have hW'1R : (1 : ℝ) ≤ (W' : ℝ) := by exact_mod_cast hW1
  have hR2R : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ R ^ 2 by nlinarith)
  have hR02R : (1 : ℝ) ≤ (R0 : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ R0 ^ 2 by nlinarith)
  have h6W1 : (1 : ℝ) ≤ 6 * (W' : ℝ) := by linarith only [hW'1R]
  have hlog_nn_1 : 0 ≤ Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h6W1 hR2R) hXgt1.le)
  have hlog_nn_2 : 0 ≤ Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h6W1 hR02R) hR2R) hXgt1.le)
  have hlog_nn_3 : 0 ≤ Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h6W1 hXgt1.le) hR2R) hXgt1.le)
  have hlog_nn_4 : 0 ≤ Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ))) := by
    have heq : 2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)) = 6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ) := by push_cast; ring
    rw [heq]; exact hlog_nn_2
  have hlog_nn_3X : 0 ≤ Real.log (3 * (X : ℝ)) := Real.log_nonneg (by linarith)
  have hterm_U : ∀ (c : ℝ) (a : ℕ), 0 ≤ c → a ≤ 18 →
      c * (Real.log (X : ℝ)) ^ a * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) ≤ c * U := fun c a hc ha => by
    dsimp only [U]
    have h1 : (Real.log (X : ℝ)) ^ a ≤ (C_grh + 1) * C_p ^ 5 * (Real.log (X : ℝ)) ^ 18 := by
      have hm1 := mul_le_mul hCgrh_ge1 hCp5_ge1 (by norm_num) (by linarith)
      have hm2 := mul_le_mul hm1 (hlogX_pow_mono a ha) (by positivity) (by positivity)
      simpa using hm2
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hXpos.le ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)))
    have h3 := mul_le_mul_of_nonneg_left h2 hc
    rw [mul_assoc]; exact h3
  have hterm_U_grh : ∀ (c : ℝ) (a : ℕ), 0 ≤ c → a ≤ 18 →
      c * C_grh * (Real.log (X : ℝ)) ^ a * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) ≤ c * U := fun c a hc ha => by
    dsimp only [U]
    have h1 : C_grh * (Real.log (X : ℝ)) ^ a ≤ (C_grh + 1) * C_p ^ 5 * (Real.log (X : ℝ)) ^ 18 := by
      have hm1 := mul_le_mul (by linarith : C_grh ≤ C_grh + 1) hCp5_ge1 (by norm_num) (by linarith)
      have hm2 := mul_le_mul hm1 (hlogX_pow_mono a ha) (by positivity) (by positivity)
      simpa using hm2
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hXpos.le ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)))
    have h3 := mul_le_mul_of_nonneg_left h2 hc
    exact (le_of_eq (show c * C_grh * (Real.log (X : ℝ)) ^ a * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) =
      c * (C_grh * (Real.log (X : ℝ)) ^ a * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) by ring)).trans h3
  have hmaster_U : ((TZPS.TupleBox K_fixed R W).card : ℝ) ^ 2 * B ^ 2 * ((10 ^ 22 : ℝ) * U) ≤
      (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / ((W' : ℝ) * (Real.log (X : ℝ)) ^ 2)) := by
    simpa [U, mul_assoc] using hmaster
  have hR0_sq_le : (R0 : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) :=
    hR0_sq.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))
  have hX12m_le : (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) ≤ (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)
  have hsqrt3X_le : Real.sqrt (3 * (X : ℝ)) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) :=
    hsqrt3X.trans (mul_le_mul_of_nonneg_left hX12_le (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · -- Conjunct 1: `S1` error
    have h3 : (3 : ℝ) ≤ (10 ^ 22 : ℝ) * U := by nlinarith
    calc 3 * ((TZPS.TupleBox K_fixed R W).card : ℝ) ^ 2 * B ^ 2
        = ((TZPS.TupleBox K_fixed R W).card : ℝ) ^ 2 * B ^ 2 * 3 := by ring
      _ ≤ ((TZPS.TupleBox K_fixed R W).card : ℝ) ^ 2 * B ^ 2 * ((10 ^ 22 : ℝ) * U) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / ((W' : ℝ) * (Real.log (X : ℝ)) ^ 2)) := hmaster_U
      _ ≤ (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / (W' : ℝ)) := hX_Wlog2_le
  · -- Conjunct 2: `S2` error
    have hb1 : 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 ≤ 256 * U := by
      have hl2 : (Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 ≤ 64 * (Real.log (X : ℝ)) ^ 2 :=
        (pow_le_pow_left₀ hlog_nn_1 hlog_a1 2).trans_eq (by ring)
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt3X_le (by positivity : 0 ≤ 2 * C_grh)) hl2 (sq_nonneg _) (by positivity)
      exact h1.trans (by
        rw [show 2 * C_grh * (2 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) * (64 * (Real.log (X : ℝ)) ^ 2) =
          256 * C_grh * (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) by ring]
        exact hterm_U_grh 256 2 (by norm_num) (by omega))
    have hb2 : 4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2 ≤ 512 * U := by
      have hl2 : (Real.log (3 * (X : ℝ))) ^ 2 ≤ 64 * (Real.log (X : ℝ)) ^ 2 :=
        (pow_le_pow_left₀ hlog_nn_3X hlog3X 2).trans_eq (by ring)
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt3X_le (by norm_num : (0 : ℝ) ≤ 4)) hl2 (sq_nonneg _) (by positivity)
      exact h1.trans (by
        rw [show 4 * (2 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) * (64 * (Real.log (X : ℝ)) ^ 2) =
          512 * (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) by ring]
        exact hterm_U 512 2 (by norm_num) (by omega))
    have hbr : 1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
        4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2 ≤ (10 ^ 22 : ℝ) * U := by linarith
    exact (mul_le_mul_of_nonneg_left hbr (by positivity)).trans (hmaster_U.trans hX_Wlog2_le)
  · -- Conjunct 3: `S3` error
    have hR0_log4 : (Real.log (R0 : ℝ) + 1) ^ 4 ≤ 16 * (Real.log (X : ℝ)) ^ 4 :=
      (pow_le_pow_left₀ (by linarith) hlogR0_le 4).trans_eq (by ring)
    have hR0_log7 : (Real.log (R0 : ℝ) + 1) ^ 7 ≤ 128 * (Real.log (X : ℝ)) ^ 7 :=
      (pow_le_pow_left₀ (by linarith) hlogR0_le 7).trans_eq (by ring)
    have ht1 : 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) ≤
        (10 ^ 7 : ℝ) * U := by
      have ha : 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 ≤ 1296 * U := by
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hR0_sq_le (by norm_num : (0 : ℝ) ≤ 81)) hR0_log4 (by positivity) (by positivity)
        exact h1.trans (by
          rw [show 81 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) * (16 * (Real.log (X : ℝ)) ^ 4) =
            1296 * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) by ring]
          exact hterm_U 1296 4 (by norm_num) (by omega))
      have hb : 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
          (2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) ≤
          331776 * U := by
        have hl2 : (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 ≤ 64 * (Real.log (X : ℝ)) ^ 2 :=
          (pow_le_pow_left₀ hlog_nn_2 hlog_a2 2).trans_eq (by ring)
        have hrw : 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
            (2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) =
          162 * C_grh * ((R0 : ℝ) ^ 2 * Real.sqrt (3 * (X : ℝ))) *
            ((Real.log (R0 : ℝ) + 1) ^ 4 * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by ring
        rw [hrw]
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hR0_sqrt (by positivity : 0 ≤ 162 * C_grh))
          (mul_le_mul hR0_log4 hl2 (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
        exact h1.trans (by
          rw [show 162 * C_grh * (2 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) *
              (16 * (Real.log (X : ℝ)) ^ 4 * (64 * (Real.log (X : ℝ)) ^ 2)) =
            331776 * C_grh * (Real.log (X : ℝ)) ^ 6 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) by ring]
          exact hterm_U_grh 331776 6 (by norm_num) (by omega))
      linarith
    have ht2 : (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) ≤
        (10 ^ 4 : ℝ) * U := by
      have hlogp1 : Real.log (X : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by linarith
      have ha : (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) ≤ 2 * U := by
        have h1 := mul_le_mul hlogp1 hX12m_le (Real.rpow_nonneg hXpos.le _) (by positivity)
        exact h1.trans (by
          simpa [pow_one] using hterm_U 2 1 (by norm_num) (by omega))
      have hb : (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) *
          (2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) ≤
          512 * U := by
        have hl2 : (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 ≤ 64 * (Real.log (X : ℝ)) ^ 2 :=
          (pow_le_pow_left₀ hlog_nn_3 hlog_a3 2).trans_eq (by ring)
        have hrw : (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) *
            (2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) =
          2 * C_grh * ((X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) * Real.sqrt (3 * (X : ℝ))) *
            ((Real.log (X : ℝ) + 1) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by ring
        rw [hrw]
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hX12_sqrt (by positivity : 0 ≤ 2 * C_grh))
          (mul_le_mul hlogp1 hl2 (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
        exact h1.trans (by
          rw [show 2 * C_grh * (2 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) *
              (2 * Real.log (X : ℝ) * (64 * (Real.log (X : ℝ)) ^ 2)) =
            512 * C_grh * (Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) by ring]
          exact hterm_U_grh 512 3 (by norm_num) (by omega))
      linarith
    have ht3 : 2 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2 ≤ 256 * U := by
      have hl2 : (Real.log (3 * (X : ℝ))) ^ 2 ≤ 64 * (Real.log (X : ℝ)) ^ 2 :=
        (pow_le_pow_left₀ hlog_nn_3X hlog3X 2).trans_eq (by ring)
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt3X_le (by norm_num : (0 : ℝ) ≤ 2)) hl2 (sq_nonneg _) (by positivity)
      exact h1.trans (by
        rw [show 2 * (2 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) * (64 * (Real.log (X : ℝ)) ^ 2) =
          256 * (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) by ring]
        exact hterm_U 256 2 (by norm_num) (by omega))
    have ht4 : 10 * (X : ℝ) ^ ((24 : ℝ) / 25) ≤ 10 * U := by
      have h1 := mul_le_mul_of_nonneg_left hX2425_le (by norm_num : (0 : ℝ) ≤ 10)
      exact h1.trans (by simpa [pow_zero] using hterm_U 10 0 (by norm_num) (by omega))
    have ht5 : (102 * Real.log (X : ℝ) + 2) ^ 4 *
        ((648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
            ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (15 * (X : ℝ) ^ ((24 : ℝ) / 25)) +
          81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
            (C_p ^ 5 * Real.sqrt (3 * (X : ℝ)) *
              (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10)) ≤
        (10 ^ 21 : ℝ) * U := by
      have h104 : (102 * Real.log (X : ℝ) + 2) ^ 4 ≤ (2 * (10 ^ 8 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by
        have hbase : 102 * Real.log (X : ℝ) + 2 ≤ 104 * Real.log (X : ℝ) := by linarith
        have hp := pow_le_pow_left₀ (by linarith) hbase 4
        rw [mul_pow] at hp
        exact hp.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      have hA : (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
            ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (15 * (X : ℝ) ^ ((24 : ℝ) / 25)) ≤
          (2 * (10 ^ 7 : ℝ)) * (Real.log (X : ℝ)) ^ 8 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) := by
        have hdiv : 648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ) ≤ 648 * (128 * (Real.log (X : ℝ)) ^ 7) :=
          (div_le_self (by positivity) hphi_ge1).trans (mul_le_mul_of_nonneg_left hR0_log7 (by norm_num))
        have h1 := mul_le_mul hdiv hNatLog (Nat.cast_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 (mul_le_mul_of_nonneg_left hX2425_le (by norm_num : (0 : ℝ) ≤ 15)) (by positivity) (by positivity)
        exact h2.trans (by
          rw [show 648 * (128 * (Real.log (X : ℝ)) ^ 7) * (12 * Real.log (X : ℝ)) *
              (15 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) =
            14929920 * (Real.log (X : ℝ)) ^ 8 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (Real.rpow_nonneg hXpos.le _))
      have hB : 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
            (C_p ^ 5 * Real.sqrt (3 * (X : ℝ)) *
              (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10) ≤
          (3 * (10 ^ 12 : ℝ)) * C_p ^ 5 * (Real.log (X : ℝ)) ^ 14 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) := by
        have hl10 : (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10 ≤
            (8 : ℝ) ^ 10 * (Real.log (X : ℝ)) ^ 10 := by
          simpa [mul_pow] using pow_le_pow_left₀ hlog_nn_4 hlog_a4 10
        have hrw : 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
              (C_p ^ 5 * Real.sqrt (3 * (X : ℝ)) *
                (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10) =
            81 * C_p ^ 5 * ((R0 : ℝ) ^ 2 * Real.sqrt (3 * (X : ℝ))) *
              ((Real.log (R0 : ℝ) + 1) ^ 4 *
                (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10) := by ring
        rw [hrw]
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hR0_sqrt (by positivity : 0 ≤ 81 * C_p ^ 5))
          (mul_le_mul hR0_log4 hl10 (by positivity) (by positivity)) (by positivity) (by positivity)
        exact h1.trans (by
          rw [show 81 * C_p ^ 5 * (2 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) *
              (16 * (Real.log (X : ℝ)) ^ 4 * ((8 : ℝ) ^ 10 * (Real.log (X : ℝ)) ^ 10)) =
            (81 * 2 * 16 * (8 : ℝ) ^ 10) * C_p ^ 5 * (Real.log (X : ℝ)) ^ 14 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)) (Real.rpow_nonneg hXpos.le _))
      have hAB : (2 * (10 ^ 8 : ℝ)) * (Real.log (X : ℝ)) ^ 4 *
          ((2 * (10 ^ 7 : ℝ)) * (Real.log (X : ℝ)) ^ 8 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) +
           (3 * (10 ^ 12 : ℝ)) * C_p ^ 5 * (Real.log (X : ℝ)) ^ 14 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) ≤
          (10 ^ 21 : ℝ) * U := by
        have hA2 : (2 * (10 ^ 8 : ℝ)) * (Real.log (X : ℝ)) ^ 4 *
            ((2 * (10 ^ 7 : ℝ)) * (Real.log (X : ℝ)) ^ 8 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) ≤
            (4 * (10 ^ 15 : ℝ)) * U := by
          rw [show (2 * (10 ^ 8 : ℝ)) * (Real.log (X : ℝ)) ^ 4 *
              ((2 * (10 ^ 7 : ℝ)) * (Real.log (X : ℝ)) ^ 8 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) =
            (4 * (10 ^ 15 : ℝ)) * (Real.log (X : ℝ)) ^ 12 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ)) by ring]
          exact hterm_U (4 * (10 ^ 15 : ℝ)) 12 (by norm_num) (by omega)
        have hB2 : (2 * (10 ^ 8 : ℝ)) * (Real.log (X : ℝ)) ^ 4 *
            ((3 * (10 ^ 12 : ℝ)) * C_p ^ 5 * (Real.log (X : ℝ)) ^ 14 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) ≤
            (6 * (10 ^ 20 : ℝ)) * U := by
          have hrw : (2 * (10 ^ 8 : ℝ)) * (Real.log (X : ℝ)) ^ 4 *
              ((3 * (10 ^ 12 : ℝ)) * C_p ^ 5 * (Real.log (X : ℝ)) ^ 14 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) =
            (6 * (10 ^ 20 : ℝ)) * (1 * C_p ^ 5 * (Real.log (X : ℝ)) ^ 18 * (X : ℝ) ^ ((1 : ℝ) - 20 / (10 ^ 8 : ℝ))) := by ring
          rw [hrw]; dsimp only [U]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCgrh_ge1 (by positivity)) (by positivity)) (Real.rpow_nonneg hXpos.le _))
            (by norm_num)
        rw [mul_add]; linarith
      exact (mul_le_mul h104 (add_le_add hA hB) (by positivity) (by positivity)).trans hAB
    have hbr := (add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5).trans
      (by linarith only [hU_nn] : (10 ^ 7 : ℝ) * U + (10 ^ 4 : ℝ) * U + 256 * U + 10 * U + (10 ^ 21 : ℝ) * U ≤ (10 ^ 22 : ℝ) * U)
    have hstep := (mul_le_mul_of_nonneg_left hbr (by positivity)).trans hmaster_U
    exact hstep.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- Mertens lower bound on `φ(Wz zStar Wbad) / Wz zStar Wbad` when all prime factors of `Wbad` are `≤ zStar`. -/
private lemma Wz_totient_ratio_ge :
    ∃ (Z_m : ℕ) (c_m : ℝ), 100 ≤ Z_m ∧ 0 < c_m ∧
      ∀ {zStar Wbad : ℕ}, Z_m ≤ zStar → 1 ≤ Wbad → (∀ p ∈ Wbad.primeFactors, p ≤ zStar) →
        c_m / Real.log (zStar : ℝ) ≤ ((Wz zStar Wbad).totient : ℝ) / ((Wz zStar Wbad : ℕ) : ℝ) := by
  have hlim := ChenMertens.mertens_third_asymptotic
  rw [Metric.tendsto_nhds] at hlim
  set eG : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have heG : 0 < eG := Real.exp_pos _
  obtain ⟨Z0, hZ0⟩ := Filter.eventually_atTop.mp (hlim (eG / 2) (by positivity))
  refine ⟨max 100 (Nat.ceil Z0 + 1), eG / 4, le_max_left _ _, by positivity, fun {zStar Wbad} hz hWb hWbad_le => ?_⟩
  have hz100 : 100 ≤ zStar := (le_max_left _ _).trans hz
  have hZ0_le : Z0 ≤ ((zStar + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil Z0).trans (by exact_mod_cast (show Nat.ceil Z0 ≤ zStar + 1 by have := (le_max_right 100 _).trans hz; omega))
  have hdist := hZ0 ((zStar + 1 : ℕ) : ℝ) hZ0_le
  rw [Real.dist_eq, abs_lt] at hdist
  have hset : (Finset.range (Nat.ceil ((zStar + 1 : ℕ) : ℝ))).filter Nat.Prime = (Finset.Icc 2 zStar).filter Nat.Prime := by
    rw [Nat.ceil_natCast]; ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor; rintro ⟨h1, h2⟩; exact ⟨⟨h2.two_le, by omega⟩, h2⟩; rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h3⟩
  rw [hset] at hdist
  have hlogZ_pos : 0 < Real.log (zStar : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < zStar by omega))
  have hlogZ1_pos : 0 < Real.log ((zStar + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < zStar + 1 by omega))
  have hlogZ1_le : Real.log ((zStar + 1 : ℕ) : ℝ) ≤ 2 * Real.log (zStar : ℝ) := by
    have hsq : ((zStar + 1 : ℕ) : ℝ) ≤ (zStar : ℝ) ^ 2 := by
      have : zStar + 1 ≤ zStar ^ 2 := by nlinarith
      exact_mod_cast this
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq
  have hprod_ge : eG / 4 / Real.log (zStar : ℝ) ≤ ∏ p ∈ (Finset.Icc 2 zStar).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    have h1 : eG / 2 / Real.log ((zStar + 1 : ℕ) : ℝ) ≤ ∏ p ∈ (Finset.Icc 2 zStar).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
      rw [div_le_iff₀ hlogZ1_pos]; linarith [hdist.1]
    have h2 : eG / 4 / Real.log (zStar : ℝ) ≤ eG / 2 / Real.log ((zStar + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hlogZ_pos hlogZ1_pos]; nlinarith
    exact h2.trans h1
  -- Relate `φ(Wz) / Wz` to `∏ p ∈ (Icc 2 zStar).filter Prime, (1 - 1/p)`
  set W := Wz zStar Wbad
  have hW_pos : 1 ≤ W := Wz_pos hWb
  have hpf_eq : W.primeFactors = (Finset.Icc 2 zStar).filter Nat.Prime := by
    ext p; simp only [Nat.mem_primeFactors, ne_eq, (show W ≠ 0 by omega), not_false_eq_true, and_true, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hpp, hpd⟩
      refine ⟨⟨hpp.two_le, ?_⟩, hpp⟩
      rcases hpp.dvd_mul.mp hpd with h1 | h2
      · exact (TZPS.prime_dvd_primorial_iff hpp).mp h1
      · exact hWbad_le p (Nat.mem_primeFactors.mpr ⟨hpp, h2, by omega⟩)
    · rintro ⟨⟨_, hpz⟩, hpp⟩
      exact ⟨hpp, dvd_trans ((TZPS.prime_dvd_primorial_iff hpp).mpr hpz) (dvd_mul_right _ _)⟩
  have heu := eulerInv_primeFactors_eq hW_pos
  rw [hpf_eq] at heu
  have hprod_eq : ((W.totient : ℝ) / (W : ℝ)) = ∏ p ∈ (Finset.Icc 2 zStar).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    have hinv : ((W.totient : ℝ) / (W : ℝ)) = (eulerInv ((Finset.Icc 2 zStar).filter Nat.Prime))⁻¹ := by
      rw [heu, inv_div]
    rw [hinv]; unfold eulerInv; rw [Finset.prod_inv_distrib, inv_inv]
  rw [hprod_eq]; exact hprod_ge

set_option maxHeartbeats 1600000 in
/-- Existence of a sufficiently large parameter `X` satisfying all elementary inequalities for the 4-block sieve. -/
private lemma exists_sieve_X (β : Fin 4 → ℝ) (hβ : ∀ i j : Fin 4, i < j → β i < β j)
    {ε C_grh C_p c_m : ℝ} (u0_up : ℝ) (hε : 0 < ε) (hC_grh : 0 < C_grh) (hC_p : 1 ≤ C_p) (hc_m : 0 < c_m)
    (X₀ X_rk X_up0 Z_e Z_m : ℕ) :
    let β' : Fin 4 → ℝ := fun r => β r - β 0 + 1
    let B_β : ℝ := β' 3 + 1
    ∃ X : ℕ,
      let D : ℕ := ⌊(10 : ℝ)⁻¹ ^ 8 * Real.log (X : ℝ)⌋₊
      let Hmax : ℕ := ⌊B_β * Real.log (X : ℝ)⌋₊
      let R : ℕ := ⌊(X : ℝ) ^ ((5 : ℝ) / (10 ^ 8 : ℝ))⌋₊
      let R0 : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ))⌋₊
      let zStar : ℕ := ⌊(Real.log (X : ℝ)) ^ 16⌋₊
      X_rk ≤ X ∧ X_up0 ≤ X ∧ max X₀ 3 ≤ X ∧ 10 ^ 6 ≤ X ∧ (10 ^ 10 : ℝ) ≤ Real.log (X : ℝ) ∧
      (β 3 - β 0 + 2) * (2 / Real.log (X : ℝ)) < ε / 4 ∧
      20000 ≤ D ∧ Z_e ≤ D ∧ u0_up ≤ (D : ℝ) ∧ D ≤ zStar ∧
      3 * Real.log (X : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / (10 ^ 5 : ℝ) ∧
      4 ≤ Hmax ∧ (Hmax : ℝ) ≤ (X : ℝ) / 1000 ∧ Hmax ≤ zStar ∧
      Real.log (Hmax : ℝ) ≤ Real.log (X : ℝ) / (10 ^ 8 : ℝ) ∧
      (Hmax : ℝ) ≤ Real.exp (Real.log (X : ℝ) / (10 ^ 5 : ℝ)) / (4 * (10 ^ 5 : ℝ)) ∧
      4 ≤ R ∧ R < X ∧ (R : ℝ) ≤ (X : ℝ) ^ ((5 : ℝ) / (10 ^ 8 : ℝ)) ∧
      (4 / (10 ^ 8 : ℝ)) * Real.log (X : ℝ) ≤ Real.log (R : ℝ) ∧
      2 ≤ R0 ∧ R0 < X ∧
      (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)) - 1 ≤ (R0 : ℝ) ∧
      (R0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)) ∧
      Z_m ≤ zStar ∧ 100 ≤ zStar ∧ 10 ^ 16 * (K_fixed * K_fixed + 1) ≤ zStar ∧
      (K_fixed : ℝ) ≤ (zStar : ℝ) ^ ((1 : ℝ) / 10) ∧
      (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (zStar : ℝ) ∧
      16 * (Real.log (R : ℝ)) ^ 2 ≤ (zStar : ℝ) ∧
      (10 ^ 20 : ℝ) * ((K_fixed * K_fixed + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14 ≤ (zStar : ℝ) ∧
      100 * (K_fixed + 1) * (Nat.log 2 X + 1) ≤ zStar ∧
      Real.log (zStar : ℝ) ≤ 20 * Real.log (D : ℝ) ∧
      8 * ((Nat.ceil (100 * A_fixed) : ℕ) : ℝ) ≤ Real.log (R : ℝ) ∧
      10 * A_fixed * (((Nat.ceil (100 * A_fixed) : ℕ) : ℝ) * (2 * (2000 * (Real.log (zStar : ℝ)) ^ 2 + 6) + 2) + 1) /
          (c_m / Real.log (zStar : ℝ)) ≤ Real.log (R : ℝ) ∧
      (Real.log (X : ℝ)) ^ (2 * K_fixed + 20) ≤
        (1 / (10 ^ 32 * (C_grh + 1) * C_p ^ 5 * (9 : ℝ) ^ K_fixed)) * (X : ℝ) ^ ((2 : ℝ) / (10 ^ 8 : ℝ)) := by
  dsimp only
  set β' : Fin 4 → ℝ := fun r => β r - β 0 + 1
  set B_β : ℝ := β' 3 + 1
  have hBβ_ge2 : (2 : ℝ) ≤ B_β := by dsimp only [B_β, β']; linarith [hβ 0 3 (by decide)]
  have hA_pos : 0 < A_fixed := by linarith only [A_fixed_ge_100]
  set Q : ℕ := Nat.ceil (100 * A_fixed)
  set C_wt : ℝ := (10 * A_fixed / c_m) * ((Q : ℝ) * 4014 + 1)
  have hCwt_pos : 0 < C_wt := by dsimp only [C_wt]; positivity
  obtain ⟨T_dom, _, hTdom⟩ := eventually_log_pow_le_rpow
    (C := 1 / (10 ^ 32 * (C_grh + 1) * C_p ^ 5 * (9 : ℝ) ^ K_fixed)) (α := 2 / (10 ^ 8 : ℝ))
    (by positivity) (by norm_num) (2 * K_fixed + 20)
  obtain ⟨T_H, _, hTH⟩ := eventually_log_pow_le_rpow (C := 1 / (1000 * B_β)) (α := 1) (by positivity) (by norm_num) 1
  obtain ⟨L_wt, _, hLwt⟩ := eventually_log_pow_le_rpow
    (C := (4 / (10 ^ 8 : ℝ)) / (4096 * C_wt)) (α := 1) (by positivity) (by norm_num) 3
  -- Pick a single real threshold `L0` for `Real.log X`
  set L1 : ℝ := max (10 ^ 20 : ℝ) (max (8 * (β 3 - β 0 + 2) / ε + 1)
    (max (2 * (10 ^ 8 : ℝ) * (max 20000 (max (Z_e : ℝ) (max u0_up (Real.exp (6 * (10 ^ 13 : ℝ)))))) + 2 * (10 ^ 8 : ℝ))
      (max (16 * (10 ^ 15 : ℝ) * B_β) (max (2 * (10 ^ 8 : ℝ) * (B_β + 1)) (Real.exp 100)))))
  set L2 : ℝ := max L_wt (max (2 * (10 ^ 8 : ℝ) * (Q : ℝ) + 1)
    (max (10 ^ 20 * ((K_fixed * K_fixed + 1 : ℕ) : ℝ) * (2 ^ 14 : ℝ) + (Z_m : ℝ) + (K_fixed : ℝ) ^ 10 + 1000)
      (16 * (10 ^ 16 : ℝ))))
  set L0 : ℝ := max L1 L2
  set X : ℕ := max X_rk (max X_up0 (max (max X₀ 3) (max (10 ^ 6) (max (Nat.ceil T_dom) (max (Nat.ceil T_H) (Nat.ceil (Real.exp L0)))))))
  refine ⟨X, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))), ?_⟩
  have hX6 : 10 ^ 6 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hXTdom : T_dom ≤ (X : ℝ) := (Nat.le_ceil T_dom).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hXTH : T_H ≤ (X : ℝ) := (Nat.le_ceil T_H).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
  have hXexp : Real.exp L0 ≤ (X : ℝ) := (Nat.le_ceil (Real.exp L0)).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
  have hL0_le : L0 ≤ Real.log (X : ℝ) := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos L0) hXexp
  have hL1_le : L1 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hL0_le
  have hL2_le : L2 ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hL0_le
  have hlogX_20 : (10 ^ 20 : ℝ) ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hL1_le
  have hlogX_10 : (10 ^ 10 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_10]
  set D : ℕ := ⌊(10 : ℝ)⁻¹ ^ 8 * Real.log (X : ℝ)⌋₊
  set Hmax : ℕ := ⌊B_β * Real.log (X : ℝ)⌋₊
  set R : ℕ := ⌊(X : ℝ) ^ ((5 : ℝ) / (10 ^ 8 : ℝ))⌋₊
  set R0 : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ))⌋₊
  set zStar : ℕ := ⌊(Real.log (X : ℝ)) ^ 16⌋₊
  have hD_lo : (10 : ℝ)⁻¹ ^ 8 * Real.log (X : ℝ) - 1 < (D : ℝ) := Nat.sub_one_lt_floor _
  have hD_hi : (D : ℝ) ≤ (10 : ℝ)⁻¹ ^ 8 * Real.log (X : ℝ) := Nat.floor_le (by positivity)
  have hD_half : (1 / (2 * (10 ^ 8 : ℝ))) * Real.log (X : ℝ) ≤ (D : ℝ) := by
    have : (10 : ℝ)⁻¹ ^ 8 = 1 / (10 ^ 8 : ℝ) := by norm_num
    linarith
  have hD_big : max 20000 (max (Z_e : ℝ) (max u0_up (Real.exp (6 * (10 ^ 13 : ℝ))))) ≤ (D : ℝ) := by
    have hL := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL1_le
    dsimp only [L1] at hL1_le
    have hL' : 2 * (10 ^ 8 : ℝ) * max 20000 (max (Z_e : ℝ) (max u0_up (Real.exp (6 * (10 ^ 13 : ℝ))))) + 2 * (10 ^ 8 : ℝ) ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL1_le
    linarith
  have hD_20k : 20000 ≤ D := by exact_mod_cast (le_max_left _ _).trans hD_big
  have hD_Ze : Z_e ≤ D := by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hD_big
  have hD_u0 : u0_up ≤ (D : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hD_big
  have hD_exp : Real.exp (6 * (10 ^ 13 : ℝ)) ≤ (D : ℝ) := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hD_big
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlogD_ge : 6 * (10 ^ 13 : ℝ) ≤ Real.log (D : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hD_exp
  have hlog_sm : 3 * Real.log (X : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / (10 ^ 5 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 := mul_le_mul hD_half hlogD_ge (by positivity) (by positivity)
    linarith
  have hH_hi : (Hmax : ℝ) ≤ B_β * Real.log (X : ℝ) := Nat.floor_le (by positivity)
  have hH_ge4 : 4 ≤ Hmax := Nat.le_floor (by push_cast; nlinarith only [hBβ_ge2, hlogX_10])
  have hH_X1000 : (Hmax : ℝ) ≤ (X : ℝ) / 1000 := by
    have h1 := hTH (X : ℝ) hXTH
    rw [pow_one, Real.rpow_one] at h1
    have h2 : B_β * Real.log (X : ℝ) ≤ B_β * ((1 / (1000 * B_β)) * (X : ℝ)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : B_β * ((1 / (1000 * B_β)) * (X : ℝ)) = (X : ℝ) / 1000 := by field_simp [(by linarith : B_β ≠ 0)]
    linarith
  have hlogH_le : Real.log (Hmax : ℝ) ≤ Real.log (X : ℝ) / (10 ^ 8 : ℝ) := by
    have h1 : Real.log (Hmax : ℝ) ≤ Real.log (B_β * Real.log (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < Hmax by omega)) hH_hi
    have h2 : Real.log (B_β * Real.log (X : ℝ)) ≤ Real.log B_β + Real.log (Real.log (X : ℝ)) := by
      rw [Real.log_mul (by linarith) hlogX_pos.ne']
    have hlogB : Real.log B_β ≤ B_β := by linarith [Real.log_le_sub_one_of_pos (show 0 < B_β by linarith)]
    have hloglog : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
      have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogX_pos)
      rw [Real.log_sqrt hlogX_pos.le] at hs; linarith
    have hB_sm : 2 * (10 ^ 8 : ℝ) * (B_β + 1) ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hL1_le
    have hsq_sm : 2 * Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) / (2 * (10 ^ 8 : ℝ)) := by
      have h1616 : (16 * (10 ^ 16 : ℝ)) ≤ Real.log (X : ℝ) :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL2_le
      have hsq : Real.sqrt (16 * (10 ^ 16 : ℝ)) ≤ Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_le_sqrt h1616
      have h48 : (4 * (10 ^ 8 : ℝ)) ≤ Real.sqrt (Real.log (X : ℝ)) := by
        refine (le_of_eq ?_).trans hsq; rw [show (16 * (10 ^ 16 : ℝ)) = (4 * (10 ^ 8 : ℝ)) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hmul : Real.sqrt (Real.log (X : ℝ)) * (4 * (10 ^ 8 : ℝ)) ≤ Real.log (X : ℝ) :=
        calc Real.sqrt (Real.log (X : ℝ)) * (4 * (10 ^ 8 : ℝ))
            ≤ Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_left h48 (Real.sqrt_nonneg _)
          _ = Real.log (X : ℝ) := Real.mul_self_sqrt hlogX_pos.le
      rw [le_div_iff₀ (by norm_num)]; linarith only [hmul]
    linarith
  have hH_exp : (Hmax : ℝ) ≤ Real.exp (Real.log (X : ℝ) / (10 ^ 5 : ℝ)) / (4 * (10 ^ 5 : ℝ)) := by
    set u : ℝ := Real.log (X : ℝ) / (10 ^ 5 : ℝ)
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have hexp_u : (u / 2) ^ 2 ≤ Real.exp u := by
      have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      have h2 := pow_le_pow_left₀ (by linarith) h1 2
      rw [← Real.exp_nat_mul] at h2
      rwa [show ((2 : ℕ) : ℝ) * (u / 2) = u by push_cast; ring] at h2
    have hL_B : 16 * (10 ^ 15 : ℝ) * B_β ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL1_le
    have hstep : B_β * Real.log (X : ℝ) ≤ (u / 2) ^ 2 / (4 * (10 ^ 5 : ℝ)) := by
      dsimp only [u]; rw [le_div_iff₀ (by norm_num)]
      have : ((Real.log (X : ℝ) / (10 ^ 5 : ℝ)) / 2) ^ 2 = (Real.log (X : ℝ)) ^ 2 / (4 * (10 ^ 10 : ℝ)) := by ring
      rw [this, le_div_iff₀ (by norm_num)]; nlinarith
    exact hH_hi.trans (hstep.trans (div_le_div_of_nonneg_right hexp_u (by norm_num)))
  -- Bounds on `R`
  have hR_hi : (R : ℝ) ≤ (X : ℝ) ^ ((5 : ℝ) / (10 ^ 8 : ℝ)) := Nat.floor_le (by positivity)
  have hR_rpow_ge : (10 : ℝ) ≤ (X : ℝ) ^ ((5 : ℝ) / (10 ^ 8 : ℝ)) := by
    rw [Real.rpow_def_of_pos hXpos]
    have : (10 : ℝ) ≤ Real.log (X : ℝ) * ((5 : ℝ) / (10 ^ 8 : ℝ)) := by linarith
    linarith [Real.add_one_le_exp (Real.log (X : ℝ) * ((5 : ℝ) / (10 ^ 8 : ℝ)))]
  have hR_ge4 : 4 ≤ R := Nat.le_floor (by linarith)
  have hR_lt_X : R < X := by
    have hlt : (X : ℝ) ^ ((5 : ℝ) / (10 ^ 8 : ℝ)) < (X : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num : (5 : ℝ) / (10 ^ 8 : ℝ) < 1)
    exact_mod_cast (hR_hi.trans_lt hlt)
  have hlogR_lo : (4 / (10 ^ 8 : ℝ)) * Real.log (X : ℝ) ≤ Real.log (R : ℝ) := by
    have hR_half : (1 / 2 : ℝ) * (X : ℝ) ^ ((5 : ℝ) / (10 ^ 8 : ℝ)) ≤ (R : ℝ) := by
      have hsub : (X : ℝ) ^ ((5 : ℝ) / (10 ^ 8 : ℝ)) - 1 < (R : ℝ) := Nat.sub_one_lt_floor _
      linarith only [hsub, hR_rpow_ge]
    have hl := Real.log_le_log (by positivity) hR_half
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hXpos _).ne', Real.log_rpow hXpos, Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hl
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  -- Bounds on `R0`
  have hR0_hi : (R0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)) := Nat.floor_le (by positivity)
  have hR0_lo : (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)) - 1 ≤ (R0 : ℝ) := (Nat.sub_one_lt_floor _).le
  have hR0_ge2 : 2 ≤ R0 := Nat.le_floor (by
    rw [Real.rpow_def_of_pos hXpos]
    have : (2 : ℝ) ≤ Real.log (X : ℝ) * ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)) := by linarith
    linarith [Real.add_one_le_exp (Real.log (X : ℝ) * ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)))])
  have hR0_lt_X : R0 < X := by
    have hlt : (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)) < (X : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num : (1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ) < 1)
    exact_mod_cast (hR0_hi.trans_lt hlt)
  -- Bounds on `zStar`
  have hz_hi : (zStar : ℝ) ≤ (Real.log (X : ℝ)) ^ 16 := Nat.floor_le (by positivity)
  have hz_lo : (Real.log (X : ℝ)) ^ 16 - 1 ≤ (zStar : ℝ) := (Nat.sub_one_lt_floor _).le
  have hL_K : 10 ^ 20 * ((K_fixed * K_fixed + 1 : ℕ) : ℝ) * (2 ^ 14 : ℝ) + (Z_m : ℝ) + (K_fixed : ℝ) ^ 10 + 1000 ≤ Real.log (X : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL2_le
  have hlogX_14_le : (Real.log (X : ℝ)) ^ 15 ≤ (Real.log (X : ℝ)) ^ 16 / (10 ^ 20 : ℝ) := by
    rw [le_div_iff₀ (by norm_num)]; have : (Real.log (X : ℝ)) ^ 16 = (Real.log (X : ℝ)) ^ 15 * Real.log (X : ℝ) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hlogX_20 (by positivity)
  have hlogX_le_z : (Real.log (X : ℝ)) ^ 2 ≤ (zStar : ℝ) := by
    have h1 : (Real.log (X : ℝ)) ^ 2 + 1 ≤ (Real.log (X : ℝ)) ^ 16 := by
      have h2 := pow_le_pow_right₀ (by linarith only [hlogX_20] : (1 : ℝ) ≤ Real.log (X : ℝ)) (show 2 ≤ 15 by omega)
      have h15 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 15 := one_le_pow₀ (by linarith only [hlogX_20])
      have h16 : (Real.log (X : ℝ)) ^ 16 = (Real.log (X : ℝ)) ^ 15 * Real.log (X : ℝ) := by ring
      nlinarith only [h2, h15, h16, hlogX_20]
    linarith only [h1, hz_lo]
  have hlogX_le_z1 : Real.log (X : ℝ) ≤ (zStar : ℝ) := by nlinarith only [hlogX_20, hlogX_le_z]
  have hL_K_nn1 : (0 : ℝ) ≤ 10 ^ 20 * ((K_fixed * K_fixed + 1 : ℕ) : ℝ) * (2 ^ 14 : ℝ) := by positivity
  have hL_K_nn2 : (0 : ℝ) ≤ (Z_m : ℝ) := Nat.cast_nonneg _
  have hL_K_nn3 : (0 : ℝ) ≤ (K_fixed : ℝ) ^ 10 := by positivity
  have hz_Zm : Z_m ≤ zStar := by exact_mod_cast (show (Z_m : ℝ) ≤ (zStar : ℝ) by linarith only [hL_K, hlogX_le_z1, hL_K_nn1, hL_K_nn3])
  have hz_100 : 100 ≤ zStar := by exact_mod_cast (show (100 : ℝ) ≤ (zStar : ℝ) by linarith only [hlogX_20, hlogX_le_z1])
  have hz_K16 : 10 ^ 16 * (K_fixed * K_fixed + 1) ≤ zStar := by
    have hKnn : (0 : ℝ) ≤ ((K_fixed * K_fixed + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (10 ^ 16 : ℝ) * ((K_fixed * K_fixed + 1 : ℕ) : ℝ) ≤ 10 ^ 20 * ((K_fixed * K_fixed + 1 : ℕ) : ℝ) * (2 ^ 14 : ℝ) := by nlinarith only [hKnn]
    have hR' : (10 ^ 16 : ℝ) * ((K_fixed * K_fixed + 1 : ℕ) : ℝ) ≤ (zStar : ℝ) := by linarith only [h1, hL_K, hlogX_le_z1, hL_K_nn2, hL_K_nn3]
    have hR'' : ((10 ^ 16 * (K_fixed * K_fixed + 1) : ℕ) : ℝ) ≤ (zStar : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR'
    exact_mod_cast hR''
  have hz_K10 : (K_fixed : ℝ) ≤ (zStar : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 : (K_fixed : ℝ) ^ 10 ≤ (zStar : ℝ) := by linarith only [hL_K, hlogX_le_z1, hL_K_nn1, hL_K_nn2]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast (K_fixed : ℝ) 10, ← Real.rpow_mul (Nat.cast_nonneg _), show ((10 : ℕ) : ℝ) * ((1 : ℝ) / 10) = 1 by norm_num, Real.rpow_one] at h2
  have hD_le_z : D ≤ zStar := by
    have h1 : (D : ℝ) ≤ Real.log (X : ℝ) := hD_hi.trans (by have hle : (10 : ℝ)⁻¹ ^ 8 ≤ 1 := (by norm_num); nlinarith only [hle, hlogX_pos])
    exact_mod_cast (h1.trans hlogX_le_z1)
  have hH_le_z : Hmax ≤ zStar := by
    have hB_sm : 2 * (10 ^ 8 : ℝ) * (B_β + 1) ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hL1_le
    have hB_le : B_β ≤ Real.log (X : ℝ) := by linarith only [hB_sm, hBβ_ge2]
    have hH_le : (Hmax : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := hH_hi.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hB_le hlogX_pos.le)
    exact_mod_cast (hH_le.trans hlogX_le_z)
  have hlogR_le_logX : Real.log (R : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hR_ge4)) (by exact_mod_cast hR_lt_X.le)
  have hzR9 : (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (zStar : ℝ) := by
    have h1 : (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (10 ^ 9 : ℝ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left hlogR_le_logX (by norm_num)
    have h2 : (10 ^ 9 : ℝ) * Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_20]
    linarith only [h1, h2, hlogX_le_z]
  have hzR2 : 16 * (Real.log (R : ℝ)) ^ 2 ≤ (zStar : ℝ) := by
    have hsq : (Real.log (R : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast ((by decide : 1 ≤ 4).trans hR_ge4))) hlogR_le_logX 2
    have h3 : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (X : ℝ)) ^ 16 := pow_le_pow_right₀ (by linarith only [hlogX_20]) (by decide)
    have h16 : 16 * (Real.log (X : ℝ)) ^ 2 + 1 ≤ (Real.log (X : ℝ)) ^ 3 := by
      have : (Real.log (X : ℝ)) ^ 3 = (Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) := by ring
      nlinarith only [this, hlogX_20, show (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 by nlinarith only [hlogX_20]]
    linarith only [hsq, h3, h16, hz_lo]
  have hz_big : (10 ^ 20 : ℝ) * ((K_fixed * K_fixed + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14 ≤ (zStar : ℝ) := by
    have h14 : (Real.log (X : ℝ) + 1) ^ 14 ≤ (2 : ℝ) ^ 14 * (Real.log (X : ℝ)) ^ 14 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by linarith only [hlogX_pos]) (show Real.log (X : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) by linarith only [hlogX_20]) 14
    have hm := mul_le_mul_of_nonneg_left h14 (by positivity : 0 ≤ (10 ^ 20 : ℝ) * ((K_fixed * K_fixed + 1 : ℕ) : ℝ))
    have hcoef : (10 ^ 20 : ℝ) * ((K_fixed * K_fixed + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 14 ≤ Real.log (X : ℝ) := by linarith only [hL_K, hL_K_nn2, hL_K_nn3]
    have hm2 := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ 14)
    have hp15 : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 14 = (Real.log (X : ℝ)) ^ 15 := by ring
    have h15_16 : (Real.log (X : ℝ)) ^ 15 + 1 ≤ (Real.log (X : ℝ)) ^ 16 := by
      have h16eq : (Real.log (X : ℝ)) ^ 16 = (Real.log (X : ℝ)) ^ 15 * Real.log (X : ℝ) := by ring
      have h15ge : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 15 := one_le_pow₀ (by linarith only [hlogX_20])
      nlinarith only [h16eq, h15ge, hlogX_20]
    linarith only [hm, hm2, hp15, h15_16, hz_lo, show (10 ^ 20 : ℝ) * ((K_fixed * K_fixed + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ 14 * (Real.log (X : ℝ)) ^ 14) =
      (10 ^ 20 : ℝ) * ((K_fixed * K_fixed + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 14 * (Real.log (X : ℝ)) ^ 14 by ring]
  have hz_PqX : 100 * (K_fixed + 1) * (Nat.log 2 X + 1) ≤ zStar := by
    have hnl : ((Nat.log 2 X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hp : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by decide : 0 < 10 ^ 6) hX6))
      have hl := Real.log_le_log (by positivity) hp
      rw [Real.log_pow] at hl
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith only [hl, hlog2, hlogX_pos]
    have hK_le : ((K_fixed + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
      have hK2 : ((K_fixed + 1 : ℕ) : ℝ) ≤ ((K_fixed * K_fixed + 1 : ℕ) : ℝ) := by exact_mod_cast (show K_fixed + 1 ≤ K_fixed * K_fixed + 1 by nlinarith)
      have hKnn : (0 : ℝ) ≤ ((K_fixed * K_fixed + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmul : ((K_fixed * K_fixed + 1 : ℕ) : ℝ) ≤ 10 ^ 20 * ((K_fixed * K_fixed + 1 : ℕ) : ℝ) * (2 ^ 14 : ℝ) := by nlinarith only [hKnn]
      linarith only [hK2, hmul, hL_K, hL_K_nn2, hL_K_nn3]
    have hR' : ((100 * (K_fixed + 1) * (Nat.log 2 X + 1) : ℕ) : ℝ) ≤ (zStar : ℝ) := by
      have hnl1 : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by push_cast; linarith only [hnl, hlogX_20]
      have hprod : ((K_fixed + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * (Real.log (X : ℝ)) ^ 2 :=
        (mul_le_mul hK_le hnl1 (Nat.cast_nonneg _) hlogX_pos.le).trans_eq (by ring)
      have h3 : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (X : ℝ)) ^ 16 := pow_le_pow_right₀ (by linarith only [hlogX_20]) (by decide)
      have h300 : 300 * (Real.log (X : ℝ)) ^ 2 + 1 ≤ (Real.log (X : ℝ)) ^ 3 := by
        have h3eq : (Real.log (X : ℝ)) ^ 3 = (Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) := by ring
        nlinarith only [h3eq, hlogX_20, show (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 by nlinarith only [hlogX_20]]
      have h100 : ((100 * (K_fixed + 1) * (Nat.log 2 X + 1) : ℕ) : ℝ) = 100 * (((K_fixed + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ)) := by
        push_cast; ring
      rw [h100]; linarith only [hprod, h3, h300, hz_lo]
    exact_mod_cast hR'
  have hlogz_le20 : Real.log (zStar : ℝ) ≤ 20 * Real.log (D : ℝ) := by
    have h1 : Real.log (zStar : ℝ) ≤ 16 * Real.log (Real.log (X : ℝ)) := by
      simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 100) hz_100)) hz_hi
    have h2 : Real.log (Real.log (X : ℝ)) - Real.log (2 * (10 ^ 8 : ℝ)) ≤ Real.log (D : ℝ) := by
      have hd := Real.log_le_log (by positivity) hD_half
      rw [Real.log_mul (by positivity) hlogX_pos.ne', Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub] at hd
      linarith
    have hexp100 : Real.exp 100 ≤ Real.log (X : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hL1_le
    have hll100 : (100 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 100) hexp100
    have hlog28 : Real.log (2 * (10 ^ 8 : ℝ)) ≤ 20 := by
      have he20 : (2 * (10 ^ 8 : ℝ)) ≤ Real.exp 20 := by
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he1 20
        rw [← Real.exp_nat_mul] at hp
        have h20 : ((20 : ℕ) : ℝ) * 1 = 20 := by norm_num
        rw [h20] at hp; exact (by norm_num : (2 * (10 ^ 8 : ℝ)) ≤ (2.7 : ℝ) ^ 20).trans hp
      simpa [Real.log_exp] using Real.log_le_log (by positivity) he20
    linarith
  have hL1_wt : 8 * (Q : ℝ) ≤ Real.log (R : ℝ) := by
    have hQ_le : 2 * (10 ^ 8 : ℝ) * (Q : ℝ) + 1 ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hL2_le
    linarith
  have hL2_wt : 10 * A_fixed * ((Q : ℝ) * (2 * (2000 * (Real.log (zStar : ℝ)) ^ 2 + 6) + 2) + 1) /
        (c_m / Real.log (zStar : ℝ)) ≤ Real.log (R : ℝ) := by
    have hlogz_ge1 : (1 : ℝ) ≤ Real.log (zStar : ℝ) := by
      have he1 : Real.exp 1 ≤ (zStar : ℝ) := by linarith [Real.exp_one_lt_d9, show (100 : ℝ) ≤ (zStar : ℝ) by exact_mod_cast hz_100]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he1
    have hlogz_le : Real.log (zStar : ℝ) ≤ 16 * Real.log (Real.log (X : ℝ)) := by
      simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 100) hz_100)) hz_hi
    have hrew : 10 * A_fixed * ((Q : ℝ) * (2 * (2000 * (Real.log (zStar : ℝ)) ^ 2 + 6) + 2) + 1) / (c_m / Real.log (zStar : ℝ)) =
        (10 * A_fixed / c_m) * ((Q : ℝ) * (4000 * (Real.log (zStar : ℝ)) ^ 2 + 14) + 1) * Real.log (zStar : ℝ) := by
      field_simp [hc_m.ne']; ring
    rw [hrew]
    have hmid : (Q : ℝ) * (4000 * (Real.log (zStar : ℝ)) ^ 2 + 14) + 1 ≤ ((Q : ℝ) * 4014 + 1) * (Real.log (zStar : ℝ)) ^ 2 := by
      nlinarith [one_le_pow₀ hlogz_ge1 (n := 2)]
    have h1 : (10 * A_fixed / c_m) * ((Q : ℝ) * (4000 * (Real.log (zStar : ℝ)) ^ 2 + 14) + 1) * Real.log (zStar : ℝ) ≤
        C_wt * (Real.log (zStar : ℝ)) ^ 3 := by
      dsimp only [C_wt]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 10 * A_fixed / c_m)) (by linarith : 0 ≤ Real.log (zStar : ℝ))
      exact this.trans_eq (by ring)
    have h2 : (Real.log (zStar : ℝ)) ^ 3 ≤ 4096 * (Real.log (Real.log (X : ℝ))) ^ 3 :=
      (pow_le_pow_left₀ (by linarith) hlogz_le 3).trans_eq (by ring)
    have h3 := hLwt (Real.log (X : ℝ)) ((le_max_left _ _).trans hL2_le)
    rw [Real.rpow_one] at h3
    have h4 : C_wt * (4096 * (Real.log (Real.log (X : ℝ))) ^ 3) ≤ (4 / (10 ^ 8 : ℝ)) * Real.log (X : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C_wt * 4096)
      refine (le_of_eq (by ring)).trans (hm.trans_eq ?_)
      field_simp [hCwt_pos.ne']
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hCwt_pos.le).trans (h4.trans hlogR_lo))
  have hlog_close : (β 3 - β 0 + 2) * (2 / Real.log (X : ℝ)) < ε / 4 := by
    have hLε : 8 * (β 3 - β 0 + 2) / ε + 1 ≤ Real.log (X : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hL1_le
    have h1 : 8 * (β 3 - β 0 + 2) / ε < Real.log (X : ℝ) := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    rw [← mul_div_assoc, div_lt_div_iff₀ hlogX_pos (by norm_num)]; linarith
  exact ⟨hlogX_10, hlog_close, hD_20k, hD_Ze, hD_u0, hD_le_z, hlog_sm, hH_ge4, hH_X1000, hH_le_z,
    hlogH_le, hH_exp, hR_ge4, hR_lt_X, hR_hi, hlogR_lo, hR0_ge2, hR0_lt_X, hR0_lo, hR0_hi,
    hz_Zm, hz_100, hz_K16, hz_K10, hzR9, hzR2, hz_big, hz_PqX, hlogz_le20, hL1_wt, hL2_wt, hTdom (X : ℝ) hXTdom⟩

set_option maxHeartbeats 1600000 in
/-- Core 4-block prime-gap theorem: for any strictly increasing `β : Fin 4 → ℝ`, `ε > 0`, and `X₀ : ℕ`,
there exist `i < j` in `Fin 4` and consecutive primes `max X₀ 3 ≤ p < q` with
`|(q - p) / log p - (β j - β i)| < ε`. -/
theorem exists_pair_for_eps_X0 (β : Fin 4 → ℝ)
    (hβ : ∀ i j : Fin 4, i < j → β i < β j)
    (ε : ℝ) (X₀ : ℕ) (hε : 0 < ε) :
    ∃ (i j : Fin 4), i < j ∧ ∃ p q : ℕ,
      max X₀ 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      (∀ m ∈ Finset.Ioc p (q - 1), ¬ m.Prime) ∧
      |(((q - p : ℕ) : ℝ) / Real.log (p : ℝ)) - (β j - β i)| < ε := by
  have hm2 : 2 ≤ m_fixed := m_fixed_bounds.1
  have hK2 : 2 ≤ K_fixed := by unfold K_fixed; omega
  have hm1 : 1 ≤ m_fixed := (by decide : 1 ≤ 2).trans hm2
  have hK1 : 1 ≤ K_fixed := (by decide : 1 ≤ 2).trans hK2
  have hA_ge100 : (100 : ℝ) ≤ A_fixed := A_fixed_ge_100
  have hA_pos : 0 < A_fixed := by linarith only [hA_ge100]
  obtain ⟨X_rk, _, hRankin⟩ := exists_rankin_four_block_cover β hβ hε m_fixed hm1
  obtain ⟨X_up0, u0_up, C_p, _, _, hCp_ge1, hS3_up⟩ := S3_pair_upper_bound
  obtain ⟨C_grh, hC_grh, hgrh⟩ := grh_prog_error
  obtain ⟨Z_e, _, heuler⟩ := euler_ratio_W'_Wz_le
  obtain ⟨Z_m, c_m, _, hc_m, hWz_mert⟩ := Wz_totient_ratio_ge
  obtain ⟨X, hX_rk, hX_up0, hX_X0, hX6, hlogX_10, hlog_close, hD_20k, hD_Ze, hD_u0, hD_le_z, hlog_sm,
    hH_ge4, hH_X1000, hH_le_z, hlogH_le, hH_exp, hR_ge4, hR_lt_X, hR_hi, hlogR_lo, hR0_ge2, hR0_lt_X,
    hR0_lo, hR0_hi, hz_Zm, hz_100, hz_K16, hz_K10, hzR9, hzR2, hz_big, hz_PqX, hlogz_le20, hL1_wt,
    hL2_wt, hdom⟩ := exists_sieve_X β hβ u0_up hε hC_grh hCp_ge1 hc_m X₀ X_rk X_up0 Z_e Z_m
  set β' : Fin 4 → ℝ := fun r => β r - β 0 + 1
  set B_β : ℝ := β' 3 + 1
  set D : ℕ := ⌊(10 : ℝ)⁻¹ ^ 8 * Real.log (X : ℝ)⌋₊
  set Hmax : ℕ := ⌊B_β * Real.log (X : ℝ)⌋₊
  set R : ℕ := ⌊(X : ℝ) ^ ((5 : ℝ) / (10 ^ 8 : ℝ))⌋₊
  set R0 : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ))⌋₊
  set zStar : ℕ := ⌊(Real.log (X : ℝ)) ^ 16⌋₊
  have hX1 : 1 ≤ X := (by decide : 1 ≤ 10 ^ 6).trans hX6
  have hX3 : 3 ≤ X := (by decide : 3 ≤ 10 ^ 6).trans hX6
  have hD_ge1 : 1 ≤ D := (by decide : 1 ≤ 20000).trans hD_20k
  have hR1 : 1 ≤ R := (by decide : 1 ≤ 4).trans hR_ge4
  have hR2 : 2 ≤ R := (by decide : 2 ≤ 4).trans hR_ge4
  have hz2 : 2 ≤ zStar := (by decide : 2 ≤ 100).trans hz_100
  have hz4 : 4 ≤ zStar := (by decide : 4 ≤ 100).trans hz_100
  have hz_K10' : 10 ^ 10 * (K_fixed * K_fixed + 1) ≤ zStar := (Nat.mul_le_mul_right _ (by decide)).trans hz_K16
  obtain ⟨h, Wbad, v0, _, hD_le_H, hv0_lt, hW'2, hW'3, hW'_hi, _, hWb_pf, hh_pr, _, hv0_cop, hcov, hpair⟩ :=
    hRankin X hX_rk
  set W' : ℕ := TZPS.primorial D * Wbad
  set W : ℕ := Wz zStar Wbad
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 10 ^ 6) hX6)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 10 ^ 6) hX6)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_10]
  have hW'1 : 1 ≤ W' := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hv0_lt; exact Nat.not_lt_zero v0 hv0_lt)
  have hWb1 : 1 ≤ Wbad := Nat.pos_of_ne_zero (fun h0 => by simp [W', h0] at hW'1)
  have hW1 : 1 ≤ W := Wz_pos hWb1
  have hW'_pos : (0 : ℝ) < (W' : ℝ) := by exact_mod_cast hW'1
  have hphiW'_pos : (0 : ℝ) < (W'.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW'1
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW1
  have hphiW_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW1
  have hphiW'_le : (W'.totient : ℝ) ≤ (W' : ℝ) := by exact_mod_cast Nat.totient_le W'
  have hW'_dvd : W' ∣ W := Nat.mul_dvd_mul_right
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hD_le_z))) Wbad
  have hW'_lo : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W' := fun p hp hpD =>
    dvd_trans ((TZPS.prime_dvd_primorial_iff hp).mpr hpD) (dvd_mul_right _ _)
  have hW'_u0 : ∀ p : ℕ, p.Prime → (p : ℝ) < u0_up → p ∣ W' := fun p hp hpu =>
    hW'_lo p hp (by exact_mod_cast (show (p : ℝ) ≤ (D : ℝ) from hpu.le.trans hD_u0))
  have hWbad_le_z : ∀ p ∈ Wbad.primeFactors, p ≤ zStar := fun p hp => (hWb_pf p hp).2.trans hH_le_z
  have hW'_pf_le : ∀ p ∈ W'.primeFactors, p ≤ Hmax := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    rcases hpp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h1 | h2
    · exact ((TZPS.prime_dvd_primorial_iff hpp).mp h1).trans hD_le_H
    · exact (hWb_pf p (Nat.mem_primeFactors.mpr ⟨hpp, h2, Nat.pos_iff_ne_zero.mp hWb1⟩)).2
  have hH2_hi_X := H2_uniform_upper_for_rankin hW'1 hD_20k hH_ge4 hW'_lo hW'_pf_le hlogX_10 hlog_sm hlogH_le hH_exp
  -- Flatten `Fin 4 × Fin m_fixed` to `Fin K_fixed`
  let e : Fin 4 × Fin m_fixed ≃ Fin K_fixed := finProdFinEquiv
  let hFlat : Fin K_fixed → ℕ := fun u => h (e.symm u).1 (e.symm u).2
  have hpair_flat : ∀ n a b (u v : Fin K_fixed), u ≠ v →
      a ∣ n + hFlat u → b ∣ n + hFlat v → Nat.Coprime a W' → Nat.Coprime a b := fun n a b u v huv =>
    hpair n a b (e.symm u) (e.symm v) (fun heq => huv (e.symm.injective heq))
  have hdiff_flat : ∀ u v : Fin K_fixed, u ≠ v → ∀ p : ℕ, p.Prime →
      p ∣ Int.natAbs ((hFlat u : ℤ) - (hFlat v : ℤ)) → p ∣ W' := fun u v huv p hp hpd => by
    by_contra hndW'
    have hcopW' : Nat.Coprime p W' := hp.coprime_iff_not_dvd.mpr hndW'
    set n : ℕ := p * (hFlat u + 1) - hFlat u
    have hle : hFlat u ≤ p * (hFlat u + 1) := by nlinarith only [hp.two_le]
    have hnu : n + hFlat u = p * (hFlat u + 1) := Nat.sub_add_cancel hle
    have hp_u : p ∣ n + hFlat u := ⟨hFlat u + 1, hnu⟩
    have hp_v : p ∣ n + hFlat v := by
      rcases le_total (hFlat u) (hFlat v) with hle' | hle'
      · have habs : Int.natAbs ((hFlat u : ℤ) - (hFlat v : ℤ)) = hFlat v - hFlat u := by
          have : (hFlat u : ℤ) - (hFlat v : ℤ) = -((hFlat v - hFlat u : ℕ) : ℤ) := by omega
          rw [this, Int.natAbs_neg, Int.natAbs_natCast]
        rw [habs] at hpd
        have hsum : n + hFlat v = (n + hFlat u) + (hFlat v - hFlat u) := by omega
        rw [hsum]; exact dvd_add hp_u hpd
      · have habs : Int.natAbs ((hFlat u : ℤ) - (hFlat v : ℤ)) = hFlat u - hFlat v := by
          have : (hFlat u : ℤ) - (hFlat v : ℤ) = ((hFlat u - hFlat v : ℕ) : ℤ) := by omega
          rw [this, Int.natAbs_natCast]
        rw [habs] at hpd
        have hsum : (n + hFlat v) + (hFlat u - hFlat v) = n + hFlat u := by omega
        exact (Nat.dvd_add_left hpd).mp (hsum ▸ hp_u)
    have hcop_pp : Nat.Coprime p p := hpair_flat n p p u v huv hp_u hp_v hcopW'
    exact hp.not_dvd_one (hcop_pp.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl dvd_rfl)
  have hhFlat_le_Hmax : ∀ u : Fin K_fixed, hFlat u ≤ Hmax := fun u => (hh_pr (e.symm u).1 (e.symm u).2).2.2.2.2
  have hH_lt_X : Hmax < X := by exact_mod_cast (hH_X1000.trans_lt (by linarith only [hXpos] : (X : ℝ) / 1000 < (X : ℝ)))
  have hhFlat_le_X : ∀ u : Fin K_fixed, hFlat u ≤ X := fun u => (hhFlat_le_Hmax u).trans hH_lt_X.le
  have hhFlat_le_X1000 : ∀ u : Fin K_fixed, (hFlat u : ℝ) ≤ (X : ℝ) / 1000 := fun u =>
    (by exact_mod_cast hhFlat_le_Hmax u : (hFlat u : ℝ) ≤ (Hmax : ℝ)).trans hH_X1000
  have hv0_cop_flat : ∀ u : Fin K_fixed, Nat.Coprime (v0 + hFlat u) W' := fun u => hv0_cop (e.symm u).1 (e.symm u).2
  -- Maynard-Tao product sieve weights `y = yProd W A_fixed R`
  let y : (Fin K_fixed → ℕ) → ℝ := TZPS.yProd W (fun _ => A_fixed) R
  let lam : (Fin K_fixed → ℕ) → ℝ := TZPS.lambdaOfY K_fixed R W y
  set B : ℝ := 2 * (2 * Real.log (R : ℝ) + 2) ^ K_fixed
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; have := Real.log_nonneg (by exact_mod_cast hR1 : (1 : ℝ) ≤ (R : ℝ)); positivity
  have hy_supp : ∀ r, r ∉ TZPS.TupleBox K_fixed R W → y r = 0 := fun _ hr => TZPS.yProd_supp hr
  have hy_nn : ∀ r, 0 ≤ y r := fun r => TZPS.yProd_nonneg (fun _ => hA_pos.le) hR2 r
  have hy_dec : ∀ r c : Fin K_fixed → ℕ, (∀ ℓ, 1 ≤ c ℓ) → y (fun ℓ => r ℓ * c ℓ) ≤ y r :=
    fun r c hc => TZPS.yProd_dec (fun _ => hA_pos.le) hR2 r c hc
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 4) hR_ge4))
  have hy_le1 : ∀ r, y r ≤ 1 := fun r => by
    refine (TZPS.yProd_le_prod (fun _ => hA_pos.le) hR2 r).trans ?_
    have h1 : (∏ ℓ : Fin K_fixed, TZPS.wt1 W A_fixed R (r ℓ)) ≤ ∏ _ℓ : Fin K_fixed, (1 : ℝ) :=
      TZPS.prod_le_prod_nonneg (fun _ _ => TZPS.wt1_nonneg hA_pos.le hR2) fun ℓ _ => by
        unfold TZPS.wt1; split_ifs with hc
        · have hlogd : 0 ≤ Real.log (r ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast hc.1)
          have hden : 1 ≤ 1 + A_fixed * (Real.log (r ℓ : ℝ) / Real.log (R : ℝ)) := by
            have h0 : 0 ≤ A_fixed * (Real.log (r ℓ : ℝ) / Real.log (R : ℝ)) := mul_nonneg hA_pos.le (div_nonneg hlogd hlogR_pos.le)
            linarith only [h0]
          rw [div_le_one (by linarith only [hden])]; exact hden
        · norm_num
    exact h1.trans_eq Finset.prod_const_one
  have hB_bd : ∀ d ∈ TZPS.TupleBox K_fixed R W, |lam d| ≤ B := fun d hd =>
    lambdaOfY_abs_le_Wz hWb1 hR1 hz4 hzR9 y hy_supp (fun r => ⟨hy_nn r, hy_le1 r⟩) hd
  have hcard : ((TZPS.TupleBox K_fixed R W).card : ℝ) ≤ (R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 10) :=
    card_TupleBox_Wz_le hWb1 hz2 hR1 hK1 hz_K10
  -- Uniform `I1`, `J1`, `M1` bounds
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_pos : 0 < cW := div_pos hphiW_pos hW_pos
  have hcW_le1 : cW ≤ 1 := (div_le_one hW_pos).mpr (by exact_mod_cast Nat.totient_le W)
  have hcW_mert : c_m / Real.log (zStar : ℝ) ≤ cW := hWz_mert hz_Zm hWb1 hWbad_le_z
  have hlogz_pos : 0 < Real.log (zStar : ℝ) := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 100) hz_100))
  have hsqf := sqfHarmonic_Wz_approx_on_R hWb1 hz_100 hR_ge4 hWbad_le_z hzR2
  have hL2_cW : 10 * A_fixed * (((Nat.ceil (100 * A_fixed) : ℕ) : ℝ) * (2 * (2000 * (Real.log (zStar : ℝ)) ^ 2 + 6) + 2) + 1) / cW ≤
      Real.log (R : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hcW_mert).trans hL2_wt
  have hIJ := wt1_I1_J1_uniform_bounds_on_R hA_ge100 hR2 hcW_pos hcW_le1 (by positivity) hsqf hL1_wt hL2_cW
  set I1 : ℝ := TZPS.I1 W A_fixed R
  set J1 : ℝ := TZPS.J1 W A_fixed R
  have hI1_ge1 : (1 : ℝ) ≤ I1 := by
    have h1 : 10 * A_fixed / cW ≤ Real.log (R : ℝ) := by
      have hge1 : (1 : ℝ) ≤ ((Nat.ceil (100 * A_fixed) : ℕ) : ℝ) * (2 * (2000 * (Real.log (zStar : ℝ)) ^ 2 + 6) + 2) + 1 := by
        have hnn : (0 : ℝ) ≤ ((Nat.ceil (100 * A_fixed) : ℕ) : ℝ) * (2 * (2000 * (Real.log (zStar : ℝ)) ^ 2 + 6) + 2) := by positivity
        linarith only [hnn]
      exact (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith only [hA_pos]) hge1) hcW_pos.le).trans hL2_cW
    have h2 : 5 ≤ cW * Real.log (R : ℝ) / (2 * A_fixed) := by
      rw [div_le_iff₀ hcW_pos] at h1; rw [le_div_iff₀ (by linarith only [hA_pos])]; linarith only [h1]
    linarith only [h2, hIJ.1]
  have hJ1_ge1 : (1 : ℝ) ≤ J1 := by
    have hlogA1 : (1 : ℝ) ≤ Real.log (1 + A_fixed / 4) := by linarith only [log_one_add_A_fixed_bounds.1]
    have h1 : cW * Real.log (R : ℝ) / (2 * A_fixed) * Real.log (1 + A_fixed / 4) =
        cW * Real.log (R : ℝ) * Real.log (1 + A_fixed / 4) / (2 * A_fixed) := by ring
    have h2 : 1 ≤ cW * Real.log (R : ℝ) / (2 * A_fixed) := by
      have h10 : 10 * A_fixed / cW ≤ Real.log (R : ℝ) := by
        have hge1 : (1 : ℝ) ≤ ((Nat.ceil (100 * A_fixed) : ℕ) : ℝ) * (2 * (2000 * (Real.log (zStar : ℝ)) ^ 2 + 6) + 2) + 1 := by
          have hnn : (0 : ℝ) ≤ ((Nat.ceil (100 * A_fixed) : ℕ) : ℝ) * (2 * (2000 * (Real.log (zStar : ℝ)) ^ 2 + 6) + 2) := by positivity
          linarith only [hnn]
        exact (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith only [hA_pos]) hge1) hcW_pos.le).trans hL2_cW
      rw [div_le_iff₀ hcW_pos] at h10; rw [le_div_iff₀ (by linarith only [hA_pos])]; linarith only [h10, hA_pos]
    have h3 : (1 : ℝ) ≤ cW * Real.log (R : ℝ) / (2 * A_fixed) * Real.log (1 + A_fixed / 4) :=
      one_le_mul_of_one_le_of_one_le h2 hlogA1
    linarith only [h1, h3, hIJ.2.2.1]
  have hI1_pos : 0 < I1 := by linarith only [hI1_ge1]
  have hJ1_pos : 0 < J1 := by linarith only [hJ1_ge1]
  have hlogA_pos : 0 < Real.log (1 + A_fixed / 4) := by
    linarith only [log_one_add_A_fixed_bounds.1]
  have hratio_MI : (K_fixed : ℝ) * (TZPS.M1 W A_fixed R / I1) ≤ 1 / (10 ^ 7 : ℝ) := by
    have hM := M1_le_inv_A_mul_J1 hA_pos hR2 (W := W)
    have hJdivI : J1 / I1 ≤ 4 * Real.log (1 + A_fixed / 4) := by
      have h1 := div_le_div₀ (by positivity) hIJ.2.2.2 (by positivity : 0 < cW * Real.log (R : ℝ) / (2 * A_fixed)) hIJ.1
      refine h1.trans_eq ?_
      field_simp [hcW_pos.ne', hlogR_pos.ne', hA_pos.ne']; ring
    have hMdivI : TZPS.M1 W A_fixed R / I1 ≤ 4 * Real.log (1 + A_fixed / 4) / A_fixed := by
      have h1 := div_le_div_of_nonneg_right hM hI1_pos.le
      rw [mul_div_assoc] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hJdivI (by positivity)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hMdivI (Nat.cast_nonneg _)).trans (K_fixed_ratio_le.trans (by norm_num))
  -- Moments `S1`, `S2`, `S3` and Paley-Zygmund
  set N0 : Finset ℕ := (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')
  let w : ℕ → ℝ := fun n =>
    (∑ d ∈ TZPS.SqfTupleBox K_fixed R W, if ∀ ℓ : Fin K_fixed, d ℓ ∣ n + hFlat ℓ then lam d else 0) ^ 2
  have hw_nn : ∀ n ∈ N0, 0 ≤ w n := fun _ _ => sq_nonneg _
  have hD1 := D_sqf_yProd_tight_bounds hWb1 hR2 hz_K16 hA_pos.le hI1_pos hratio_MI
  have hQ1 := Q1_tight_bounds hR1 hz_K10' y hy_supp hy_nn hy_dec
  have hErrs := sieve_additive_errors_small hX6 (by linarith only [hlogX_10]) hW'1 hW'_hi hR2 hR_hi hR_lt_X
    hR0_ge2 hR0_hi hR0_lt_X hC_grh hCp_ge1 hcard hdom
  have hErr1 : 3 * ((TZPS.TupleBox K_fixed R W).card : ℝ) ^ 2 * B ^ 2 ≤ (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / (W' : ℝ)) := hErrs.1
  have hS1_ap := S1_sum_approx_gen (v0 := v0) hW'1 hX1 hpair_flat hW'_dvd lam (TZPS.TupleBox K_fixed R W)
    (Finset.filter_subset _ _) (fun d _ hnd => TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp hnd) hB_nn hB_bd
  rw [abs_le] at hS1_ap
  have hS1_ap1 : -(3 * ((TZPS.TupleBox K_fixed R W).card : ℝ) ^ 2 * B ^ 2) ≤
      (∑ n ∈ N0, w n) - (X : ℝ) / (W' : ℝ) * TZPS.Q1 K_fixed R W lam := hS1_ap.1
  have hS1_ap2 : (∑ n ∈ N0, w n) - (X : ℝ) / (W' : ℝ) * TZPS.Q1 K_fixed R W lam ≤
      3 * ((TZPS.TupleBox K_fixed R W).card : ℝ) ^ 2 * B ^ 2 := hS1_ap.2
  have hI1K_ge1 : (1 : ℝ) ≤ I1 ^ K_fixed := one_le_pow₀ hI1_ge1
  have hS1_pos : 0 < ∑ n ∈ N0, w n := by
    have hlo1 : (1 - 1 / (10 ^ 7 : ℝ)) * ((1 - 1 / (10 ^ 6 : ℝ)) * I1 ^ K_fixed) ≤ TZPS.Q1 K_fixed R W lam :=
      (mul_le_mul_of_nonneg_left hD1.1 (by norm_num)).trans hQ1.1
    have hlo2 := mul_le_mul_of_nonneg_left hlo1 (by positivity : 0 ≤ (X : ℝ) / (W' : ℝ))
    have hXW_pos : 0 < (X : ℝ) / (W' : ℝ) := div_pos hXpos hW'_pos
    have hlo3 : (1 / 2 : ℝ) * ((X : ℝ) / (W' : ℝ)) ≤ ((X : ℝ) / (W' : ℝ)) * ((1 - 1 / (10 ^ 7 : ℝ)) * ((1 - 1 / (10 ^ 6 : ℝ)) * I1 ^ K_fixed)) := by
      have h1 : (1 / 2 : ℝ) ≤ (1 - 1 / (10 ^ 7 : ℝ)) * ((1 - 1 / (10 ^ 6 : ℝ)) * I1 ^ K_fixed) := by linarith only [hI1K_ge1]
      exact (le_of_eq (mul_comm (1 / 2 : ℝ) ((X : ℝ) / (W' : ℝ)))).trans (mul_le_mul_of_nonneg_left h1 hXW_pos.le)
    linarith only [hS1_ap1, hErr1, hlo2, hlo3, hXW_pos]
  have hS1_hi : (∑ n ∈ N0, w n) ≤ (1 + 2 / (10 ^ 7 : ℝ)) * ((X : ℝ) / (W' : ℝ)) * I1 ^ K_fixed := by
    have hhi1 : TZPS.Q1 K_fixed R W lam ≤ (1 + 1 / (10 ^ 7 : ℝ)) * I1 ^ K_fixed :=
      hQ1.2.trans (mul_le_mul_of_nonneg_left hD1.2 (by norm_num))
    have hhi2 := mul_le_mul_of_nonneg_left hhi1 (by positivity : 0 ≤ (X : ℝ) / (W' : ℝ))
    have hXW_nn : 0 ≤ (X : ℝ) / (W' : ℝ) := by positivity
    have herr : (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / (W' : ℝ)) ≤ (1 / (10 ^ 7 : ℝ)) * ((X : ℝ) / (W' : ℝ)) * I1 ^ K_fixed := by
      have h1 : (1 / (10 ^ 8 : ℝ)) ≤ (1 / (10 ^ 7 : ℝ)) * I1 ^ K_fixed := by linarith only [hI1K_ge1]
      exact (mul_le_mul_of_nonneg_right h1 hXW_nn).trans_eq (by ring)
    linarith only [hS1_ap2, hErr1, hhi2, herr,
      show ((X : ℝ) / (W' : ℝ)) * ((1 + 1 / (10 ^ 7 : ℝ)) * I1 ^ K_fixed) + (1 / (10 ^ 7 : ℝ)) * ((X : ℝ) / (W' : ℝ)) * I1 ^ K_fixed =
        (1 + 2 / (10 ^ 7 : ℝ)) * ((X : ℝ) / (W' : ℝ)) * I1 ^ K_fixed by ring]
  set S2_lo : ℝ := (1 - 12 / (10 ^ 7 : ℝ)) * ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * J1 ^ 2 * I1 ^ (K_fixed - 1)
  set S3_hi : ℝ := (3999979 / 1000000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
    ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2)) * J1 ^ 4 * I1 ^ (K_fixed - 2)
  have hS2_pos : 0 < S2_lo := by dsimp only [S2_lo]; positivity
  have hS3_nn : 0 ≤ S3_hi := by dsimp only [S3_hi]; positivity
  have hS2_ge : ∀ (r : Fin 4) (k : Fin m_fixed), S2_lo ≤ ∑ n ∈ N0.filter (fun n => (n + h r k).Prime), w n := fun r k => by
    set u : Fin K_fixed := e (r, k)
    have hu_eq : hFlat u = h r k := by dsimp only [hFlat, u]; rw [Equiv.symm_apply_apply]
    have hS2 := S2_lower_bound_gen hWb1 hR1 hR_lt_X hX3 hhFlat_le_X hz_K10' hzR9 hW'1 hW'_dvd
      hdiff_flat u (hv0_cop_flat u) hC_grh hgrh y hy_supp hy_nn hy_dec hB_nn hB_bd
    have hD2 := D2_diag_yProd_tight_lower hWb1 hR2 hz_K16 hA_pos.le hI1_pos hratio_MI u
    have hlog3X_pos : 0 < Real.log (3 * (X : ℝ)) := Real.log_pos (by linarith only [hXgt1])
    have hlog3X_le : Real.log (3 * (X : ℝ)) ≤ (1 + 2 / (10 ^ 10 : ℝ)) * Real.log (X : ℝ) := by
      rw [Real.log_mul (by norm_num) hXpos.ne']
      have hlog3 : Real.log 3 ≤ 2 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
      linarith only [hlog3, hlogX_10]
    have hJ2I_ge1 : (1 : ℝ) ≤ J1 ^ 2 * I1 ^ (K_fixed - 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hJ1_ge1) (one_le_pow₀ hI1_ge1)
    have hXW_le_Xphi : (X : ℝ) / (W' : ℝ) ≤ (X : ℝ) / (W'.totient : ℝ) :=
      div_le_div_of_nonneg_left hXpos.le hphiW'_pos hphiW'_le
    have herr_le : (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / (W' : ℝ)) ≤
        (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / (W'.totient : ℝ)) * (J1 ^ 2 * I1 ^ (K_fixed - 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hXW_le_Xphi (by norm_num : (0 : ℝ) ≤ 1 / (10 ^ 8 : ℝ))
      have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / (W'.totient : ℝ))) hJ2I_ge1
      exact h1.trans h2
    have hmain_ge : ((1 - 1 / (10 ^ 7 : ℝ)) * (1 - 1 / (10 ^ 6 : ℝ)) - 1 / (10 ^ 8 : ℝ)) *
          ((X : ℝ) / (W'.totient : ℝ)) * (J1 ^ 2 * I1 ^ (K_fixed - 1)) ≤
        Real.log (3 * (X : ℝ)) * ∑ n ∈ N0.filter (fun n => (n + h r k).Prime), w n := by
      have hm1 := mul_le_mul_of_nonneg_left hD2 (by positivity : 0 ≤ (1 - 1 / (10 ^ 7 : ℝ)) * ((X : ℝ) / (W'.totient : ℝ)))
      rw [hu_eq] at hS2
      have hring : ((1 - 1 / (10 ^ 7 : ℝ)) * (1 - 1 / (10 ^ 6 : ℝ)) - 1 / (10 ^ 8 : ℝ)) *
            ((X : ℝ) / (W'.totient : ℝ)) * (J1 ^ 2 * I1 ^ (K_fixed - 1)) =
          (1 - 1 / (10 ^ 7 : ℝ)) * ((X : ℝ) / (W'.totient : ℝ)) * ((1 - 1 / (10 ^ 6 : ℝ)) * J1 ^ 2 * I1 ^ (K_fixed - 1)) -
            (1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / (W'.totient : ℝ)) * (J1 ^ 2 * I1 ^ (K_fixed - 1)) := by ring
      exact hring.le.trans ((sub_le_sub hm1 (hErrs.2.1.trans herr_le)).trans hS2)
    have hnum : (1 - 12 / (10 ^ 7 : ℝ)) * (1 + 2 / (10 ^ 10 : ℝ)) ≤ (1 - 1 / (10 ^ 7 : ℝ)) * (1 - 1 / (10 ^ 6 : ℝ)) - 1 / (10 ^ 8 : ℝ) := by norm_num
    have hS2_mul : S2_lo * Real.log (3 * (X : ℝ)) ≤ Real.log (3 * (X : ℝ)) * ∑ n ∈ N0.filter (fun n => (n + h r k).Prime), w n := by
      have h1 := mul_le_mul_of_nonneg_left hlog3X_le hS2_pos.le
      have h2 : S2_lo * ((1 + 2 / (10 ^ 10 : ℝ)) * Real.log (X : ℝ)) =
          ((1 - 12 / (10 ^ 7 : ℝ)) * (1 + 2 / (10 ^ 10 : ℝ))) * ((X : ℝ) / (W'.totient : ℝ)) * (J1 ^ 2 * I1 ^ (K_fixed - 1)) := by
        dsimp only [S2_lo]; field_simp [hphiW'_pos.ne', hlogX_pos.ne']
      rw [h2] at h1
      have h3 : ((1 - 12 / (10 ^ 7 : ℝ)) * (1 + 2 / (10 ^ 10 : ℝ))) * ((X : ℝ) / (W'.totient : ℝ)) * (J1 ^ 2 * I1 ^ (K_fixed - 1)) ≤
          ((1 - 1 / (10 ^ 7 : ℝ)) * (1 - 1 / (10 ^ 6 : ℝ)) - 1 / (10 ^ 8 : ℝ)) * ((X : ℝ) / (W'.totient : ℝ)) * (J1 ^ 2 * I1 ^ (K_fixed - 1)) := by
        have hm := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ ((X : ℝ) / (W'.totient : ℝ)) * (J1 ^ 2 * I1 ^ (K_fixed - 1)))
        exact (le_of_eq (show ((1 - 12 / (10 ^ 7 : ℝ)) * (1 + 2 / (10 ^ 10 : ℝ))) * ((X : ℝ) / (W'.totient : ℝ)) * (J1 ^ 2 * I1 ^ (K_fixed - 1)) =
          ((1 - 12 / (10 ^ 7 : ℝ)) * (1 + 2 / (10 ^ 10 : ℝ))) * (((X : ℝ) / (W'.totient : ℝ)) * (J1 ^ 2 * I1 ^ (K_fixed - 1))) by ring)).trans
          (hm.trans_eq (by ring))
      exact h1.trans (h3.trans hmain_ge)
    exact le_of_mul_le_mul_left (by linarith only [hS2_mul, mul_comm S2_lo (Real.log (3 * (X : ℝ)))]) hlog3X_pos
  have hS3_le : ∀ (r : Fin 4) (k1 k2 : Fin m_fixed), k1 ≠ k2 →
      (∑ n ∈ N0.filter (fun n => (n + h r k1).Prime ∧ (n + h r k2).Prime), w n) ≤ S3_hi := fun r k1 k2 hk12 => by
    set u : Fin K_fixed := e (r, k1)
    set v : Fin K_fixed := e (r, k2)
    have huv : u ≠ v := fun heq => hk12 (congrArg Prod.snd (e.injective heq))
    have hu_eq : hFlat u = h r k1 := by dsimp only [hFlat, u]; rw [Equiv.symm_apply_apply]
    have hv_eq : hFlat v = h r k2 := by dsimp only [hFlat, v]; rw [Equiv.symm_apply_apply]
    have hR0_hi4 : (R0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      hR0_hi.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))
    have hW'_100 : (W' : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) :=
      hW'_hi.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))
    have hlog_sm2 : Real.log (X : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / 2 := by
      have hnn : 0 ≤ Real.log (X : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) :=
        div_nonneg hlogX_pos.le (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hD_ge1)))
      linarith only [hlog_sm, hnn,
        show 3 * Real.log (X : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) = 3 * (Real.log (X : ℝ) / ((D : ℝ) * Real.log (D : ℝ))) by ring]
    have hS3 := hS3_up huv hWb1 hR1 hX_up0 (hhFlat_le_X u) (hhFlat_le_X1000 v) hW'1 hW'2 hW'3 hW'_dvd
      hR0_ge2 hR_lt_X hR0_lt_X hR0_lo hR0_hi4 hD_20k hW'_100 hW'_lo hW'_u0 hlog_sm2
      (fun m hm1 hmR0 => hH2_hi_X m hm1 (hmR0.trans hR0_lt_X.le)) hz_K10' hzR9 hz_big hz_PqX
      (hv0_cop_flat u) (hv0_cop_flat v) hdiff_flat hC_grh hgrh y hy_supp hy_nn hy_dec hB_nn hB_bd
    dsimp only at hS3; rw [hu_eq, hv_eq] at hS3
    have hD2p := D2_pair_yProd_upper (W := W) huv hR2 hA_pos.le
    have hmain := mul_le_mul_of_nonneg_left hD2p (by positivity : 0 ≤ (3999978 / 1000000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
      ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2)))
    have hWphi_ge1 : (1 : ℝ) ≤ (W' : ℝ) / (W'.totient : ℝ) := (one_le_div hphiW'_pos).mpr hphiW'_le
    have hJ4I_ge1 : (1 : ℝ) ≤ J1 ^ 4 * I1 ^ (K_fixed - 2) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hJ1_ge1) (one_le_pow₀ hI1_ge1)
    have herr_le : (1 / (10 ^ 7 : ℝ)) * ((X : ℝ) / ((W' : ℝ) * (Real.log (X : ℝ)) ^ 2)) ≤
        (1 / 1000000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
          ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2)) * (J1 ^ 4 * I1 ^ (K_fixed - 2)) := by
      have h1 : (X : ℝ) / ((W' : ℝ) * (Real.log (X : ℝ)) ^ 2) ≤ (X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
        div_le_div_of_nonneg_left hXpos.le (by positivity) (mul_le_mul_of_nonneg_right hphiW'_le (sq_nonneg _))
      have h2 := mul_le_mul (by norm_num : (1 / (10 ^ 7 : ℝ)) ≤ 1 / 1000000) h1 (by positivity) (by norm_num)
      have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ (1 / 1000000 : ℝ) * ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2))) hWphi_ge1
      have h4 := le_mul_of_one_le_right (by positivity : 0 ≤ (1 / 1000000 : ℝ) * ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2)) * ((W' : ℝ) / (W'.totient : ℝ))) hJ4I_ge1
      exact h2.trans ((h3.trans h4).trans_eq (by ring))
    have hring3 : (3999978 / 1000000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) * ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2)) *
          (J1 ^ 4 * I1 ^ (K_fixed - 2)) +
        (1 / 1000000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) * ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2)) *
          (J1 ^ 4 * I1 ^ (K_fixed - 2)) = S3_hi := by
      dsimp only [S3_hi]; ring
    exact (hS3.trans (add_le_add hmain (hErrs.2.2.trans herr_le))).trans_eq hring3
  -- Apply `sieve_ratio_lt_four`, Paley-Zygmund on each block, 4-block pigeonhole, and consecutive prime extraction!
  have heul := heuler hD_Ze hD_le_z hWb1 hlogz_le20
  dsimp only at heul
  have hrat := sieve_ratio_lt_four hXpos hW'_pos hphiW'_pos hW_pos hphiW_pos hlogX_pos hlogR_lo hI1_pos hJ1_pos
    hIJ.2.1 hIJ.2.2.1 heul hS1_hi rfl rfl
  have hhit_all : ∀ r : Fin 4, (1 / 4 : ℝ) * (∑ n ∈ N0, w n) < ∑ n ∈ N0.filter (fun n => ∃ k : Fin m_fixed, (n + h r k).Prime), w n :=
    fun r => paley_zygmund_block_prob hm1 N0 w hw_nn (h r) hS1_pos hS2_pos hS3_nn (hS2_ge r) (hS3_le r) hrat
  obtain ⟨n, hn0, r1, r2, hr12, hk1, hk2⟩ := exists_two_blocks_hit_of_quarter_prob N0 w hw_nn h hhit_all
  obtain ⟨hnI, hnW⟩ := Finset.mem_filter.mp hn0
  have hgap_eq : min (β' 1 - β' 0) (min (β' 2 - β' 1) (β' 3 - β' 2)) =
      min (β 1 - β 0) (min (β 2 - β 1) (β 3 - β 2)) := by
    dsimp only [β']; congr 1 <;> [ring; congr 1 <;> ring]
  have hh_ext : ∀ r k, (β r - β 0 + 1) * Real.log (X : ℝ) < (h r k : ℝ) ∧
      (h r k : ℝ) < (β r - β 0 + 1 + min (ε / 4) (min ((min (β 1 - β 0) (min (β 2 - β 1) (β 3 - β 2))) / 4) ((10 : ℝ)⁻¹ ^ 8 / 2))) * Real.log (X : ℝ) ∧
      h r k ≤ Hmax := fun r k => by
    have h1 := hh_pr r k
    rw [hgap_eq] at h1
    exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.2⟩
  exact extract_consecutive_primes_from_hit hε hβ hX_X0 hH_lt_X hnI hnW hlogX_pos hlog_close hh_ext hcov r1 r2 hr12 hk1 hk2

end Merikoski4
