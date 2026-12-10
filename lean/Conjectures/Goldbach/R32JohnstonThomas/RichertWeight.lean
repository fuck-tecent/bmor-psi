import Conjectures.Goldbach.R32JohnstonThomas.BrunApplied

open Finset BigOperators

namespace R32JT

private lemma richert_upper_sum_bound {k M q0 n X z y a0 : ℕ}
    {C K_mert u0 lam dk B gap δ0 Dtot E_unit L : ℝ}
    {t eOf vfac intg : ℕ → ℝ}
    (hk : 2 ≤ k) (hM : 1 ≤ M) (hX2 : 2 ≤ X) (hn1 : 1 ≤ n)
    (hq0_4 : 4 ≤ q0) (hq0_2000 : 2000 * k + 2 ≤ q0) (hq0_pow : k ^ 2000 ≤ q0)
    (hC : 0 < C) (hK_mert : 0 < K_mert) (hdk_eq : dk = (k.divisors.card : ℝ)) (hdk_pos : 0 < dk)
    (_hu0_pos : 0 < u0) (hlam_pos : 0 < lam) (hlam_lt : lam < 499 / 1000)
    (ht0 : t 0 = 1 / u0) (htM : t M = lam)
    (ht_mono : ∀ a b : ℕ, a ≤ b → b ≤ M → t a ≤ t b)
    (ht_le_lam : ∀ i ≤ M, t i ≤ lam)
    (heOf_def : ∀ i, eOf i = min (1 / u0) ((499 / 1000 - t (i + 1)) / sHi dk))
    (hintg_nn : ∀ i ∈ Finset.range M, 0 ≤ intg i)
    (hB_def : B = ∑ i ∈ Finset.range M, (vfac i) ^ k.divisors.card * intg i)
    (hB_nn : 0 ≤ B)
    (hδ0_pos : 0 < δ0)
    (hδV : (1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * δ0 *
      (∑ i ∈ Finset.range M, (vfac i) ^ k.divisors.card) = (995 / 1000 : ℝ) * (gap / 8))
    (hz_def : z = ⌊(X : ℝ) ^ (1 / u0)⌋₊) (hy_def : y = ⌊(X : ℝ) ^ lam⌋₊)
    (hL_def : L = lam * Real.log (X : ℝ)) (hDtot_def : Dtot = (X : ℝ) ^ (499 / 1000 : ℝ))
    (hE_unit_def : E_unit = Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
      (Real.log (2 * (smallMod k q0 : ℝ) * Dtot * (X : ℝ))) ^ 2 +
      ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ))
    (hprog : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ j ∈ (Finset.range (X + 1)).filter (fun j => j % q = a % q),
          ArithmeticFunction.vonMangoldt j) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hsmall_q0 : 4 * dk / (q0 : ℝ) + K_mert * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 10000)
    (hmert_n : ∀ a b : ℕ, 3 ≤ a → a ≤ b →
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (rho k n p : ℝ) / ((p : ℝ) - 1)) ≤
        dk * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + K_mert * (a : ℝ) ^ (-(1 / 4 : ℝ)))
    (hXk : ∀ j ≤ X, j ^ k < n)
    (ha0 : Nat.Coprime a0 (smallMod k q0))
    (hpiece_hyp : ∀ i ∈ Finset.range M,
      let wi := ⌊(X : ℝ) ^ (eOf i)⌋₊
      let ai := ⌊(X : ℝ) ^ (t i)⌋₊
      let bi := ⌊(X : ℝ) ^ (t (i + 1))⌋₊
      q0 ≤ wi ∧ wi ≤ z ∧ z ≤ ai ∧ ai ≤ bi ∧
      sieveV k n q0 wi / sieveV k n q0 z ≤ (2001 / 2000 : ℝ) * (vfac i) ^ k.divisors.card ∧
      (∑ q ∈ (Finset.Ioc ai bi).filter Nat.Prime,
        (1 - Real.log (q : ℝ) / L) * ((rho k n q : ℝ) / ((q : ℝ) - 1))) ≤ intg i + δ0) :
    (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
      (1 - Real.log (q : ℝ) / L) *
        ∑ j ∈ (((Finset.Icc 1 X).filter (fun j => j % smallMod k q0 = a0 % smallMod k q0 ∧ Nat.Coprime j n)).filter
            (fun j => q ∣ (n - j ^ k))).filter
          (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k)),
          ArithmeticFunction.vonMangoldt j) ≤
      (995 / 1000 : ℝ) * ((1059 / 1000 : ℝ) * B + gap / 8) *
        ((X : ℝ) / (Nat.totient (smallMod k q0) : ℝ)) * sieveV k n q0 z +
      (M : ℝ) * Dtot * E_unit := by
  subst hdk_eq hz_def hy_def hL_def hDtot_def hE_unit_def
  set M0 : ℕ := smallMod k q0
  set z : ℕ := ⌊(X : ℝ) ^ (1 / u0)⌋₊
  set y : ℕ := ⌊(X : ℝ) ^ lam⌋₊
  set L : ℝ := lam * Real.log (X : ℝ)
  set Dtot : ℝ := (X : ℝ) ^ (499 / 1000 : ℝ)
  set E_unit : ℝ := Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
    (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2 +
    ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)
  let 𝒜 : Finset ℕ := (Finset.Icc 1 X).filter (fun j => j % M0 = a0 % M0 ∧ Nat.Coprime j n)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hL_pos : 0 < L := mul_pos hlam_pos hlogX_pos
  have hDtot1 : 1 ≤ Dtot := Real.one_le_rpow hX1R (by norm_num)
  have hE_unit_nn : 0 ≤ E_unit := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    dsimp only [E_unit]; positivity
  have hIoc_part : (Finset.Ioc z y).filter Nat.Prime =
      (Finset.range M).biUnion (fun i => (Finset.Ioc ⌊(X : ℝ) ^ (t i)⌋₊ ⌊(X : ℝ) ^ (t (i + 1))⌋₊).filter Nat.Prime) := by
    ext q
    simp only [mem_filter, mem_Ioc, mem_biUnion, mem_range]
    constructor
    · rintro ⟨⟨hzq, hqy⟩, hqp⟩
      let S := (Finset.range M).filter (fun i => ⌊(X : ℝ) ^ (t i)⌋₊ < q)
      have hSne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa only [ht0] using hzq⟩⟩
      let i0 := S.max' hSne
      have hi0_mem := Finset.max'_mem S hSne
      have hi0_lt : i0 < M := mem_range.mp (mem_filter.mp hi0_mem).1
      have hi0_gt : ⌊(X : ℝ) ^ (t i0)⌋₊ < q := (mem_filter.mp hi0_mem).2
      have hi0_le : q ≤ ⌊(X : ℝ) ^ (t (i0 + 1))⌋₊ := by
        by_cases hlast : i0 + 1 = M
        · rw [hlast, htM]; exact hqy
        · by_contra hgt
          push Not at hgt
          have hmem : i0 + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hgt⟩
          have hle := Finset.le_max' S (i0 + 1) hmem
          omega
      exact ⟨i0, hi0_lt, ⟨hi0_gt, hi0_le⟩, hqp⟩
    · rintro ⟨i, hiM, ⟨h1, h2⟩, hqp⟩
      have hza : z ≤ ⌊(X : ℝ) ^ (t i)⌋₊ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1R
        (ht0 ▸ ht_mono 0 i (Nat.zero_le i) (by omega)))
      have hby : ⌊(X : ℝ) ^ (t (i + 1))⌋₊ ≤ y := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1R
        (htM ▸ ht_mono (i + 1) M (by omega) le_rfl))
      exact ⟨⟨by omega, by omega⟩, hqp⟩
  have hIoc_disj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ)
      (fun i => (Finset.Ioc ⌊(X : ℝ) ^ (t i)⌋₊ ⌊(X : ℝ) ^ (t (i + 1))⌋₊).filter Nat.Prime) := by
    intro i hi j hj hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hI1 := mem_Ioc.mp (mem_filter.mp h1).1
    have hI2 := mem_Ioc.mp (mem_filter.mp h2).1
    have hiM : i < M := mem_range.mp (Finset.mem_coe.mp hi)
    have hjM : j < M := mem_range.mp (Finset.mem_coe.mp hj)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ⌊(X : ℝ) ^ (t (i + 1))⌋₊ ≤ ⌊(X : ℝ) ^ (t j)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1R (ht_mono (i + 1) j (by omega) (by omega)))
      omega
    · have hle : ⌊(X : ℝ) ^ (t (j + 1))⌋₊ ≤ ⌊(X : ℝ) ^ (t i)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1R (ht_mono (j + 1) i (by omega) (by omega)))
      omega
  rw [hIoc_part, Finset.sum_biUnion hIoc_disj]
  have hpiece : ∀ i ∈ Finset.range M,
      (∑ q ∈ (Finset.Ioc ⌊(X : ℝ) ^ (t i)⌋₊ ⌊(X : ℝ) ^ (t (i + 1))⌋₊).filter Nat.Prime,
        (1 - Real.log (q : ℝ) / L) *
          ∑ j ∈ (𝒜.filter (fun j => q ∣ (n - j ^ k))).filter
            (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k)),
            ArithmeticFunction.vonMangoldt j) ≤
        (1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * (vfac i) ^ k.divisors.card * (intg i + δ0) *
          ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z +
        Dtot * E_unit := by
    intro i hi
    have hiM : i < M := mem_range.mp hi
    have hsp := hpiece_hyp i hi
    dsimp only at hsp
    obtain ⟨hqwi, hwiz, hzai, haibi, hVratio, hrich_i⟩ := hsp
    set wi := ⌊(X : ℝ) ^ (eOf i)⌋₊
    set ai := ⌊(X : ℝ) ^ (t i)⌋₊
    set bi := ⌊(X : ℝ) ^ (t (i + 1))⌋₊
    set Dmax_i : ℝ := (X : ℝ) ^ (499 / 1000 - t (i + 1))
    have hDmax_i1 : 1 ≤ Dmax_i := Real.one_le_rpow hX1R (by linarith only [hlam_lt, ht_le_lam (i + 1) (by omega)])
    have hDmax_hi : (wi : ℝ) ^ (sHi (k.divisors.card : ℝ)) ≤ Dmax_i := by
      have hwi_le : (wi : ℝ) ≤ (X : ℝ) ^ (eOf i) := Nat.floor_le (by positivity)
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg wi) hwi_le (sHi_pos hdk_pos).le
      rw [← Real.rpow_mul (Nat.cast_nonneg X)] at h1
      have hexp : eOf i * sHi (k.divisors.card : ℝ) ≤ 499 / 1000 - t (i + 1) := by
        rw [heOf_def i]
        have hle := min_le_right (1 / u0) ((499 / 1000 - t (i + 1)) / sHi (k.divisors.card : ℝ))
        have := mul_le_mul_of_nonneg_right hle (sHi_pos hdk_pos).le
        rwa [div_mul_cancel₀ _ (sHi_pos hdk_pos).ne'] at this
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX1R hexp)
    have hq_bd : ∀ q ∈ (Finset.Ioc ai bi).filter Nat.Prime,
        (1 - Real.log (q : ℝ) / L) *
          (∑ j ∈ (𝒜.filter (fun j => q ∣ (n - j ^ k))).filter
            (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k)),
            ArithmeticFunction.vonMangoldt j) ≤
        (1053 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 wi *
          ((1 - Real.log (q : ℝ) / L) * ((rho k n q : ℝ) / ((q : ℝ) - 1))) +
        Dmax_i * E_unit := by
      intro q hq
      have hIoc := mem_Ioc.mp (mem_filter.mp hq).1
      have hqp := (mem_filter.mp hq).2
      have hq_le_bi : (q : ℝ) ≤ (X : ℝ) ^ (t (i + 1)) :=
        (by exact_mod_cast hIoc.2 : (q : ℝ) ≤ (bi : ℝ)).trans (Nat.floor_le (by positivity))
      have hqD : (q : ℝ) * Dmax_i ≤ Dtot := by
        calc
          (q : ℝ) * Dmax_i ≤ (X : ℝ) ^ (t (i + 1)) * (X : ℝ) ^ (499 / 1000 - t (i + 1)) :=
            mul_le_mul_of_nonneg_right hq_le_bi (by positivity)
          _ = (X : ℝ) ^ (t (i + 1) + (499 / 1000 - t (i + 1))) := (Real.rpow_add (by positivity) _ _).symm
          _ = Dtot := by dsimp only [Dtot]; rw [add_sub_cancel]
      have hlogq_le : Real.log (q : ℝ) ≤ L := by
        have h1 := Real.log_le_log (by exact_mod_cast hqp.pos) hq_le_bi
        rw [Real.log_rpow (by positivity)] at h1
        have h2 := mul_le_mul_of_nonneg_right (ht_le_lam (i + 1) (by omega)) hlogX_pos.le
        exact h1.trans h2
      have hwt_nn : 0 ≤ 1 - Real.log (q : ℝ) / L := sub_nonneg.mpr ((div_le_one hL_pos).mpr hlogq_le)
      have hwt_le1 : 1 - Real.log (q : ℝ) / L ≤ 1 :=
        sub_le_self _ (div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_le)) hL_pos.le)
      have hup := brun_upper_sieve_bound_single hC hK_mert hprog hk hX2 hn1 hq0_4 hq0_2000 hq0_pow
        hqwi hwiz (by omega) hqp hDmax_i1 hDtot1 hDmax_hi hqD hsmall_q0 hmert_n hXk ha0
      dsimp only at hup
      have hmul : (1 - Real.log (q : ℝ) / L) *
          (∑ j ∈ (𝒜.filter (fun j => q ∣ (n - j ^ k))).filter
            (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k)),
            ArithmeticFunction.vonMangoldt j) ≤
          (1 - Real.log (q : ℝ) / L) *
            ((1053 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient M0 : ℝ)) * ((rho k n q : ℝ) / ((q : ℝ) - 1)) *
              sieveV k n q0 wi + Dmax_i * E_unit) :=
        mul_le_mul_of_nonneg_left hup hwt_nn
      have hdist : (1 - Real.log (q : ℝ) / L) *
          ((1053 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient M0 : ℝ)) * ((rho k n q : ℝ) / ((q : ℝ) - 1)) *
            sieveV k n q0 wi + Dmax_i * E_unit) =
          (1053 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 wi *
            ((1 - Real.log (q : ℝ) / L) * ((rho k n q : ℝ) / ((q : ℝ) - 1))) +
          (1 - Real.log (q : ℝ) / L) * (Dmax_i * E_unit) := by ring
      have herr_wt : (1 - Real.log (q : ℝ) / L) * (Dmax_i * E_unit) ≤ Dmax_i * E_unit := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hwt_le1 (mul_nonneg (by positivity) hE_unit_nn)
      exact (hmul.trans_eq hdist).trans (add_le_add le_rfl herr_wt)
    have hsum1 := Finset.sum_le_sum hq_bd
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum1
    have hcard_D : ((((Finset.Ioc ai bi).filter Nat.Prime).card : ℝ) * (Dmax_i * E_unit)) ≤ Dtot * E_unit := by
      have hcard_le : ((Finset.Ioc ai bi).filter Nat.Prime).card ≤ bi :=
        (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
      have hbi_le : (bi : ℝ) ≤ (X : ℝ) ^ (t (i + 1)) := Nat.floor_le (by positivity)
      have hprod : ((((Finset.Ioc ai bi).filter Nat.Prime).card : ℝ)) * Dmax_i ≤ Dtot := by
        calc
          ((((Finset.Ioc ai bi).filter Nat.Prime).card : ℝ)) * Dmax_i
              ≤ (bi : ℝ) * Dmax_i := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
          _ ≤ (X : ℝ) ^ (t (i + 1)) * (X : ℝ) ^ (499 / 1000 - t (i + 1)) :=
                mul_le_mul_of_nonneg_right hbi_le (by positivity)
          _ = Dtot := by rw [← Real.rpow_add (by positivity), add_sub_cancel]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hprod hE_unit_nn
    have hVw_le : sieveV k n q0 wi ≤ (2001 / 2000 : ℝ) * (vfac i) ^ k.divisors.card * sieveV k n q0 z := by
      have hVz_pos : 0 < sieveV k n q0 z := sieveV_pos (by omega) hq0_2000
      exact (div_le_iff₀ hVz_pos).mp hVratio
    have hmain_piece : (1053 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 wi *
        (∑ q ∈ (Finset.Ioc ai bi).filter Nat.Prime,
          (1 - Real.log (q : ℝ) / L) * ((rho k n q : ℝ) / ((q : ℝ) - 1))) ≤
        (1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * (vfac i) ^ k.divisors.card * (intg i + δ0) *
          ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z := by
      have hY_nn : (0 : ℝ) ≤ (1053 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient M0 : ℝ)) := by positivity
      have hVw_nn : 0 ≤ sieveV k n q0 wi := (sieveV_pos (by omega) hq0_2000).le
      have h1 := mul_le_mul_of_nonneg_left hrich_i (mul_nonneg hY_nn hVw_nn)
      have h2 : (1053 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 wi * (intg i + δ0) ≤
          (1053 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient M0 : ℝ)) *
            ((2001 / 2000 : ℝ) * (vfac i) ^ k.divisors.card * sieveV k n q0 z) * (intg i + δ0) := by
        have hi_nn : 0 ≤ intg i + δ0 := by linarith only [hintg_nn i hi, hδ0_pos]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVw_le hY_nn) hi_nn
      have hre : (1053 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient M0 : ℝ)) *
          ((2001 / 2000 : ℝ) * (vfac i) ^ k.divisors.card * sieveV k n q0 z) * (intg i + δ0) =
          (1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * (vfac i) ^ k.divisors.card * (intg i + δ0) *
            ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z := by ring
      exact (h1.trans h2).trans_eq hre
    exact hsum1.trans (add_le_add hmain_piece hcard_D)
  have hsum_all := Finset.sum_le_sum hpiece
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_all
  have hcoef_sum : (∑ i ∈ Finset.range M,
      (1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * (vfac i) ^ k.divisors.card * (intg i + δ0) *
        ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z) =
      ((1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * B + (995 / 1000 : ℝ) * (gap / 8)) *
        (((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z) := by
    have hfactor : ∀ i : ℕ, (1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * (vfac i) ^ k.divisors.card * (intg i + δ0) *
        ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z =
        (((1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * ((vfac i) ^ k.divisors.card * intg i)) +
         ((1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * δ0 * (vfac i) ^ k.divisors.card)) *
        (((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z) := fun i => by ring
    simp_rw [hfactor]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hB_def,
        show (1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * δ0 *
            ∑ i ∈ Finset.range M, (vfac i) ^ k.divisors.card = (995 / 1000 : ℝ) * (gap / 8) from hδV]
  have hratio_num : (1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * B + (995 / 1000 : ℝ) * (gap / 8) ≤
      (995 / 1000 : ℝ) * ((1059 / 1000 : ℝ) * B + gap / 8) := by
    linarith only [hB_nn]
  have hYV_nn : 0 ≤ ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z :=
    mul_nonneg (by positivity) (sieveV_pos (by omega) hq0_2000).le
  have hmul_YV := mul_le_mul_of_nonneg_right hratio_num hYV_nn
  rw [hcoef_sum] at hsum_all
  have hre1 : (995 / 1000 : ℝ) * ((1059 / 1000 : ℝ) * B + gap / 8) *
      (((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z) =
      (995 / 1000 : ℝ) * ((1059 / 1000 : ℝ) * B + gap / 8) *
        ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z := by ring
  have hre2 : (M : ℝ) * (Dtot * E_unit) = (M : ℝ) * Dtot * E_unit := by ring
  exact hsum_all.trans (add_le_add (hmul_YV.trans_eq hre1) (le_of_eq hre2))

private lemma richert_error_lt_main {k M q0 n X z y : ℕ}
    {C K_mert u0 lam dk α c_main η_err Dtot E_unit K_M0 A_sieve A_other A_tot : ℝ}
    (hk : 2 ≤ k) (hX3 : 3 ≤ X) (hn1 : 1 ≤ n)
    (hq0_4 : 4 ≤ q0) (hq0_2000 : 2000 * k + 2 ≤ q0) (hqz : q0 ≤ z) (hz4 : 4 ≤ z)
    (hC : 0 < C) (hK_mert : 0 < K_mert) (hdk_eq : dk = (k.divisors.card : ℝ)) (hdk_pos : 0 < dk)
    (hu0_pos : 0 < u0) (hu0_lo : sLo dk / (499 / 1000 : ℝ) < u0) (_hlam_lt : lam < 499 / 1000)
    (hα_pos : 0 < α) (hc_main_pos : 0 < c_main)
    (hη_err_le1 : η_err ≤ 1 / 4000) (hη_err_le2 : η_err ≤ 1 / u0) (hη_err_le3 : η_err ≤ 499 / 1000 - lam)
    (hA_tot_pos : 0 < A_tot)
    (hz_def : z = ⌊(X : ℝ) ^ (1 / u0)⌋₊) (hy_def : y = ⌊(X : ℝ) ^ lam⌋₊)
    (hDtot_def : Dtot = (X : ℝ) ^ (499 / 1000 : ℝ))
    (hE_unit_def : E_unit = Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
      (Real.log (2 * (smallMod k q0 : ℝ) * Dtot * (X : ℝ))) ^ 2 +
      ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ))
    (hK_M0_def : K_M0 = 2 * (Real.log (2 * (smallMod k q0 : ℝ))) ^ 2 + 8)
    (hA_sieve_def : A_sieve = (1 + α * (M : ℝ)) * (C * K_M0 + 6 * (k : ℝ)))
    (hA_other_def : A_other = 3 + 3 * (k : ℝ))
    (hA_tot_def : A_tot = (A_sieve + A_other) * (Nat.totient (smallMod k q0) : ℝ) * Real.exp 2 / c_main + 1)
    (hsmall_q0 : 4 * dk / (q0 : ℝ) + K_mert * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 10000)
    (hmert_qz : (∑ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, (rho k n p : ℝ) / ((p : ℝ) - 1)) ≤
      dk * Real.log (Real.log (z : ℝ) / Real.log (q0 : ℝ)) + K_mert * (q0 : ℝ) ^ (-(1 / 4 : ℝ)))
    (hn_le_X1k : n ≤ (X + 1) ^ k)
    (hasymp : 2 * A_tot * (Real.log (X : ℝ)) ^ (2 * k.divisors.card + 2) ≤ (X : ℝ) ^ η_err) :
    (1 + α * (M : ℝ)) * Dtot * E_unit +
      Real.sqrt (X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) +
      (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (z : ℝ) + (y : ℝ)) <
      c_main * ((X : ℝ) / (Nat.totient (smallMod k q0) : ℝ)) * sieveV k n q0 z := by
  set M0 : ℕ := smallMod k q0
  have hM0_pos : 0 < M0 := smallMod_pos k q0
  have hX2 : 2 ≤ X := by omega
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    exact le_of_lt ((Real.lt_log_iff_exp_lt (by linarith only [h3])).mpr (lt_of_lt_of_le exp_one_lt_three h3))
  have hDtot1 : 1 ≤ Dtot := by rw [hDtot_def]; exact Real.one_le_rpow hX1R (by norm_num)
  -- Lower bound `sieveV k n q0 z >= exp(-2) * (log X)^(-2 * k.divisors.card)`
  have hV_lo : Real.exp (-2) * ((Real.log (X : ℝ)) ^ (2 * k.divisors.card))⁻¹ ≤ sieveV k n q0 z := by
    have hV1 := sieveV_ge_exp_neg (by omega) hq0_2000 hqz hK_mert (hdk_eq ▸ hmert_qz)
    have hlogq0_ge1 : (1 : ℝ) ≤ Real.log (q0 : ℝ) := by
      have h3 : (3 : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast (show 3 ≤ q0 by omega)
      exact le_of_lt ((Real.lt_log_iff_exp_lt (by linarith only [h3])).mpr (lt_of_lt_of_le exp_one_lt_three h3))
    have hlogz_le : Real.log (z : ℝ) ≤ Real.log (X : ℝ) := by
      have hz_le_X : (z : ℝ) ≤ (X : ℝ) := by
        have h1 : (z : ℝ) ≤ (X : ℝ) ^ (1 / u0) := by rw [hz_def]; exact Nat.floor_le (by positivity)
        have hu0_ge1 : 1 ≤ u0 := by
          have hs : 3 ≤ sLo dk := by
            unfold sLo
            have hnn : 0 ≤ 2 * gammaLo dk / (1 - gammaLo dk) :=
              div_nonneg (mul_nonneg (by norm_num) (gammaLo_pos dk).le) (sub_pos.mpr (gammaLo_lt_one hdk_pos)).le
            linarith only [hnn]
          have h3 : (3 : ℝ) / (499 / 1000) ≤ sLo dk / (499 / 1000) := div_le_div_of_nonneg_right hs (by norm_num)
          linarith only [h3, hu0_lo]
        have h2 : 1 / u0 ≤ 1 := (div_le_one hu0_pos).mpr hu0_ge1
        exact h1.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1R h2)
      exact Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) hz_le_X
    have hdiv_le : Real.log (z : ℝ) / Real.log (q0 : ℝ) ≤ Real.log (X : ℝ) := by
      have h1 : Real.log (z : ℝ) / Real.log (q0 : ℝ) ≤ Real.log (z : ℝ) / 1 :=
        div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))) zero_lt_one hlogq0_ge1
      linarith only [h1, hlogz_le]
    have hloglog : Real.log (Real.log (z : ℝ) / Real.log (q0 : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
      Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (show 1 < z by omega))) (by linarith only [hlogq0_ge1])) hdiv_le
    have hK_tail : K_mert * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      have hnn : 0 ≤ 4 * dk / (q0 : ℝ) := by positivity
      linarith only [hsmall_q0, hnn]
    have hexp_le : (1001 / 1000 : ℝ) * ((k.divisors.card : ℝ) * Real.log (Real.log (z : ℝ) / Real.log (q0 : ℝ)) +
        K_mert * (q0 : ℝ) ^ (-(1 / 4 : ℝ))) ≤
        2 * (k.divisors.card : ℝ) * Real.log (Real.log (X : ℝ)) + 2 := by
      have hll_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlogX_ge1
      have hdk_pos' : (0 : ℝ) < (k.divisors.card : ℝ) := hdk_eq ▸ hdk_pos
      have hm := mul_le_mul_of_nonneg_left hloglog hdk_pos'.le
      have hdk_ll_nn : 0 ≤ (k.divisors.card : ℝ) * Real.log (Real.log (X : ℝ)) := mul_nonneg hdk_pos'.le hll_nn
      linarith only [hm, hdk_ll_nn, hK_tail]
    have h1 : Real.exp (-(2 * (k.divisors.card : ℝ) * Real.log (Real.log (X : ℝ)) + 2)) ≤ sieveV k n q0 z :=
      (Real.exp_le_exp.mpr (by linarith only [hexp_le])).trans hV1
    have h2 : Real.exp (-(2 * (k.divisors.card : ℝ) * Real.log (Real.log (X : ℝ)) + 2)) =
        Real.exp (-2) * ((Real.log (X : ℝ)) ^ (2 * k.divisors.card))⁻¹ := by
      rw [show -(2 * (k.divisors.card : ℝ) * Real.log (Real.log (X : ℝ)) + 2) =
              -2 + -((2 * k.divisors.card : ℕ) * Real.log (Real.log (X : ℝ))) by push_cast; ring,
          Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hlogX_pos]
    rwa [h2] at h1
  -- Upper bound all error terms by `(A_sieve + A_other) * X^(1 - η_err) * (log X)^2`
  have hE_unit_le : Dtot * E_unit ≤ (C * K_M0 + 6 * (k : ℝ)) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by
    have hlog_M0 : (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2 ≤ K_M0 * (Real.log (X : ℝ)) ^ 2 := by
      have hDt_le : Dtot ≤ (X : ℝ) := by
        rw [hDtot_def]
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num : (499 / 1000 : ℝ) ≤ 1)
      have hprod_le : 2 * (M0 : ℝ) * Dtot * (X : ℝ) ≤ (2 * (M0 : ℝ)) * ((X : ℝ) ^ (2 : ℕ)) := by
        have h1 := mul_le_mul_of_nonneg_left hDt_le (by positivity : (0 : ℝ) ≤ 2 * (M0 : ℝ))
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg X)
        have h3 : (2 * (M0 : ℝ) * (X : ℝ)) * (X : ℝ) = (2 * (M0 : ℝ)) * ((X : ℝ) ^ (2 : ℕ)) := by ring
        linarith only [h2, h3]
      have hlog_nn : 0 ≤ Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ)) := by
        have hM01 : (1 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hM0_pos
        have h1 := one_le_mul_of_one_le_of_one_le hM01 hDtot1
        have h2 := one_le_mul_of_one_le_of_one_le h1 hX1R
        exact Real.log_nonneg (by linarith only [h2])
      have h1 : Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ)) ≤ Real.log (2 * (M0 : ℝ)) + 2 * Real.log (X : ℝ) := by
        have hrhs : Real.log ((2 * (M0 : ℝ)) * ((X : ℝ) ^ (2 : ℕ))) = Real.log (2 * (M0 : ℝ)) + 2 * Real.log (X : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
        exact (Real.log_le_log (by positivity) hprod_le).trans_eq hrhs
      have h2 := pow_le_pow_left₀ hlog_nn h1 2
      have h3 : (Real.log (2 * (M0 : ℝ)) + 2 * Real.log (X : ℝ)) ^ 2 ≤
          2 * (Real.log (2 * (M0 : ℝ))) ^ 2 + 8 * (Real.log (X : ℝ)) ^ 2 := by
        nlinarith only [sq_nonneg (Real.log (2 * (M0 : ℝ)) - 2 * Real.log (X : ℝ))]
      have h1le : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge1]
      rw [hK_M0_def]
      nlinarith only [h2, h3, h1le, sq_nonneg (Real.log (2 * (M0 : ℝ)))]
    have hlogn_le : Real.log (n : ℝ) ≤ 2 * (k : ℝ) * Real.log (X : ℝ) := by
      have h1 : (n : ℝ) ≤ ((X + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast hn_le_X1k
      have h2 : Real.log (n : ℝ) ≤ (k : ℝ) * Real.log ((X + 1 : ℕ) : ℝ) := by
        have := Real.log_le_log (by exact_mod_cast hn1) h1
        rwa [Real.log_pow] at this
      have hX1_le : ((X + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
        have hX2R : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
        push_cast; nlinarith only [hX2R]
      have h3 : Real.log ((X + 1 : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
        have := Real.log_le_log (by positivity) hX1_le
        rwa [Real.log_pow] at this
      have hm := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
      linarith only [h2, hm]
    have hnatlog : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
      have hnl := natLog_two_le_two_log hX2
      push_cast; linarith only [hnl, hlogX_ge1]
    have hterm2 : ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ 6 * (k : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have h1 := mul_le_mul hnatlog hlogn_le (Real.log_nonneg (by exact_mod_cast hn1)) (by positivity)
      have hre : 3 * Real.log (X : ℝ) * (2 * (k : ℝ) * Real.log (X : ℝ)) = 6 * (k : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
      exact h1.trans_eq hre
    have hpow1 : Dtot * (Dtot ^ (1 / 2000 : ℝ) * Real.sqrt (X : ℝ)) ≤ (X : ℝ) ^ (1 - η_err) := by
      rw [Real.sqrt_eq_rpow, hDtot_def, ← Real.rpow_mul (Nat.cast_nonneg X),
          ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hX1R (by linarith only [hη_err_le1])
    have hpow2 : Dtot ≤ (X : ℝ) ^ (1 - η_err) := by
      rw [hDtot_def]
      exact Real.rpow_le_rpow_of_exponent_le hX1R (by linarith only [hη_err_le1])
    rw [hE_unit_def]
    have h1 : Dtot * (Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
        (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2) ≤
        C * K_M0 * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by
      have heq : Dtot * (Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
          (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2) =
          C * (Dtot * (Dtot ^ (1 / 2000 : ℝ) * Real.sqrt (X : ℝ))) *
            (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2 := by ring
      rw [heq]
      have hm1 := mul_le_mul_of_nonneg_left hpow1 hC.le
      have hm2 := mul_le_mul hm1 hlog_M0 (sq_nonneg _) (by positivity)
      have hre : C * (X : ℝ) ^ (1 - η_err) * (K_M0 * (Real.log (X : ℝ)) ^ 2) =
          C * K_M0 * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by ring
      exact hm2.trans_eq hre
    have h2 : Dtot * (((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
        6 * (k : ℝ) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by
      have hm := mul_le_mul hpow2 hterm2 (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1))) (by positivity)
      have hre : (X : ℝ) ^ (1 - η_err) * (6 * (k : ℝ) * (Real.log (X : ℝ)) ^ 2) =
          6 * (k : ℝ) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by ring
      exact hm.trans_eq hre
    rw [mul_add]
    have hre : C * K_M0 * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 +
        6 * (k : ℝ) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 =
        (C * K_M0 + 6 * (k : ℝ)) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by ring
    exact (add_le_add h1 h2).trans_eq hre
  have hother_le : Real.sqrt (X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) +
      (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (z : ℝ) + (y : ℝ)) ≤
      A_other * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by
    have hnatlog : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
      have hnl := natLog_two_le_two_log hX2
      push_cast; linarith only [hnl, hlogX_ge1]
    have hsqrt_le : Real.sqrt (X : ℝ) ≤ (X : ℝ) ^ (1 - η_err) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX1R (by linarith only [hη_err_le1])
    have h1 : Real.sqrt (X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) ≤
        3 * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by
      have hm1 := mul_le_mul hsqrt_le hnatlog (Nat.cast_nonneg _) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm1 hlogX_pos.le
      have hre : (X : ℝ) ^ (1 - η_err) * (3 * Real.log (X : ℝ)) * Real.log (X : ℝ) =
          3 * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by ring
      exact hm2.trans_eq hre
    have hz_ge : (X : ℝ) ^ (1 / u0) / 2 ≤ (z : ℝ) := by
      have hlt : (X : ℝ) ^ (1 / u0) < (z : ℝ) + 1 := by rw [hz_def]; exact Nat.lt_floor_add_one _
      have h4 : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz4
      linarith only [hlt, h4]
    have hXz_le : (X : ℝ) / (z : ℝ) ≤ 2 * (X : ℝ) ^ (1 - η_err) := by
      have h2 : (X : ℝ) / (z : ℝ) ≤ (X : ℝ) / ((X : ℝ) ^ (1 / u0) / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by positivity) hz_ge
      have heq : (X : ℝ) / ((X : ℝ) ^ (1 / u0) / 2) = 2 * (X : ℝ) ^ (1 - 1 / u0) := by
        have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
        rw [div_div_eq_mul_div, mul_comm (X : ℝ) 2, mul_div_assoc, Real.rpow_sub hXpos 1 (1 / u0), Real.rpow_one]
      rw [heq] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1R (by linarith only [hη_err_le2])) (by norm_num))
    have hy_le : (y : ℝ) ≤ (X : ℝ) ^ (1 - η_err) := by
      have h1 : (y : ℝ) ≤ (X : ℝ) ^ lam := by rw [hy_def]; exact Nat.floor_le (by positivity)
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX1R (by linarith only [hη_err_le3]))
    have h2 : (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (z : ℝ) + (y : ℝ)) ≤
        3 * (k : ℝ) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by
      have hsum_xy : (X : ℝ) / (z : ℝ) + (y : ℝ) ≤ 3 * (X : ℝ) ^ (1 - η_err) := by linarith only [hXz_le, hy_le]
      have hm1 := mul_le_mul_of_nonneg_left hsum_xy (by positivity : 0 ≤ (k : ℝ) * Real.log (X : ℝ))
      have hlog_sq : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge1]
      have hm2 := mul_le_mul_of_nonneg_right hlog_sq (by positivity : 0 ≤ 3 * (k : ℝ) * (X : ℝ) ^ (1 - η_err))
      have hre1 : (k : ℝ) * Real.log (X : ℝ) * (3 * (X : ℝ) ^ (1 - η_err)) =
          Real.log (X : ℝ) * (3 * (k : ℝ) * (X : ℝ) ^ (1 - η_err)) := by ring
      have hre2 : (Real.log (X : ℝ)) ^ 2 * (3 * (k : ℝ) * (X : ℝ) ^ (1 - η_err)) =
          3 * (k : ℝ) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by ring
      exact ((hm1.trans_eq hre1).trans hm2).trans_eq hre2
    rw [hA_other_def]
    have hre : 3 * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 +
        3 * (k : ℝ) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 =
        (3 + 3 * (k : ℝ)) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by ring
    exact (add_le_add h1 h2).trans_eq hre
  have hE_all : (1 + α * (M : ℝ)) * Dtot * E_unit +
      Real.sqrt (X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) +
      (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (z : ℝ) + (y : ℝ)) ≤
      (A_sieve + A_other) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hE_unit_le (by positivity : 0 ≤ 1 + α * (M : ℝ))
    have hre1 : (1 + α * (M : ℝ)) * Dtot * E_unit = (1 + α * (M : ℝ)) * (Dtot * E_unit) := by ring
    have hre2 : (1 + α * (M : ℝ)) * ((C * K_M0 + 6 * (k : ℝ)) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2) +
        A_other * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 =
        (A_sieve + A_other) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by
      rw [hA_sieve_def]; ring
    rw [add_assoc, hre1]
    exact (add_le_add hm hother_le).trans_eq hre2
  have hstrict : A_tot * (Real.log (X : ℝ)) ^ (2 * k.divisors.card + 2) < (X : ℝ) ^ η_err := by
    have hpos_lp : 0 < A_tot * (Real.log (X : ℝ)) ^ (2 * k.divisors.card + 2) := by positivity
    linarith only [hasymp, hpos_lp]
  have hphi_pos : (0 : ℝ) < (Nat.totient M0 : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM0_pos
  have hpow_pos : (0 : ℝ) < (Real.log (X : ℝ)) ^ (2 * k.divisors.card) := by positivity
  have hX_split : (X : ℝ) ^ (1 - η_err) * (X : ℝ) ^ η_err = (X : ℝ) := by
    rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
  have hmain_gt : (A_sieve + A_other) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 <
      c_main * ((X : ℝ) / (Nat.totient M0 : ℝ)) * (Real.exp (-2) * ((Real.log (X : ℝ)) ^ (2 * k.divisors.card))⁻¹) := by
    have hA_lt : (A_sieve + A_other) * (Nat.totient M0 : ℝ) * Real.exp 2 / c_main < A_tot := by
      rw [hA_tot_def]; linarith only []
    have h1 : ((A_sieve + A_other) * (Nat.totient M0 : ℝ) * Real.exp 2 / c_main) *
        (Real.log (X : ℝ)) ^ (2 * k.divisors.card + 2) < (X : ℝ) ^ η_err :=
      lt_trans (mul_lt_mul_of_pos_right hA_lt (by positivity)) hstrict
    have h2 := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (X : ℝ)) (1 - η_err))
    rw [hX_split] at h2
    have hfactor : (X : ℝ) ^ (1 - η_err) *
        (((A_sieve + A_other) * (Nat.totient M0 : ℝ) * Real.exp 2 / c_main) *
          (Real.log (X : ℝ)) ^ (2 * k.divisors.card + 2)) =
        ((A_sieve + A_other) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2) *
          ((Nat.totient M0 : ℝ) * Real.exp 2 * (Real.log (X : ℝ)) ^ (2 * k.divisors.card) / c_main) := by
      rw [pow_add]; ring
    rw [hfactor] at h2
    have hmult_pos : 0 < c_main / ((Nat.totient M0 : ℝ) * Real.exp 2 * (Real.log (X : ℝ)) ^ (2 * k.divisors.card)) := by
      positivity
    have h3 := mul_lt_mul_of_pos_right h2 hmult_pos
    have hlhs : ((A_sieve + A_other) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2) *
        ((Nat.totient M0 : ℝ) * Real.exp 2 * (Real.log (X : ℝ)) ^ (2 * k.divisors.card) / c_main) *
        (c_main / ((Nat.totient M0 : ℝ) * Real.exp 2 * (Real.log (X : ℝ)) ^ (2 * k.divisors.card))) =
        (A_sieve + A_other) * (X : ℝ) ^ (1 - η_err) * (Real.log (X : ℝ)) ^ 2 := by
      field_simp [hphi_pos.ne', (Real.exp_pos 2).ne', hpow_pos.ne', hc_main_pos.ne']
    have hrhs : (X : ℝ) * (c_main / ((Nat.totient M0 : ℝ) * Real.exp 2 * (Real.log (X : ℝ)) ^ (2 * k.divisors.card))) =
        c_main * ((X : ℝ) / (Nat.totient M0 : ℝ)) * (Real.exp (-2) * ((Real.log (X : ℝ)) ^ (2 * k.divisors.card))⁻¹) := by
      rw [Real.exp_neg]; field_simp [hphi_pos.ne', (Real.exp_pos 2).ne', hpow_pos.ne']
    rw [hlhs, hrhs] at h3
    exact h3
  have hV_mul := mul_le_mul_of_nonneg_left hV_lo (by positivity : 0 ≤ c_main * ((X : ℝ) / (Nat.totient M0 : ℝ)))
  exact (hE_all.trans_lt hmain_gt).trans_le hV_mul

private lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith only [h, hnn]

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → Finset β)
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion g, f x) ≤ ∑ a ∈ s, ∑ x ∈ g a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_nonneg hf).trans (add_le_add le_rfl ih)

private lemma richert_good_lower_bound {k M q0 n X z y : ℕ} {𝒜 : Finset ℕ}
    {lam B gap α c_main Dtot E_unit L : ℝ}
    (hk : 2 ≤ k) (hX2 : 2 ≤ X) (hq0_k1 : k + 1 ≤ q0) (hqz : q0 ≤ z) (hzy : z ≤ y)
    (hlam_pos : 0 < lam) (hB_nn : 0 ≤ B) (hgap_pos : 0 < gap)
    (hα_def : α = 1 / ((1059 / 1000 : ℝ) * B + gap / 2))
    (hc_main_def : c_main = (995 / 1000 : ℝ) * α * (3 * gap / 8))
    (hy_def : y = ⌊(X : ℝ) ^ lam⌋₊) (hL_def : L = lam * Real.log (X : ℝ))
    (hXk : ∀ j ≤ X, j ^ k < n)
    (h𝒜 : ∀ j ∈ 𝒜, j ∈ Finset.Icc 1 X ∧ Nat.Coprime j n)
    (hS_lo : (995 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient (smallMod k q0) : ℝ)) * sieveV k n q0 z -
        Dtot * E_unit ≤
      ∑ j ∈ 𝒜.filter (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k)),
        ArithmeticFunction.vonMangoldt j)
    (hS_hi : (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
        (1 - Real.log (q : ℝ) / L) *
          ∑ j ∈ (𝒜.filter (fun j => q ∣ (n - j ^ k))).filter
            (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k)),
            ArithmeticFunction.vonMangoldt j) ≤
        (995 / 1000 : ℝ) * ((1059 / 1000 : ℝ) * B + gap / 8) *
          ((X : ℝ) / (Nat.totient (smallMod k q0) : ℝ)) * sieveV k n q0 z +
        (M : ℝ) * Dtot * E_unit) :
    c_main * ((X : ℝ) / (Nat.totient (smallMod k q0) : ℝ)) * sieveV k n q0 z -
      ((1 + α * (M : ℝ)) * Dtot * E_unit +
        Real.sqrt (X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) +
        (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (z : ℝ) + (y : ℝ))) ≤
      ∑ j ∈ (𝒜.filter (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k))).filter
          (fun j => j.Prime ∧ ∀ q ∈ (Finset.Ioc z y).filter Nat.Prime, ¬ q * q ∣ (n - j ^ k)),
        ArithmeticFunction.vonMangoldt j *
          (1 - α * ∑ q ∈ (Finset.Ioc z y).filter (fun q => q.Prime ∧ q ∣ (n - j ^ k)),
            (1 - Real.log (q : ℝ) / L)) := by
  let 𝒜_z : Finset ℕ := 𝒜.filter (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k))
  let 𝒜_good : Finset ℕ := 𝒜_z.filter (fun j => j.Prime ∧ ∀ q ∈ (Finset.Ioc z y).filter Nat.Prime, ¬ q * q ∣ (n - j ^ k))
  let W (m : ℕ) : ℝ := 1 - α * ∑ q ∈ (Finset.Ioc z y).filter (fun q => q.Prime ∧ q ∣ m),
    (1 - Real.log (q : ℝ) / L)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hL_pos : 0 < L := by rw [hL_def]; exact mul_pos hlam_pos hlogX_pos
  have hα_pos : 0 < α := by rw [hα_def]; positivity
  have hrich_swap : (∑ j ∈ 𝒜_z, ArithmeticFunction.vonMangoldt j * W (n - j ^ k)) =
      (∑ j ∈ 𝒜_z, ArithmeticFunction.vonMangoldt j) -
      α * ∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
        (1 - Real.log (q : ℝ) / L) *
          ∑ j ∈ (𝒜.filter (fun j => q ∣ (n - j ^ k))).filter
            (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k)),
            ArithmeticFunction.vonMangoldt j := by
    have hrew : ∀ j ∈ 𝒜_z, ArithmeticFunction.vonMangoldt j * W (n - j ^ k) =
        ArithmeticFunction.vonMangoldt j -
        α * ∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
          if q ∣ (n - j ^ k) then ArithmeticFunction.vonMangoldt j * (1 - Real.log (q : ℝ) / L) else 0 := by
      intro j _
      dsimp only [W]
      have hfeq : (Finset.Ioc z y).filter (fun q => q.Prime ∧ q ∣ (n - j ^ k)) =
          ((Finset.Ioc z y).filter Nat.Prime).filter (fun q => q ∣ (n - j ^ k)) := by
        ext q; simp only [mem_filter, and_assoc]
      rw [hfeq, Finset.sum_filter, mul_sub, mul_one,
          show ArithmeticFunction.vonMangoldt j * (α * ∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
              if q ∣ n - j ^ k then 1 - Real.log (q : ℝ) / L else 0) =
            α * (ArithmeticFunction.vonMangoldt j * ∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
              if q ∣ n - j ^ k then 1 - Real.log (q : ℝ) / L else 0) by ring,
          Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfeq : 𝒜_z.filter (fun j => q ∣ (n - j ^ k)) =
        (𝒜.filter (fun j => q ∣ (n - j ^ k))).filter
          (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k)) := by
      ext j; simp only [𝒜_z, mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hfeq]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hgood_sub : 𝒜_good ⊆ 𝒜_z := Finset.filter_subset _ _
  have hW_le1 : ∀ j : ℕ, W (n - j ^ k) ≤ 1 := by
    intro j
    dsimp only [W]
    have hsum_nn : 0 ≤ ∑ q ∈ (Finset.Ioc z y).filter (fun q => q.Prime ∧ q ∣ (n - j ^ k)),
        (1 - Real.log (q : ℝ) / L) := by
      refine Finset.sum_nonneg fun q hq => ?_
      have hqp := (mem_filter.mp hq).2.1
      have hq_le : (q : ℝ) ≤ (X : ℝ) ^ lam :=
        (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hq).1).2 : (q : ℝ) ≤ (y : ℝ)).trans
          (by rw [hy_def]; exact Nat.floor_le (by positivity))
      have hlogq : Real.log (q : ℝ) ≤ L := by
        have h1 := Real.log_le_log (by exact_mod_cast hqp.pos) hq_le
        rw [Real.log_rpow (by positivity), ← hL_def] at h1
        exact h1
      exact sub_nonneg.mpr ((div_le_one hL_pos).mpr hlogq)
    have hmul_nn : 0 ≤ α * ∑ q ∈ (Finset.Ioc z y).filter (fun q => q.Prime ∧ q ∣ (n - j ^ k)),
        (1 - Real.log (q : ℝ) / L) := mul_nonneg hα_pos.le hsum_nn
    linarith only [hmul_nn]
  have hbad_bound : (∑ j ∈ 𝒜_z \ 𝒜_good, ArithmeticFunction.vonMangoldt j) ≤
      Real.sqrt (X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) +
      (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (z : ℝ) + (y : ℝ)) := by
    have hsub_u : 𝒜_z \ 𝒜_good ⊆
        (Finset.Icc 1 X).filter (fun j => ¬ j.Prime) ∪
        ((Finset.Ioc z y).filter Nat.Prime).biUnion (fun q => 𝒜.filter (fun j => q * q ∣ (n - j ^ k))) := by
      intro j hj
      obtain ⟨hjz, hjng⟩ := mem_sdiff.mp hj
      have hjA := (mem_filter.mp hjz).1
      have hjIcc := (h𝒜 j hjA).1
      by_cases hpr : j.Prime
      · have hex : ∃ q ∈ (Finset.Ioc z y).filter Nat.Prime, q * q ∣ (n - j ^ k) := by
          by_contra hall
          push Not at hall
          exact hjng (mem_filter.mpr ⟨hjz, hpr, hall⟩)
        obtain ⟨q, hq, hq2⟩ := hex
        exact mem_union_right _ (mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hjA, hq2⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hjIcc, hpr⟩)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => ArithmeticFunction.vonMangoldt j)
      hsub_u fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have h2 := sum_union_le_nonneg (s := (Finset.Icc 1 X).filter (fun j => ¬ j.Prime))
      (t := ((Finset.Ioc z y).filter Nat.Prime).biUnion (fun q => 𝒜.filter (fun j => q * q ∣ (n - j ^ k))))
      (f := fun j => ArithmeticFunction.vonMangoldt j) (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    have h3 := sum_biUnion_le_nonneg ((Finset.Ioc z y).filter Nat.Prime)
      (fun q => 𝒜.filter (fun j => q * q ∣ (n - j ^ k)))
      (f := fun j => ArithmeticFunction.vonMangoldt j) (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hnp := sum_vonMangoldt_nonprime_le hX2
    have hsq := sum_sq_dvd_mid_primes_le (𝒜 := 𝒜) (by omega) hX2 hq0_k1 hqz hzy hXk h𝒜
    exact h1.trans (h2.trans (add_le_add hnp (h3.trans hsq)))
  have hsplit : (∑ j ∈ 𝒜_z, ArithmeticFunction.vonMangoldt j * W (n - j ^ k)) =
      (∑ j ∈ 𝒜_good, ArithmeticFunction.vonMangoldt j * W (n - j ^ k)) +
      (∑ j ∈ 𝒜_z \ 𝒜_good, ArithmeticFunction.vonMangoldt j * W (n - j ^ k)) := by
    rw [add_comm, Finset.sum_sdiff hgood_sub]
  have hdiff_le : (∑ j ∈ 𝒜_z \ 𝒜_good, ArithmeticFunction.vonMangoldt j * W (n - j ^ k)) ≤
      ∑ j ∈ 𝒜_z \ 𝒜_good, ArithmeticFunction.vonMangoldt j := by
    refine Finset.sum_le_sum fun j _ => ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hW_le1 j) ArithmeticFunction.vonMangoldt_nonneg
  have hα_id : (995 / 1000 : ℝ) * (1 - α * ((1059 / 1000 : ℝ) * B + gap / 8)) = c_main := by
    have hden_pos : 0 < (1059 / 1000 : ℝ) * B + gap / 2 := by positivity
    rw [hc_main_def, hα_def]
    field_simp [hden_pos.ne']
    ring
  have hmul_hi := mul_le_mul_of_nonneg_left hS_hi hα_pos.le
  have hcomb : c_main * ((X : ℝ) / (Nat.totient (smallMod k q0) : ℝ)) * sieveV k n q0 z -
      (1 + α * (M : ℝ)) * Dtot * E_unit ≤
      ∑ j ∈ 𝒜_z, ArithmeticFunction.vonMangoldt j * W (n - j ^ k) := by
    rw [hrich_swap, ← hα_id]
    have hre : (995 / 1000 : ℝ) * (1 - α * ((1059 / 1000 : ℝ) * B + gap / 8)) *
        ((X : ℝ) / (Nat.totient (smallMod k q0) : ℝ)) * sieveV k n q0 z - (1 + α * (M : ℝ)) * Dtot * E_unit =
        ((995 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient (smallMod k q0) : ℝ)) * sieveV k n q0 z - Dtot * E_unit) -
        α * ((995 / 1000 : ℝ) * ((1059 / 1000 : ℝ) * B + gap / 8) *
          ((X : ℝ) / (Nat.totient (smallMod k q0) : ℝ)) * sieveV k n q0 z + (M : ℝ) * Dtot * E_unit) := by ring
    rw [hre]
    exact sub_le_sub hS_lo hmul_hi
  have hbad' : (∑ j ∈ 𝒜_z \ 𝒜_good, ArithmeticFunction.vonMangoldt j * W (n - j ^ k)) ≤
      Real.sqrt (X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) +
      (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (z : ℝ) + (y : ℝ)) :=
    hdiff_le.trans hbad_bound
  have hsub := sub_le_sub hcomb hbad'
  rw [hsplit, add_sub_cancel_right] at hsub
  have hre : c_main * ((X : ℝ) / (Nat.totient (smallMod k q0) : ℝ)) * sieveV k n q0 z -
      ((1 + α * (M : ℝ)) * Dtot * E_unit +
        Real.sqrt (X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) +
        (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (z : ℝ) + (y : ℝ))) =
      (c_main * ((X : ℝ) / (Nat.totient (smallMod k q0) : ℝ)) * sieveV k n q0 z -
        (1 + α * (M : ℝ)) * Dtot * E_unit) -
      (Real.sqrt (X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) +
        (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (z : ℝ) + (y : ℝ))) := by ring
  exact hre.symm ▸ hsub

/-- Main Richert-weighted Brun sieve reduction theorem:
Given `k >= 2`, `u0 > 0`, `lam ∈ (0, 499/1000)`, and a partition `1/u0 = t 0 < ... < t M = lam`
with `u0 > sLo(d(k)) / (499/1000)` and the Richert total strictly below `6 * k + 1`,
every sufficiently large `n` is `p^k + m` with `p.Prime` and `Omega(m) <= 6 * k`. -/
theorem richert_main_reduction (hGrh : GrhProgHyp) (k : ℕ) (hk : 2 ≤ k)
    (u0 lam : ℝ) (hu0_pos : 0 < u0) (hlam_pos : 0 < lam) (hlam_lt : lam < 499 / 1000)
    (M : ℕ) (hM : 1 ≤ M) (t : ℕ → ℝ)
    (ht0 : t 0 = 1 / u0) (htM : t M = lam)
    (ht_strict : ∀ i < M, t i < t (i + 1))
    (hu0_lo : sLo (k.divisors.card : ℝ) / (499 / 1000) < u0)
    (hbound : (smallLoss k : ℝ) +
      (1059 / 1000 : ℝ) *
        (∑ i ∈ Finset.range M,
          (max (1 : ℝ) (sHi (k.divisors.card : ℝ) / ((499 / 1000 - t (i + 1)) * u0))) ^ k.divisors.card *
            ((k.divisors.card : ℝ) * (Real.log (t (i + 1) / t i) - (t (i + 1) - t i) / lam))) +
      (k : ℝ) / lam < (6 * k : ℝ) + 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p m : ℕ, p.Prime ∧ (∑ q ∈ m.primeFactors, m.factorization q) ≤ 6 * k ∧
        n = p ^ k + m := by
  obtain ⟨K_mert, hK_mert, hmert_all⟩ := mertens_rho_upper hGrh k (by omega)
  obtain ⟨K_rich, hK_rich, hrich_all⟩ := mertens_rho_richert_upper hGrh k (by omega)
  obtain ⟨C, hC, hprog⟩ := hGrh
  set dk : ℝ := (k.divisors.card : ℝ)
  have hdk_pos : 0 < dk := by
    dsimp only [dk]
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  -- Monotonicity of `t i`: `0 < t i < t (i + 1) <= lam < 499 / 1000`
  have ht_mono : ∀ a b : ℕ, a ≤ b → b ≤ M → t a ≤ t b := by
    intro a b hab hbM
    induction b with
    | zero => exact le_of_eq (congrArg t (by omega))
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (ht_strict b (by omega)).le
  have ht_pos : ∀ i ≤ M, 0 < t i := fun i hi =>
    lt_of_lt_of_le (by rw [ht0]; positivity) (ht_mono 0 i (Nat.zero_le i) hi)
  have ht_le_lam : ∀ i ≤ M, t i ≤ lam := fun i hi => htM ▸ ht_mono i M hi le_rfl
  -- Define `vfac i`, `intg i`, `B`, `gap`, `α`
  let vfac (i : ℕ) : ℝ := max (1 : ℝ) (sHi dk / ((499 / 1000 - t (i + 1)) * u0))
  let intg (i : ℕ) : ℝ := dk * (Real.log (t (i + 1) / t i) - (t (i + 1) - t i) / lam)
  let B : ℝ := ∑ i ∈ Finset.range M, (vfac i) ^ k.divisors.card * intg i
  have hvfac_ge1 : ∀ i, 1 ≤ vfac i := fun i => le_max_left _ _
  have hintg_nn : ∀ i ∈ Finset.range M, 0 ≤ intg i := by
    intro i hi
    have hiM : i < M := mem_range.mp hi
    have hti : 0 < t i := ht_pos i (by omega)
    have hti1 : 0 < t (i + 1) := ht_pos (i + 1) (by omega)
    have hlt : t i < t (i + 1) := ht_strict i hiM
    have hle : t (i + 1) ≤ lam := ht_le_lam (i + 1) (by omega)
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hti1 hti)
    have heq : 1 - (t (i + 1) / t i)⁻¹ = (t (i + 1) - t i) / t (i + 1) := by
      field_simp [hti.ne', hti1.ne']
    have h2 : (t (i + 1) - t i) / lam ≤ (t (i + 1) - t i) / t (i + 1) :=
      div_le_div_of_nonneg_left (by linarith only [hlt]) hti1 hle
    exact mul_nonneg hdk_pos.le (by linarith only [h1, heq, h2])
  have hB_nn : 0 ≤ B :=
    Finset.sum_nonneg fun i hi => mul_nonneg (pow_nonneg (by linarith only [hvfac_ge1 i]) _) (hintg_nn i hi)
  set gap : ℝ := ((6 * k : ℝ) + 1) - ((smallLoss k : ℝ) + (1059 / 1000 : ℝ) * B + (k : ℝ) / lam)
  have hgap_pos : 0 < gap := by dsimp only [gap, B, vfac, intg, dk]; linarith only [hbound]
  set α : ℝ := 1 / ((1059 / 1000 : ℝ) * B + gap / 2)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  -- Choose fixed `q0` (independent of `n`)
  obtain ⟨Q_mert, hQ_mert⟩ := exists_nat_gt ((20000 * (4 * dk + K_mert)) ^ (4 : ℕ))
  set q0 : ℕ := max (max (max 4 (2000 * k + 2)) (k ^ 2000)) (max (k + 1) (Q_mert + 1))
  have hq0_4 : 4 ≤ q0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hq0_2000 : 2000 * k + 2 ≤ q0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hq0_pow : k ^ 2000 ≤ q0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hq0_k1 : k + 1 ≤ q0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hq0_Qmert : Q_mert + 1 ≤ q0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsmall_q0 : 4 * dk / (q0 : ℝ) + K_mert * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 10000 := by
    have hbase_pos : 0 < 20000 * (4 * dk + K_mert) := by positivity
    have hq0_gt : (20000 * (4 * dk + K_mert)) ^ (4 : ℕ) ≤ (q0 : ℝ) := by
      have h1 : (Q_mert : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast (show Q_mert ≤ q0 by omega)
      linarith only [hQ_mert, h1]
    have hq0_pos : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast (show 0 < q0 by omega)
    have hq0_root : 20000 * (4 * dk + K_mert) ≤ (q0 : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hq0_gt (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le] at h1
      simpa only [show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] using h1
    have hq0_neg : (q0 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / (20000 * (4 * dk + K_mert)) := by
      rw [Real.rpow_neg hq0_pos.le, ← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hbase_pos hq0_root
    have hq0_inv : 1 / (q0 : ℝ) ≤ (q0 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hq0_1 : (1 : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast (show 1 ≤ q0 by omega)
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hq0_1 (by norm_num)
    have h1 : 4 * dk / (q0 : ℝ) + K_mert * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        (4 * dk + K_mert) * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hq0_inv (by positivity : (0 : ℝ) ≤ 4 * dk)
      have : 4 * dk / (q0 : ℝ) = 4 * dk * (1 / (q0 : ℝ)) := by ring
      linarith only [hm, this]
    have h2 : (4 * dk + K_mert) * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        (4 * dk + K_mert) * (1 / (20000 * (4 * dk + K_mert))) :=
      mul_le_mul_of_nonneg_left hq0_neg (by positivity)
    have h3 : (4 * dk + K_mert) * (1 / (20000 * (4 * dk + K_mert))) = 1 / 20000 := by
      field_simp [(by positivity : 4 * dk + K_mert ≠ 0)]
    linarith only [h1, h2, h3]
  set M0 : ℕ := smallMod k q0
  have hM0_pos : 0 < M0 := smallMod_pos k q0
  -- Per-interval asymptotic thresholds for `i < M`
  let eOf (i : ℕ) : ℝ := min (1 / u0) ((499 / 1000 - t (i + 1)) / sHi dk)
  have heOf_pos : ∀ i < M, 0 < eOf i := by
    intro i hi
    have h1 : 0 < 499 / 1000 - t (i + 1) := by linarith only [hlam_lt, ht_le_lam (i + 1) (by omega)]
    exact lt_min (by positivity) (div_pos h1 (sHi_pos hdk_pos))
  have heOf_ratio : ∀ i < M, (1 / u0) / eOf i = vfac i := by
    intro i hi
    have h1 : 0 < 499 / 1000 - t (i + 1) := by linarith only [hlam_lt, ht_le_lam (i + 1) (by omega)]
    have hs : 0 < sHi dk := sHi_pos hdk_pos
    dsimp only [eOf, vfac]
    rcases le_total (1 / u0) ((499 / 1000 - t (i + 1)) / sHi dk) with hle | hge
    · rw [min_eq_left hle, div_self (by positivity)]
      have hle2 : sHi dk / ((499 / 1000 - t (i + 1)) * u0) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hmul := (div_le_div_iff₀ hu0_pos hs).mp hle
        linarith only [hmul]
      exact (max_eq_left hle2).symm
    · rw [min_eq_right hge]
      have hge2 : 1 ≤ sHi dk / ((499 / 1000 - t (i + 1)) * u0) := by
        rw [one_le_div (by positivity)]
        have hmul := (div_le_div_iff₀ hs hu0_pos).mp hge
        linarith only [hmul]
      rw [max_eq_right hge2]
      field_simp [hu0_pos.ne', h1.ne', hs.ne']
  -- Per-interval allowed Mertens slack `δ_i`
  let Vmax : ℝ := ∑ i ∈ Finset.range M, (vfac i) ^ k.divisors.card
  have hVmax_pos : 0 < Vmax := by
    have h0 : 0 ∈ Finset.range M := mem_range.mpr (by omega)
    have h1 : (1 : ℝ) ≤ (vfac 0) ^ k.divisors.card := one_le_pow₀ (hvfac_ge1 0)
    have h2 : (vfac 0) ^ k.divisors.card ≤ Vmax := by
      dsimp only [Vmax]
      exact Finset.single_le_sum (f := fun i => (vfac i) ^ k.divisors.card)
        (fun i _ => pow_nonneg (by linarith only [hvfac_ge1 i]) _) h0
    linarith only [h1, h2]
  set δ0 : ℝ := ((995 / 1000 : ℝ) * (gap / 8)) / ((1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * Vmax)
  have hδ0_pos : 0 < δ0 := by dsimp only [δ0]; positivity
  -- For each `i < M`, obtain `Xi` via `exists_interval_threshold`
  have hex_Xi : ∀ i ∈ Finset.range M, ∃ Xi : ℕ, 3 ≤ Xi ∧ ∀ X : ℕ, Xi ≤ X →
      let z := ⌊(X : ℝ) ^ (1 / u0)⌋₊
      let wi := ⌊(X : ℝ) ^ (eOf i)⌋₊
      let ai := ⌊(X : ℝ) ^ (t i)⌋₊
      let bi := ⌊(X : ℝ) ^ (t (i + 1))⌋₊
      q0 ≤ wi ∧ wi ≤ z ∧ z ≤ ai ∧ ai ≤ bi ∧
      (∀ n : ℕ, sieveV k n q0 wi / sieveV k n q0 z ≤ (2001 / 2000 : ℝ) * (vfac i) ^ k.divisors.card) ∧
      (∀ n : ℕ,
        (∑ q ∈ (Finset.Ioc ai bi).filter Nat.Prime,
          (1 - Real.log (q : ℝ) / (lam * Real.log (X : ℝ))) * ((rho k n q : ℝ) / ((q : ℝ) - 1))) ≤
          intg i + δ0) := by
    intro i hi
    have hiM : i < M := mem_range.mp hi
    exact exists_interval_threshold hk hq0_4 hq0_2000 hK_mert hK_rich hu0_pos hlam_pos
      (heOf_pos i hiM) (min_le_left _ _) (ht_pos i (by omega))
      (ht0 ▸ ht_mono 0 i (Nat.zero_le i) (by omega)) (ht_strict i hiM)
      (ht_le_lam (i + 1) (by omega)) (hvfac_ge1 i) (heOf_ratio i hiM) rfl hδ0_pos
      hmert_all hrich_all
  choose Xi hXi3 hXi_spec using hex_Xi
  -- Combine all per-interval thresholds into `X_int`
  let X_int : ℕ := (Finset.range M).attach.sup (fun i => Xi i.val i.property)
  have hX_int_ge : ∀ i (hi : i ∈ Finset.range M), Xi i hi ≤ X_int := fun i hi =>
    Finset.le_sup (f := fun j : {x // x ∈ Finset.range M} => Xi j.val j.property) (Finset.mem_attach _ ⟨i, hi⟩)
  -- Threshold for `k * log (X + 1) / (lam * log X) < k / lam + gap / 4`
  -- Since `log (X + 1) - log X <= 1 / X`, we need `(k / lam) / (X * log X) < gap / 4`, i.e., `X > 4 * k / (lam * gap) + 3`
  obtain ⟨X_log1, hX_log1⟩ := exists_nat_gt (4 * (k : ℝ) / (lam * gap) + 3)
  -- Threshold for `q0 <= z` and `z >= (1/2) * X^(1/u0)`
  obtain ⟨X_z, _, hX_z⟩ := exists_floor_rpow_ge (1 / u0) (by positivity) (max q0 4)
  -- Threshold for main term `c_main * Y * sieveV > E_tot`!
  set c_main : ℝ := (995 / 1000 : ℝ) * α * (3 * gap / 8)
  have hc_main_pos : 0 < c_main := by dsimp only [c_main]; positivity
  -- Lower bound on `c_main * Y * sieveV k n q0 z` for large `X`:
  -- `sieveV >= exp(-2 * dk * log (log X) - 2) = exp(-2) * (log X)^(-2 * dk)`
  -- and `Y = X / φ(M0)`.
  -- Upper bound on all errors: `E_tot <= A_err * X^(1 - η_err) * (log X)^2`!
  set η_err : ℝ := min (1 / 4000 : ℝ) (min (1 / u0) (499 / 1000 - lam))
  have hη_err_pos : 0 < η_err := by
    have h1 : 0 < 499 / 1000 - lam := by linarith only [hlam_lt]
    exact lt_min (by norm_num) (lt_min (by positivity) h1)
  have hη_err_le1 : η_err ≤ 1 / 4000 := min_le_left _ _
  have hη_err_le2 : η_err ≤ 1 / u0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_err_le3 : η_err ≤ 499 / 1000 - lam := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Compute explicit polynomial constant `A_err` covering ALL 4 error terms!
  set K_M0 : ℝ := 2 * (Real.log (2 * (M0 : ℝ))) ^ 2 + 8
  set A_sieve : ℝ := (1 + α * (M : ℝ)) * (C * K_M0 + 6 * (k : ℝ))
  set A_other : ℝ := 3 + 3 * (k : ℝ)
  set A_tot : ℝ := (A_sieve + A_other) * (Nat.totient M0 : ℝ) * Real.exp 2 / c_main + 1
  have hA_tot_pos : 0 < A_tot := by
    have : 0 < (Nat.totient M0 : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM0_pos
    dsimp only [A_tot, A_sieve, A_other, K_M0]; positivity
  -- Need `A_tot * (log X) ^ (2 * k.divisors.card + 2) < X ^ η_err` (strict!)
  obtain ⟨X_asymp, hX_asymp3, hX_asymp⟩ :=
    exists_log_pow_le_rpow η_err (2 * A_tot) hη_err_pos (by positivity) (2 * k.divisors.card + 2)
  -- Final `X0` combining all thresholds
  set X0 : ℕ := max (max (max X_int X_log1) (max X_z X_asymp)) (max (q0 + 4) 100)
  -- Set `N := (X0 + 1) ^ k + 1`
  refine ⟨(X0 + 1) ^ k + 1, fun n hn => ?_⟩
  set X : ℕ := ⌊((n : ℝ) - 1) ^ (1 / (k : ℝ))⌋₊
  have hn1 : 1 ≤ n := by have := Nat.one_le_pow k (X0 + 1) (by omega); omega
  have hX_ge_X0 : X0 ≤ X := by
    have h1 : (((X0 + 1 : ℕ) : ℝ) ^ k) ≤ (n : ℝ) - 1 := by
      have hnat : (X0 + 1) ^ k ≤ n - 1 := by omega
      have hR : (((X0 + 1) ^ k : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hn1, Nat.cast_pow] at hR; simpa using hR
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := by
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp [hk0]
    rw [hmul, Real.rpow_one] at h2
    have hfl : X0 + 1 ≤ X := Nat.le_floor h2
    omega
  have hX_ge100 : 100 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX_ge_X0
  have hX2 : 2 ≤ X := by omega
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith only [hn1R]
  have hXk : ∀ j ≤ X, j ^ k < n := by
    intro j hj
    have hjR : (j : ℝ) ≤ ((n : ℝ) - 1) ^ (1 / (k : ℝ)) :=
      (by exact_mod_cast hj : (j : ℝ) ≤ (X : ℝ)).trans (Nat.floor_le (Real.rpow_nonneg hn1_nn _))
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg j) hjR (by positivity : (0 : ℝ) ≤ (k : ℝ))
    rw [← Real.rpow_mul hn1_nn] at hpow
    have hmul : (1 / (k : ℝ)) * (k : ℝ) = 1 := by
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp [hk0]
    rw [hmul, Real.rpow_one, Real.rpow_natCast] at hpow
    have hlt : ((j ^ k : ℕ) : ℝ) < (n : ℝ) := by rw [Nat.cast_pow]; linarith only [hpow]
    exact_mod_cast hlt
  have hn_le_X1k : n ≤ (X + 1) ^ k := by
    have hlt : ((n : ℝ) - 1) ^ (1 / (k : ℝ)) < ((X + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (((n : ℝ) - 1) ^ (1 / (k : ℝ)))
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hn1_nn _) hlt (by positivity : (0 : ℝ) < (k : ℝ))
    rw [← Real.rpow_mul hn1_nn] at hpow
    have hmul : (1 / (k : ℝ)) * (k : ℝ) = 1 := by
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp [hk0]
    rw [hmul, Real.rpow_one, Real.rpow_natCast] at hpow
    have hltN : (n : ℝ) - 1 < (((X + 1) ^ k : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact hpow
    have : n - 1 < (X + 1) ^ k := by
      have : ((n - 1 : ℕ) : ℝ) < (((X + 1) ^ k : ℕ) : ℝ) := by rw [Nat.cast_sub hn1]; simpa using hltN
      exact_mod_cast this
    omega
  -- Obtain small-prime good residue `a0` coprime to `M0`
  obtain ⟨a0, ha0, hgood_res⟩ := exists_good_residue k q0 n hk hq0_k1
  -- Define `z`, `y`, `L`, `𝒜`, `𝒜_z`, `𝒜_good`, and Richert weight `W`
  set z : ℕ := ⌊(X : ℝ) ^ (1 / u0)⌋₊
  set y : ℕ := ⌊(X : ℝ) ^ lam⌋₊
  set L : ℝ := lam * Real.log (X : ℝ)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 3 ≤ X by omega)
    exact le_of_lt ((Real.lt_log_iff_exp_lt (by linarith only [h3])).mpr (lt_of_lt_of_le exp_one_lt_three h3))
  have hL_pos : 0 < L := mul_pos hlam_pos hlogX_pos
  have hqz : q0 ≤ z := le_trans (le_max_left _ _)
    (hX_z X (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hX_ge_X0)))
  have hz4 : 4 ≤ z := le_trans (le_max_right _ _)
    (hX_z X (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hX_ge_X0)))
  have hzy : z ≤ y := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1R
    (by rw [← ht0, ← htM]; exact ht_mono 0 M (Nat.zero_le M) le_rfl))
  let 𝒜 : Finset ℕ := (Finset.Icc 1 X).filter (fun j => j % M0 = a0 % M0 ∧ Nat.Coprime j n)
  let 𝒜_z : Finset ℕ := 𝒜.filter (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k))
  let 𝒜_good : Finset ℕ := 𝒜_z.filter (fun j => j.Prime ∧ ∀ q ∈ (Finset.Ioc z y).filter Nat.Prime, ¬ q * q ∣ (n - j ^ k))
  let W (m : ℕ) : ℝ := 1 - α * ∑ q ∈ (Finset.Ioc z y).filter (fun q => q.Prime ∧ q ∣ m),
    (1 - Real.log (q : ℝ) / L)
  -- Step A: Lower bound `S(𝒜, z)` via `brun_lower_sieve_bound`
  set Dtot : ℝ := (X : ℝ) ^ (499 / 1000 : ℝ)
  have hDtot1 : 1 ≤ Dtot := Real.one_le_rpow hX1R (by norm_num)
  have hDmax_lo : (z : ℝ) ^ (sLo dk) ≤ Dtot := by
    have hz_le : (z : ℝ) ≤ (X : ℝ) ^ (1 / u0) := Nat.floor_le (by positivity)
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg z) hz_le (sLo_pos hdk_pos).le
    rw [← Real.rpow_mul (Nat.cast_nonneg X)] at h1
    have hexp : 1 / u0 * sLo dk ≤ 499 / 1000 := by
      have hmul := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 499 / 1000)).mp hu0_lo
      rw [one_div_mul_eq_div, div_le_iff₀ hu0_pos]
      linarith only [hmul]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX1R hexp)
  have hS_lo := brun_lower_sieve_bound hC hK_mert hprog hk hX2 hn1 hq0_4 hq0_2000 hq0_pow hqz hDtot1
    hDmax_lo hsmall_q0 (hmert_all n) hXk ha0
  dsimp only at hS_lo
  -- Step B: Upper bound Richert prime sum by partitioning `Ioc z y` over `i ∈ range M`
  let E_unit : ℝ := Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
    (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2 +
    ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)
  have hδV : (1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * δ0 *
      (∑ i ∈ Finset.range M, (vfac i) ^ k.divisors.card) = (995 / 1000 : ℝ) * (gap / 8) := by
    dsimp only [δ0]; change (1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) *
      (((995 / 1000 : ℝ) * (gap / 8)) / ((1053 / 1000 : ℝ) * (2001 / 2000 : ℝ) * Vmax)) * Vmax = _
    field_simp [hVmax_pos.ne']
  have hS_hi : (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
      (1 - Real.log (q : ℝ) / L) *
        ∑ j ∈ (𝒜.filter (fun j => q ∣ (n - j ^ k))).filter
          (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k)),
          ArithmeticFunction.vonMangoldt j) ≤
      (995 / 1000 : ℝ) * ((1059 / 1000 : ℝ) * B + gap / 8) *
        ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z +
      (M : ℝ) * Dtot * E_unit := by
    refine richert_upper_sum_bound hk hM hX2 hn1 hq0_4 hq0_2000 hq0_pow hC hK_mert rfl hdk_pos
      hu0_pos hlam_pos hlam_lt ht0 htM ht_mono ht_le_lam (fun _ => rfl) hintg_nn rfl hB_nn
      hδ0_pos hδV rfl rfl rfl rfl rfl hprog hsmall_q0 (hmert_all n) hXk ha0 fun i hi => ?_
    have hXi_le : Xi i hi ≤ X :=
      le_trans (hX_int_ge i hi)
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hX_ge_X0))
    have hsp := hXi_spec i hi X hXi_le
    dsimp only at hsp
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1 n, hsp.2.2.2.2.2 n⟩
  -- Step C: Relate `∑_{j ∈ 𝒜_good} Λ(j) * W(n - j^k)` to `S(𝒜, z)`, Richert sum, non-primes, and `q^2 ∣ m`
  have hgood_ge : c_main * ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z -
      ((1 + α * (M : ℝ)) * Dtot * E_unit +
        Real.sqrt (X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) +
        (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (z : ℝ) + (y : ℝ))) ≤
      ∑ j ∈ 𝒜_good, ArithmeticFunction.vonMangoldt j * W (n - j ^ k) :=
    richert_good_lower_bound (𝒜 := 𝒜) hk hX2 hq0_k1 hqz hzy hlam_pos hB_nn hgap_pos rfl rfl rfl rfl hXk
      (fun j hj => ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2.2⟩) hS_lo hS_hi
  -- Step D: Show the LHS of `hgood_ge` is STRICTLY POSITIVE using `X >= X_asymp`!
  have hmain_pos : 0 < ∑ j ∈ 𝒜_good, ArithmeticFunction.vonMangoldt j * W (n - j ^ k) := by
    have hasymp := hX_asymp X (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hX_ge_X0))
    have herr_lt := richert_error_lt_main hk (by omega : 3 ≤ X) hn1 hq0_4 hq0_2000 hqz hz4 hC hK_mert
      rfl hdk_pos hu0_pos hu0_lo hlam_lt hα_pos hc_main_pos hη_err_le1 hη_err_le2 hη_err_le3 hA_tot_pos
      rfl rfl rfl rfl rfl rfl rfl rfl hsmall_q0 (hmert_all n q0 z (by omega) hqz) hn_le_X1k hasymp
    exact lt_of_lt_of_le (sub_pos.mpr herr_lt) hgood_ge
  -- Step E: Extract `j ∈ 𝒜_good` with `W (n - j^k) > 0`, yielding `p = j` and `m = n - j^k`!
  have hex_j : ∃ j ∈ 𝒜_good, 0 < ArithmeticFunction.vonMangoldt j * W (n - j ^ k) := by
    by_contra hall
    push Not at hall
    have hle : ∑ j ∈ 𝒜_good, ArithmeticFunction.vonMangoldt j * W (n - j ^ k) ≤ 0 :=
      Finset.sum_nonpos hall
    exact not_le_of_gt hmain_pos hle
  obtain ⟨j, hj_good, hj_pos⟩ := hex_j
  have hj_z : j ∈ 𝒜_z := (mem_filter.mp hj_good).1
  have hj_pr : j.Prime := (mem_filter.mp hj_good).2.1
  have hj_nosq : ∀ q ∈ (Finset.Ioc z y).filter Nat.Prime, ¬ q * q ∣ (n - j ^ k) := (mem_filter.mp hj_good).2.2
  have hj_A : j ∈ 𝒜 := (mem_filter.mp hj_z).1
  have hj_nomid : ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k) := (mem_filter.mp hj_z).2
  have hj_Icc : j ∈ Finset.Icc 1 X := (mem_filter.mp hj_A).1
  have hj_mod : j % M0 = a0 % M0 := (mem_filter.mp hj_A).2.1
  have hj_lt : j ^ k < n := hXk j (mem_Icc.mp hj_Icc).2
  have hW_pos : 0 < W (n - j ^ k) := by
    by_contra hW0
    push Not at hW0
    have hle := mul_nonpos_of_nonneg_of_nonpos (ArithmeticFunction.vonMangoldt_nonneg (n := j)) hW0
    exact not_le_of_gt hj_pos hle
  have hyL : L < Real.log ((y + 1 : ℕ) : ℝ) := by
    have h1 : (X : ℝ) ^ lam < ((y + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((X : ℝ) ^ lam)
    have h2 := Real.log_lt_log (by positivity) h1
    rwa [Real.log_rpow (by positivity)] at h2
  have homega := omega_lt_of_richert_pos (by omega : 1 ≤ n - j ^ k) hqz hzy hα_pos hL_pos hyL
    (hgood_res j hj_mod hj_lt) hj_nomid hj_nosq hW_pos
  -- Bound `Real.log (n - j^k) / L < k / lam + gap / 4`
  have hlogm_L : Real.log ((n - j ^ k : ℕ) : ℝ) / L < (k : ℝ) / lam + gap / 4 := by
    have hm_le : ((n - j ^ k : ℕ) : ℝ) ≤ ((X + 1 : ℕ) : ℝ) ^ k := by
      have : n - j ^ k ≤ (X + 1) ^ k := (Nat.sub_le n (j ^ k)).trans hn_le_X1k
      exact_mod_cast this
    have hlogm : Real.log ((n - j ^ k : ℕ) : ℝ) ≤ (k : ℝ) * Real.log ((X + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast (show 0 < n - j ^ k by omega)) hm_le
      rwa [Real.log_pow] at h1
    have hlogX1 : Real.log ((X + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) + 1 / (X : ℝ) := by
      have h1 : Real.log (((X + 1 : ℕ) : ℝ) / (X : ℝ)) ≤ ((X + 1 : ℕ) : ℝ) / (X : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h1
      have h2 : ((X + 1 : ℕ) : ℝ) / (X : ℝ) - 1 = 1 / (X : ℝ) := by
        push_cast; field_simp [(by positivity : (X : ℝ) ≠ 0)]; ring
      linarith only [h1, h2]
    have h1 : Real.log ((n - j ^ k : ℕ) : ℝ) / L ≤ (k : ℝ) / lam + (k : ℝ) / (lam * (X : ℝ) * Real.log (X : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_right (hlogm.trans (mul_le_mul_of_nonneg_left hlogX1 (Nat.cast_nonneg k))) hL_pos.le
      have heq : (k : ℝ) * (Real.log (X : ℝ) + 1 / (X : ℝ)) / L =
          (k : ℝ) / lam + (k : ℝ) / (lam * (X : ℝ) * Real.log (X : ℝ)) := by
        dsimp only [L]; field_simp [hlam_pos.ne', hlogX_pos.ne', (by positivity : (X : ℝ) ≠ 0)]
      exact hdiv.trans_eq heq
    have h2 : (k : ℝ) / (lam * (X : ℝ) * Real.log (X : ℝ)) < gap / 4 := by
      have hX_gt : 4 * (k : ℝ) / (lam * gap) < (X : ℝ) := by
        have hle : (X_log1 : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hX_ge_X0)
        linarith only [hX_log1, hle]
      have h1' : 4 * (k : ℝ) < (X : ℝ) * (lam * gap) := (div_lt_iff₀ (by positivity)).mp hX_gt
      have h2' : 4 * (k : ℝ) < (lam * (X : ℝ) * Real.log (X : ℝ)) * gap := by
        have hle1 : (X : ℝ) * lam * gap ≤ (X : ℝ) * lam * gap * Real.log (X : ℝ) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hlogX_ge1 (by positivity : 0 ≤ (X : ℝ) * lam * gap)
        have hre1 : (X : ℝ) * (lam * gap) = (X : ℝ) * lam * gap := by ring
        have hre2 : (X : ℝ) * lam * gap * Real.log (X : ℝ) = (lam * (X : ℝ) * Real.log (X : ℝ)) * gap := by ring
        linarith only [h1', hle1, hre1, hre2]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hre : (k : ℝ) * 4 = 4 * (k : ℝ) := by ring
      have hre2 : gap * (lam * (X : ℝ) * Real.log (X : ℝ)) = (lam * (X : ℝ) * Real.log (X : ℝ)) * gap := by ring
      linarith only [h2', hre, hre2]
    linarith only [h1, h2]
  have h1a : 1 / α = (1059 / 1000 : ℝ) * B + gap / 2 := by
    dsimp only [α]; rw [one_div_one_div]
  have hgap_def : gap = ((6 * k : ℝ) + 1) - ((smallLoss k : ℝ) + (1059 / 1000 : ℝ) * B + (k : ℝ) / lam) := rfl
  have homega_lt : ((∑ q ∈ (n - j ^ k).primeFactors, (n - j ^ k).factorization q : ℕ) : ℝ) <
      ((6 * k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [homega, h1a, hlogm_L, hgap_def, hgap_pos]
  have homega_le : (∑ q ∈ (n - j ^ k).primeFactors, (n - j ^ k).factorization q) ≤ 6 * k := by
    have hltN : (∑ q ∈ (n - j ^ k).primeFactors, (n - j ^ k).factorization q) < 6 * k + 1 := by
      exact_mod_cast homega_lt
    omega
  exact ⟨j, n - j ^ k, hj_pr, homega_le, (Nat.add_sub_of_le hj_lt.le).symm⟩

end R32JT
