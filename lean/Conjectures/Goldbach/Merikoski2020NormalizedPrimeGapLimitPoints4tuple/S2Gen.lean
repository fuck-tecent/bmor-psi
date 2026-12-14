import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.Q2GenDiag

open Finset BigOperators

namespace Merikoski4

/-!
General-modulus `S2_lower_bound_gen`, `TupleBox` cardinality and `lambdaOfY` magnitude bounds,
and the unified pair congruence GRH engine `wij_sum_vonMangoldt_mod_approx`.
-/

/-- Sub-exponential bound on `(TupleBox K R (Wz zStar Wbad)).card` when `K ≤ zStar ^ (1/10)`. -/
lemma card_TupleBox_Wz_le {K R zStar Wbad : ℕ}
    (hWb : 1 ≤ Wbad) (hz : 2 ≤ zStar) (hR : 1 ≤ R) (hK : 1 ≤ K)
    (hKz : (K : ℝ) ≤ (zStar : ℝ) ^ ((1 : ℝ) / 10)) :
    ((TZPS.TupleBox K R (Wz zStar Wbad)).card : ℝ) ≤ (R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 10) := by
  classical
  set W := Wz zStar Wbad
  set Pset := (Finset.Icc 1 R).filter (fun P => Squarefree P ∧ Nat.Coprime P W)
  have hmap : ∀ d ∈ TZPS.TupleBox K R W, (∏ i : Fin K, d i) ∈ Pset := fun d hd => by
    have hd' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hd).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Finset.prod_pos fun i _ => (hd' i).1),
      (Finset.mem_filter.mp hd).2.2⟩, (Finset.mem_filter.mp hd).2.1, Nat.Coprime.prod_left fun i _ => (hd' i).2.2.2⟩
  have hfiber : ∀ P ∈ Pset,
      (((TZPS.TupleBox K R W).filter (fun d => (∏ i : Fin K, d i) = P)).card : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 10) := fun P hP => by
    obtain ⟨hPI, hPsq, hPcop⟩ := Finset.mem_filter.mp hP
    have hP_pos : 0 < P := (Finset.mem_Icc.mp hPI).1
    have hP_le : P ≤ R := (Finset.mem_Icc.mp hPI).2
    -- Each prime `p ∈ P.primeFactors` divides a unique coordinate `d i`; inject fiber into `P.primeFactors → Fin K`
    let idxOf : (Fin K → ℕ) → (P.primeFactors → Fin K) := fun d p =>
      if h : ∃ i : Fin K, p.1 ∣ d i then Classical.choose h else ⟨0, hK⟩
    have hinj : Set.InjOn idxOf (((TZPS.TupleBox K R W).filter (fun d => (∏ i : Fin K, d i) = P)) : Set (Fin K → ℕ)) := by
      intro d1 hd1 d2 hd2 heq
      obtain ⟨hd1_tb, hP1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd1)
      obtain ⟨hd2_tb, hP2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd2)
      have hd1' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hd1_tb).1
      have hd2' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hd2_tb).1
      have hp1_cop := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp hd1_tb).2.1
      have hp2_cop := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp hd2_tb).2.1
      have hiff : ∀ d ∈ TZPS.TupleBox K R W, (∏ i : Fin K, d i) = P →
          ∀ (p : P.primeFactors) (i : Fin K), p.1 ∣ d i ↔ idxOf d p = i := fun d hd hPd p i => by
        have hpp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
        have hp_dvd_P : p.1 ∣ ∏ j : Fin K, d j := hPd.symm ▸ Nat.dvd_of_mem_primeFactors p.2
        obtain ⟨j0, _, hpj0⟩ := (TZPS.prime_dvd_finset_prod_iff hpp Finset.univ d).mp hp_dvd_P
        have hex : ∃ j : Fin K, p.1 ∣ d j := ⟨j0, hpj0⟩
        have hch : p.1 ∣ d (Classical.choose hex) := Classical.choose_spec hex
        have hidx_eq : idxOf d p = Classical.choose hex := by dsimp only [idxOf]; rw [dif_pos hex]
        have hpcop := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp hd).2.1
        rw [hidx_eq]
        constructor
        · intro hpi; by_contra hne
          exact hpp.not_dvd_one ((hpcop _ _ hne).gcd_eq_one ▸ Nat.dvd_gcd hch hpi)
        · rintro rfl; exact hch
      funext i
      rw [← Nat.prod_primeFactors_of_squarefree (hd1' i).2.2.1, ← Nat.prod_primeFactors_of_squarefree (hd2' i).2.2.1]
      congr 1; ext p
      simp only [Nat.mem_primeFactors, ne_eq, (hd1' i).2.2.1.ne_zero, not_false_eq_true, and_true, (hd2' i).2.2.1.ne_zero]
      constructor
      · rintro ⟨hpp, hpd⟩
        have hpP : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hP1 ▸ hpd.trans (Finset.dvd_prod_of_mem d1 (Finset.mem_univ i)), hP_pos.ne'⟩
        have h1 := (hiff d1 hd1_tb hP1 ⟨p, hpP⟩ i).mp hpd
        rw [congrFun heq ⟨p, hpP⟩] at h1
        exact ⟨hpp, (hiff d2 hd2_tb hP2 ⟨p, hpP⟩ i).mpr h1⟩
      · rintro ⟨hpp, hpd⟩
        have hpP : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hP2 ▸ hpd.trans (Finset.dvd_prod_of_mem d2 (Finset.mem_univ i)), hP_pos.ne'⟩
        have h2 := (hiff d2 hd2_tb hP2 ⟨p, hpP⟩ i).mp hpd
        rw [← congrFun heq ⟨p, hpP⟩] at h2
        exact ⟨hpp, (hiff d1 hd1_tb hP1 ⟨p, hpP⟩ i).mpr h2⟩
    have hcard_le : ((TZPS.TupleBox K R W).filter (fun d => (∏ i : Fin K, d i) = P)).card ≤ K ^ P.primeFactors.card := by
      have h1 : (((TZPS.TupleBox K R W).filter (fun d => (∏ i : Fin K, d i) = P)).image idxOf).card ≤
          (Finset.univ : Finset (P.primeFactors → Fin K)).card := Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h1
      exact h1
    have hpow_le : zStar ^ P.primeFactors.card ≤ P := by
      calc zStar ^ P.primeFactors.card = ∏ _p ∈ P.primeFactors, zStar := by simp
        _ ≤ ∏ p ∈ P.primeFactors, p := Finset.prod_le_prod fun p hp => (prime_gt_zStar_of_coprime_Wz hWb hPcop hp).le
        _ = P := Nat.prod_primeFactors_of_squarefree hPsq
    have hpowR : (zStar : ℝ) ^ P.primeFactors.card ≤ (R : ℝ) := by exact_mod_cast hpow_le.trans hP_le
    have h1 : (((TZPS.TupleBox K R W).filter (fun d => (∏ i : Fin K, d i) = P)).card : ℝ) ≤ (K : ℝ) ^ P.primeFactors.card := by
      exact_mod_cast hcard_le
    have h2 : (K : ℝ) ^ P.primeFactors.card ≤ ((zStar : ℝ) ^ ((1 : ℝ) / 10)) ^ P.primeFactors.card :=
      pow_le_pow_left₀ (Nat.cast_nonneg K) hKz _
    have h3 : ((zStar : ℝ) ^ ((1 : ℝ) / 10)) ^ P.primeFactors.card = ((zStar : ℝ) ^ P.primeFactors.card) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg zStar), mul_comm,
          Real.rpow_mul (Nat.cast_nonneg zStar), Real.rpow_natCast]
    exact h1.trans (h2.trans (h3.trans_le (Real.rpow_le_rpow (by positivity) hpowR (by norm_num))))
  have hpart : (TZPS.TupleBox K R W).card =
      ∑ P ∈ Pset, ((TZPS.TupleBox K R W).filter (fun d => (∏ i : Fin K, d i) = P)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
  rw [hpart, Nat.cast_sum]
  calc (∑ P ∈ Pset, (((TZPS.TupleBox K R W).filter (fun d => (∏ i : Fin K, d i) = P)).card : ℝ))
      ≤ ∑ _P ∈ Pset, (R : ℝ) ^ ((1 : ℝ) / 10) := Finset.sum_le_sum hfiber
    _ = (Pset.card : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 10) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 10) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg R) _)
        have hcle : Pset.card ≤ (Finset.Icc 1 R).card := Finset.card_le_card (Finset.filter_subset _ _)
        rw [Nat.card_Icc] at hcle
        have : Pset.card ≤ R := by omega
        exact_mod_cast this

private lemma harmonic_Icc_le (R : ℕ) (hR : 1 ≤ R) :
    (∑ x ∈ Finset.Icc 1 R, (1 : ℝ) / (x : ℝ)) ≤ Real.log (R : ℝ) + 1 := by
  induction R with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp
    · have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hih := ih hn
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
        rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
        have hrew : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by linarith)]; ring
        linarith
      linarith

/-- Magnitude bound `|lambdaOfY K R (Wz zStar Wbad) y d| ≤ 2 * (2 * log R + 2)^K` when `0 ≤ y ≤ 1`. -/
lemma lambdaOfY_abs_le_Wz {K R zStar Wbad : ℕ}
    (hWb : 1 ≤ Wbad) (hR : 1 ≤ R) (hz : 4 ≤ zStar)
    (hzR : (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (zStar : ℝ))
    (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y r = 0)
    (hy_b : ∀ r, 0 ≤ y r ∧ y r ≤ 1)
    {d : Fin K → ℕ} (hd : d ∈ TZPS.TupleBox K R (Wz zStar Wbad)) :
    |TZPS.lambdaOfY K R (Wz zStar Wbad) y d| ≤ 2 * (2 * Real.log (R : ℝ) + 2) ^ K := by
  set W := Wz zStar Wbad
  have hd_sq := (Finset.mem_filter.mp hd).1
  have hd' := TZPS.mem_SqfTupleBox_iff.mp hd_sq
  unfold TZPS.lambdaOfY
  rw [if_pos hd_sq, abs_mul, Finset.abs_prod]
  have hpref : (∏ i : Fin K, |(ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ)|) = ∏ i : Fin K, (d i : ℝ) :=
    Finset.prod_congr rfl fun i _ => by
      have hmu1 : |(ArithmeticFunction.moebius (d i) : ℝ)| = 1 := by
        rcases sq_eq_one_iff.mp (TZPS.moebius_sq_of_squarefree (hd' i).2.2.1) with h | h <;> simp [h]
      rw [abs_mul, hmu1, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hpref]
  have hsum_nn : 0 ≤ ∑ r ∈ (TZPS.SqfTupleBox K R W).filter (fun r => ∀ i, d i ∣ r i), y r / (∏ i : Fin K, ((r i).totient : ℝ)) :=
    Finset.sum_nonneg fun r _ => div_nonneg (hy_b r).1 (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  rw [abs_of_nonneg hsum_nn]
  -- Map `r ↦ (fun i => r i / d i)` injectively into `SqfTupleBox K R W`
  let divD : (Fin K → ℕ) → (Fin K → ℕ) := fun r i => r i / d i
  have hsub_img : ((TZPS.SqfTupleBox K R W).filter (fun r => ∀ i, d i ∣ r i)).image divD ⊆ TZPS.SqfTupleBox K R W := by
    intro c hc; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hr_sq, hdr⟩ := Finset.mem_filter.mp hr
    have hr' := TZPS.mem_SqfTupleBox_iff.mp hr_sq
    refine TZPS.mem_SqfTupleBox_iff.mpr fun i => ?_
    have hdvd : r i / d i ∣ r i := ⟨d i, by rw [mul_comm, Nat.mul_div_cancel' (hdr i)]⟩
    exact ⟨Nat.div_pos (Nat.le_of_dvd (hr' i).1 (hdr i)) (hd' i).1, (Nat.div_le_self _ _).trans (hr' i).2.1,
      TZPS.squarefree_of_dvd (hr' i).2.2.1 hdvd, (hr' i).2.2.2.coprime_dvd_left hdvd⟩
  have hinj : Set.InjOn divD (((TZPS.SqfTupleBox K R W).filter (fun r => ∀ i, d i ∣ r i)) : Set (Fin K → ℕ)) := by
    intro r1 hr1 r2 hr2 heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr2)).2
    funext i; have hq : r1 i / d i = r2 i / d i := congrFun heq i
    rw [← Nat.mul_div_cancel' (h1 i), ← Nat.mul_div_cancel' (h2 i), hq]
  have hpt : ∀ r ∈ (TZPS.SqfTupleBox K R W).filter (fun r => ∀ i, d i ∣ r i),
      y r / (∏ i : Fin K, ((r i).totient : ℝ)) ≤
        (1 / (∏ i : Fin K, ((d i).totient : ℝ))) * (∏ i : Fin K, (1 : ℝ) / ((divD r i).totient : ℝ)) := fun r hr => by
    obtain ⟨hr_sq, hdr⟩ := Finset.mem_filter.mp hr
    have hr' := TZPS.mem_SqfTupleBox_iff.mp hr_sq
    have htot_r : (∏ i : Fin K, ((r i).totient : ℝ)) =
        (∏ i : Fin K, ((d i).totient : ℝ)) * (∏ i : Fin K, ((divD r i).totient : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcop := TZPS.coprime_div_of_squarefree (hr' i).2.2.1 (hdr i)
      conv_lhs => rw [← Nat.mul_div_cancel' (hdr i)]
      exact_mod_cast Nat.totient_mul hcop
    rw [htot_r, Finset.prod_div_distrib, Finset.prod_const_one, one_div_mul_one_div]
    exact div_le_div_of_nonneg_right (hy_b r).2
      (mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
  have hsum1 : (∑ r ∈ (TZPS.SqfTupleBox K R W).filter (fun r => ∀ i, d i ∣ r i), y r / (∏ i : Fin K, ((r i).totient : ℝ))) ≤
      (1 / (∏ i : Fin K, ((d i).totient : ℝ))) *
        ∑ c ∈ TZPS.SqfTupleBox K R W, ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) := by
    have h1 := (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub_img
      (f := fun c => ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ)) fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    rw [Finset.sum_image hinj] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  -- Bound `(∏ d i) / (∏ φ(d i)) ≤ 2`
  have hd_ratio : (∏ i : Fin K, (d i : ℝ)) / (∏ i : Fin K, ((d i).totient : ℝ)) ≤ 2 := by
    have hsqD : Squarefree (∏ i : Fin K, d i) := (Finset.mem_filter.mp hd).2.1
    have hD_le : (∏ i : Fin K, d i) ≤ R := (Finset.mem_filter.mp hd).2.2
    have hdp := TZPS.pairwise_coprime_of_squarefree_prod hsqD
    have hD_cop : Nat.Coprime (∏ i : Fin K, d i) W := Nat.Coprime.prod_left fun i _ => (hd' i).2.2.2
    have hD_cast : (∏ i : Fin K, (d i : ℝ)) = ((∏ i : Fin K, d i : ℕ) : ℝ) := by rw [Nat.cast_prod]
    have hD_tot : (∏ i : Fin K, ((d i).totient : ℝ)) = ((∏ i : Fin K, d i).totient : ℝ) := by
      rw [finset_totient_prod_of_pairwise_coprime _ _ (fun a _ b _ hne => hdp a b hne), Nat.cast_prod]
    rw [hD_cast, hD_tot]
    set D := ∏ i : Fin K, d i
    have hD_eq : (D : ℝ) = ∏ p ∈ D.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsqD]
    have hD_tot_eq : (D.totient : ℝ) = ∏ p ∈ D.primeFactors, ((p : ℝ) - 1) := by
      rw [TZPS.totient_eq_prod_primeFactors hsqD hsqD.ne_zero, Nat.cast_prod]
      exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    have hD_tot2_eq : (TZPS.totient2 D : ℝ) = ∏ p ∈ D.primeFactors, ((p : ℝ) - 2) := by
      unfold TZPS.totient2; rw [Nat.cast_prod]
      exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).two_le, Nat.cast_two]
    have hle_t2 : (D : ℝ) / (D.totient : ℝ) ≤ (D.totient : ℝ) / (TZPS.totient2 D : ℝ) := by
      rw [hD_eq, hD_tot_eq, hD_tot2_eq, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
      refine TZPS.prod_le_prod_nonneg (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
      have hpgt : zStar < p := prime_gt_zStar_of_coprime_Wz hWb hD_cop hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h1 := totient_div_totient2_le_of_zStar hsqD hz (fun p hp => prime_gt_zStar_of_coprime_Wz hWb hD_cop hp)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Finset.prod_pos fun i _ => (hd' i).1
    have hlog_le : Real.log (D : ℝ) ≤ Real.log (R : ℝ) := Real.log_le_log hD_pos (by exact_mod_cast hD_le)
    have hz_pos : (0 : ℝ) < (zStar : ℝ) := by exact_mod_cast (show 0 < zStar by omega)
    have harg : 4 * Real.log (D : ℝ) / (zStar : ℝ) ≤ 1 / 2 := by
      have h2 : 4 * Real.log (D : ℝ) / (zStar : ℝ) ≤ 4 * Real.log (R : ℝ) / (zStar : ℝ) := div_le_div_of_nonneg_right (by linarith) hz_pos.le
      have h3 : 4 * Real.log (R : ℝ) / (zStar : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hz_pos (by norm_num)]; linarith
      exact h2.trans h3
    have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
      have heinv : 1 / 2 ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by rw [← Real.exp_neg]; linarith
      have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos (1 / 2 : ℝ)).le
      rw [mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at hm; linarith
    exact hle_t2.trans (h1.trans ((Real.exp_le_exp.mpr harg).trans hexp2))
  -- Bound `∑_{c ∈ SqfTupleBox} 1 / ∏ φ(c i) ≤ (2 * log R + 2)^K`
  have hC_sum : (∑ c ∈ TZPS.SqfTupleBox K R W, ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ)) ≤ (2 * Real.log (R : ℝ) + 2) ^ K := by
    rw [TZPS.SqfTupleBox, ← Finset.prod_univ_sum (t := fun _ : Fin K => TZPS.CoordSqf R W)
      (f := fun (_ : Fin K) (x : ℕ) => (1 : ℝ) / (x.totient : ℝ))]
    have hcoord : (∑ x ∈ TZPS.CoordSqf R W, (1 : ℝ) / (x.totient : ℝ)) ≤ 2 * Real.log (R : ℝ) + 2 := by
      have hpt_x : ∀ x ∈ TZPS.CoordSqf R W, (1 : ℝ) / (x.totient : ℝ) ≤ 2 * ((1 : ℝ) / (x : ℝ)) := fun x hx => by
        obtain ⟨hx1, hxR, hsqx, hcopx⟩ := TZPS.mem_CoordSqf_iff.mp hx
        have htot_eq : (x.totient : ℝ) = ∏ p ∈ x.primeFactors, ((p : ℝ) - 1) := by
          rw [TZPS.totient_eq_prod_primeFactors hsqx hsqx.ne_zero, Nat.cast_prod]
          exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
        have hx_eq : (x : ℝ) = ∏ p ∈ x.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsqx]
        have hxt2_eq : (TZPS.totient2 x : ℝ) = ∏ p ∈ x.primeFactors, ((p : ℝ) - 2) := by
          unfold TZPS.totient2; rw [Nat.cast_prod]
          exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).two_le, Nat.cast_two]
        have hratio : (x : ℝ) / (x.totient : ℝ) ≤ 2 := by
          have hle_t2 : (x : ℝ) / (x.totient : ℝ) ≤ (x.totient : ℝ) / (TZPS.totient2 x : ℝ) := by
            rw [hx_eq, htot_eq, hxt2_eq, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
            refine TZPS.prod_le_prod_nonneg (fun p hp => by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
            have hpgt : zStar < p := prime_gt_zStar_of_coprime_Wz hWb hcopx hp
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
          have h1 := totient_div_totient2_le_of_zStar hsqx hz (fun p hp => prime_gt_zStar_of_coprime_Wz hWb hcopx hp)
          have hlog_le : Real.log (x : ℝ) ≤ Real.log (R : ℝ) := Real.log_le_log (by exact_mod_cast hx1) (by exact_mod_cast hxR)
          have hz_pos : (0 : ℝ) < (zStar : ℝ) := by exact_mod_cast (show 0 < zStar by omega)
          have harg : 4 * Real.log (x : ℝ) / (zStar : ℝ) ≤ 1 / 2 := by
            have h2 : 4 * Real.log (x : ℝ) / (zStar : ℝ) ≤ 4 * Real.log (R : ℝ) / (zStar : ℝ) := div_le_div_of_nonneg_right (by linarith) hz_pos.le
            have h3 : 4 * Real.log (R : ℝ) / (zStar : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hz_pos (by norm_num)]; linarith
            exact h2.trans h3
          have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
            have heinv : 1 / 2 ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by rw [← Real.exp_neg]; linarith
            have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos (1 / 2 : ℝ)).le
            rw [mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at hm; linarith
          exact hle_t2.trans (h1.trans ((Real.exp_le_exp.mpr harg).trans hexp2))
        have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
        have hphi_pos : (0 : ℝ) < (x.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hx1
        rw [mul_one_div, div_le_div_iff₀ hphi_pos hx_pos, one_mul]
        exact (div_le_iff₀ hphi_pos).mp hratio
      have hsub_Icc : TZPS.CoordSqf R W ⊆ Finset.Icc 1 R := fun x hx => by
        obtain ⟨h1, h2, _, _⟩ := TZPS.mem_CoordSqf_iff.mp hx; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      calc (∑ x ∈ TZPS.CoordSqf R W, (1 : ℝ) / (x.totient : ℝ))
          ≤ ∑ x ∈ TZPS.CoordSqf R W, 2 * ((1 : ℝ) / (x : ℝ)) := Finset.sum_le_sum hpt_x
        _ = 2 * ∑ x ∈ TZPS.CoordSqf R W, (1 : ℝ) / (x : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ x ∈ Finset.Icc 1 R, (1 : ℝ) / (x : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ => by positivity) (by norm_num)
        _ ≤ 2 * (Real.log (R : ℝ) + 1) := mul_le_mul_of_nonneg_left (harmonic_Icc_le R hR) (by norm_num)
        _ = 2 * Real.log (R : ℝ) + 2 := by ring
    calc (∏ _i : Fin K, ∑ x ∈ TZPS.CoordSqf R W, (1 : ℝ) / (x.totient : ℝ))
        ≤ ∏ _i : Fin K, (2 * Real.log (R : ℝ) + 2) :=
          TZPS.prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun _ _ => hcoord
      _ = (2 * Real.log (R : ℝ) + 2) ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmul1 := mul_le_mul_of_nonneg_left hsum1
    (Finset.prod_nonneg (s := (Finset.univ : Finset (Fin K))) fun i _ => Nat.cast_nonneg (α := ℝ) (d i))
  have hre : (∏ i : Fin K, (d i : ℝ)) * ((1 / (∏ i : Fin K, ((d i).totient : ℝ))) *
        ∑ c ∈ TZPS.SqfTupleBox K R W, ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ)) =
      ((∏ i : Fin K, (d i : ℝ)) / (∏ i : Fin K, ((d i).totient : ℝ))) *
        ∑ c ∈ TZPS.SqfTupleBox K R W, ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) := by ring
  rw [hre] at hmul1
  exact hmul1.trans (mul_le_mul hd_ratio hC_sum (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (by norm_num))

/-- Pairwise coprimality of divisors of distinct shifted coordinates outside `W'`. -/
lemma coprime_of_dvd_shifted_of_diff {K W' : ℕ} {h : Fin K → ℕ}
    (hdiff : ∀ u v : Fin K, u ≠ v → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h u : ℤ) - (h v : ℤ)) → p ∣ W')
    {n a b : ℕ} {u v : Fin K} (hne : u ≠ v)
    (ha : a ∣ n + h u) (hb : b ∣ n + h v) (haW : Nat.Coprime a W') :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h1
  set p := (Nat.gcd a b).minFac
  have hpp : p.Prime := Nat.minFac_prime h1
  have hpa : p ∣ a := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hpb : p ∣ b := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hpu : (p : ℤ) ∣ ((n + h u : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (hpa.trans ha)
  have hpv : (p : ℤ) ∣ ((n + h v : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (hpb.trans hb)
  have hsub : (p : ℤ) ∣ (h u : ℤ) - (h v : ℤ) := by
    have h := dvd_sub hpu hpv
    simpa [Nat.cast_add, add_sub_add_left_eq_sub] using h
  have hp_abs : p ∣ Int.natAbs ((h u : ℤ) - (h v : ℤ)) := Int.natCast_dvd.mp hsub
  exact hpp.not_dvd_one (haW.gcd_eq_one ▸ Nat.dvd_gcd hpa (hdiff u v hne p hpp hp_abs))

/-- General-modulus `S2^(m)` lower bound (`W' ∣ Wz zStar Wbad`) with `(1 - 10⁻⁷)` precision. -/
lemma S2_lower_bound_gen {K R zStar Wbad W' X v0 : ℕ} {h : Fin K → ℕ}
    (hWb : 1 ≤ Wbad) (hR : 1 ≤ R) (hRX : R < X) (hX3 : 3 ≤ X) (hhX : ∀ i : Fin K, h i ≤ X)
    (hz : 10 ^ 10 * (K * K + 1) ≤ zStar)
    (hzR : (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (zStar : ℝ))
    (hW'_pos : 1 ≤ W') (hW'_dvd : W' ∣ Wz zStar Wbad)
    (hdiff : ∀ u v : Fin K, u ≠ v → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h u : ℤ) - (h v : ℤ)) → p ∣ W')
    (m : Fin K) (hv0_cop : Nat.Coprime (v0 + h m) W')
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ d ∈ TZPS.TupleBox K R (Wz zStar Wbad), |TZPS.lambdaOfY K R (Wz zStar Wbad) y d| ≤ B) :
    (1 - 1 / (10 ^ 7 : ℝ)) * ((X : ℝ) / (W'.totient : ℝ)) * TZPS.D2_diag R (Wz zStar Wbad) m y -
      ((TZPS.TupleBox K R (Wz zStar Wbad)).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
          4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) ≤
      Real.log (3 * (X : ℝ)) *
        ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => (n + h m).Prime),
          (∑ d ∈ TZPS.SqfTupleBox K R (Wz zStar Wbad),
            if ∀ i : Fin K, d i ∣ n + h i then TZPS.lambdaOfY K R (Wz zStar Wbad) y d else 0) ^ 2 := by
  set W := Wz zStar Wbad
  set lam := TZPS.lambdaOfY K R W y
  let wm : ℕ → ℝ := fun n =>
    (∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => d m = 1), if ∀ i : Fin K, d i ∣ n + h i then lam d else 0) ^ 2
  have hwm_nn : ∀ n, 0 ≤ wm n := fun _ => sq_nonneg _
  have hwm_bd : ∀ n, wm n ≤ ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 := fun n => by
    dsimp only [wm]
    have h1 : |∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => d m = 1), if ∀ i : Fin K, d i ∣ n + h i then lam d else 0| ≤
        ((TZPS.TupleBox K R W).card : ℝ) * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _d ∈ (TZPS.TupleBox K R W).filter (fun d => d m = 1), B := Finset.sum_le_sum fun d hd => by
              split_ifs; exact hB d (Finset.mem_filter.mp hd).1; simp [hB_nn]
        _ = (((TZPS.TupleBox K R W).filter (fun d => d m = 1)).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((TZPS.TupleBox K R W).card : ℝ) * B :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hB_nn
    have hsq := sq_le_sq.mpr (h1.trans_eq (abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hB_nn)).symm)
    rwa [mul_pow] at hsq
  -- Step 1: GRH approximation for `∑ Λ(n + h m) * wm n`
  have hgrh_approx : |(∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W'),
        ArithmeticFunction.vonMangoldt (n + h m) * wm n) -
        ((X : ℝ) / (W'.totient : ℝ)) * TZPS.Q2 R W m lam| ≤
      ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by
    set Dm := (TZPS.TupleBox K R W).filter (fun d => d m = 1)
    have hexp : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W'),
          ArithmeticFunction.vonMangoldt (n + h m) * wm n) =
        ∑ d ∈ Dm, ∑ e ∈ Dm, lam d * lam e *
          ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i),
            ArithmeticFunction.vonMangoldt (n + h m) := by
      have hpt : ∀ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W'),
          ArithmeticFunction.vonMangoldt (n + h m) * wm n =
          ∑ d ∈ Dm, ∑ e ∈ Dm, if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i then
            lam d * lam e * ArithmeticFunction.vonMangoldt (n + h m) else 0 := fun n _ => by
        dsimp only [wm]; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        have hiff : ((∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i :=
          ⟨fun ⟨h1, h2⟩ i => Nat.lcm_dvd (h1 i) (h2 i),
           fun h => ⟨fun i => (Nat.dvd_lcm_left _ _).trans (h i), fun i => (Nat.dvd_lcm_right _ _).trans (h i)⟩⟩
        by_cases hd : ∀ i, d i ∣ n + h i <;> by_cases he : ∀ i, e i ∣ n + h i
        · rw [if_pos hd, if_pos he, if_pos (hiff.mp ⟨hd, he⟩)]; ring
        · rw [if_pos hd, if_neg he, if_neg (fun h => he (hiff.mpr h).2)]; ring
        · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h).1)]; ring
        · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h).1)]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp only [Finset.mem_filter]; tauto
    rw [hexp]; unfold TZPS.Q2
    have hsub_eq : (∑ d ∈ Dm, ∑ e ∈ Dm, lam d * lam e *
          ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i),
            ArithmeticFunction.vonMangoldt (n + h m)) -
        ((X : ℝ) / (W'.totient : ℝ)) * (∑ d ∈ Dm, ∑ e ∈ Dm,
          if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0) =
        ∑ d ∈ Dm, ∑ e ∈ Dm, (lam d * lam e *
          (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i),
            ArithmeticFunction.vonMangoldt (n + h m)) -
          (X : ℝ) / (W'.totient : ℝ) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    change |(_ : ℝ) - ((X : ℝ) / (W'.totient : ℝ)) * _| ≤ _
    rw [hsub_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ d ∈ Dm, ∀ e ∈ Dm,
        |lam d * lam e * (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧
            ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i), ArithmeticFunction.vonMangoldt (n + h m)) -
          (X : ℝ) / (W'.totient : ℝ) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0)| ≤
        B ^ 2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := fun d hd e he => by
      obtain ⟨hd_tb, hdm⟩ := Finset.mem_filter.mp hd
      obtain ⟨he_tb, hem⟩ := Finset.mem_filter.mp he
      have hd' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hd_tb).1
      have he' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp he_tb).1
      have hlam_bd : |lam d * lam e| ≤ B ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul (hB d hd_tb) (hB e he_tb) (abs_nonneg _) hB_nn
      split_ifs with hcop
      · have hdp := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp hd_tb).2.1
        have hep := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp he_tb).2.1
        have hL_pos : ∀ i, 1 ≤ Nat.lcm (d i) (e i) := fun i => Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd' i).2.2.1.ne_zero (he' i).2.2.1.ne_zero)
        have hL_copW' : ∀ i, Nat.Coprime (Nat.lcm (d i) (e i)) W' := fun i =>
          (((hd' i).2.2.2.coprime_dvd_right hW'_dvd).mul_left ((he' i).2.2.2.coprime_dvd_right hW'_dvd)).coprime_dvd_left
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        have hL_pair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (Nat.lcm (d u) (e u)) (Nat.lcm (d v) (e v)) := fun u v hne =>
          (((hdp u v hne).mul_right (hcop u v hne)).mul_left ((hcop v u hne.symm).symm.mul_right (hep u v hne))).coprime_dvd_left
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) |>.coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        obtain ⟨a, ha_lt, ha⟩ := TZPS.crt_shifted_system hW'_pos v0 h (fun i => Nat.lcm (d i) (e i)) hL_pos hL_copW' hL_pair
        set Q := W' * ∏ i : Fin K, Nat.lcm (d i) (e i)
        have hQ_pos : 1 ≤ Q := Nat.mul_pos hW'_pos (Finset.prod_pos fun i _ => hL_pos i)
        have ha_spec := (ha a).mpr (Nat.mod_eq_of_lt ha_lt)
        have ha_cop : Nat.Coprime (a + h m) Q := by
          refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun i _ => ?_)
          · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod, ha_spec.1, ← Nat.add_mod, ← Nat.gcd_rec, Nat.gcd_comm]
            exact hv0_cop.gcd_eq_one
          · by_cases him : i = m
            · subst him; simp [hdm, hem]
            · exact (coprime_of_dvd_shifted_of_diff hdiff him (ha_spec.2 i) (dvd_refl _) (hL_copW' i)).symm
        have hfeq : (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i) =
            (Finset.Icc X (2 * X)).filter (fun n => n % Q = a) := by ext n; simp only [Finset.mem_filter, ha n]
        rw [hfeq]
        have hgrh_Q := TZPS.sum_vonMangoldt_Icc_mod_approx hC_grh hgrh hQ_pos ha_lt ha_cop hX3 (hhX m)
        have hQ_tot : (Q.totient : ℝ) = (W'.totient : ℝ) * ∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ) := by
          have hcop_W : Nat.Coprime W' (∏ i : Fin K, Nat.lcm (d i) (e i)) := Nat.Coprime.prod_right fun i _ => (hL_copW' i).symm
          dsimp only [Q]
          rw [Nat.totient_mul hcop_W, finset_totient_prod_of_pairwise_coprime _ _ (fun u _ v _ hne => hL_pair u v hne)]
          push_cast; rfl
        have hQ_le : Q ≤ W' * R ^ 2 := by
          dsimp only [Q]; refine Nat.mul_le_mul_left W' ?_
          have h1 : (∏ i : Fin K, Nat.lcm (d i) (e i)) ≤ ∏ i : Fin K, (d i * e i) :=
            Finset.prod_le_prod fun i _ => Nat.le_of_dvd (Nat.mul_pos (hd' i).1 (he' i).1) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          rw [Finset.prod_mul_distrib] at h1; rw [sq]
          exact h1.trans (Nat.mul_le_mul (Finset.mem_filter.mp hd_tb).2.2 (Finset.mem_filter.mp he_tb).2.2)
        have hlog_Q : Real.log (6 * (Q : ℝ) * (X : ℝ)) ≤ Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) := by
          refine Real.log_le_log (by positivity) ?_
          have hQR : (Q : ℝ) ≤ (W' : ℝ) * (R : ℝ) ^ 2 := by exact_mod_cast hQ_le
          nlinarith [Nat.cast_nonneg (α := ℝ) X]
        have hlog_Q_nn : 0 ≤ Real.log (6 * (Q : ℝ) * (X : ℝ)) :=
          Real.log_nonneg (by have h1Q : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
                              have h1X : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
                              nlinarith)
        have herr_le : 1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (Q : ℝ) * (X : ℝ))) ^ 2 ≤
            1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 := by
          have hsq := pow_le_pow_left₀ hlog_Q_nn hlog_Q 2
          linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * C_grh * Real.sqrt (3 * (X : ℝ)))]
        have hre : lam d * lam e * (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % Q = a), ArithmeticFunction.vonMangoldt (n + h m)) -
            (X : ℝ) / (W'.totient : ℝ) * (lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ))) =
            (lam d * lam e) * ((∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % Q = a), ArithmeticFunction.vonMangoldt (n + h m)) -
              (X : ℝ) / (Q.totient : ℝ)) := by rw [hQ_tot]; ring
        rw [hre, abs_mul]
        exact mul_le_mul hlam_bd (hgrh_Q.trans herr_le) (abs_nonneg _) (sq_nonneg B)
      · rw [mul_zero, sub_zero]
        have hemp : (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro n _ ⟨_, hnd⟩; apply hcop; intro u v hne
          exact coprime_of_dvd_shifted_of_diff hdiff hne ((Nat.dvd_lcm_left _ _).trans (hnd u))
            ((Nat.dvd_lcm_right _ _).trans (hnd v)) ((hd' u).2.2.2.coprime_dvd_right hW'_dvd)
        rw [hemp, Finset.sum_empty, mul_zero, abs_zero]; positivity
    have hsum1 : (∑ d ∈ Dm, |∑ e ∈ Dm, _|) ≤ (Dm.card : ℝ) ^ 2 *
        (B ^ 2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)) :=
      (Finset.sum_le_sum fun d hd => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => hterm d hd e he)).trans_eq
        (by simp only [Finset.sum_const, nsmul_eq_mul]; ring)
    have hcle : (Dm.card : ℝ) ≤ ((TZPS.TupleBox K R W).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcle 2)
      (by positivity : 0 ≤ B ^ 2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2))
    linarith only [hsum1, hm]
  -- Step 2: Restrict `SqfTupleBox` to `d m = 1` on primes and drop prime powers
  have hprime_eq : ∀ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => (n + h m).Prime),
      (∑ d ∈ TZPS.SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ n + h i then lam d else 0) ^ 2 = wm n := fun n hn => by
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    have hnp : (n + h m).Prime := (Finset.mem_filter.mp hn).2
    dsimp only [wm]; congr 1; symm
    refine Finset.sum_subset (fun d hd => (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1) fun d hd hnd => ?_
    by_cases htb : d ∈ TZPS.TupleBox K R W
    · have hdm_ne : d m ≠ 1 := fun h1 => hnd (Finset.mem_filter.mpr ⟨htb, h1⟩)
      have hdm_le : d m ≤ R := (TZPS.mem_SqfTupleBox_iff.mp hd m).2.1
      have hnot_all : ¬ ∀ i : Fin K, d i ∣ n + h i := fun hall => by
        rcases (Nat.dvd_prime hnp).mp (hall m) with h1 | h2; exact hdm_ne h1; omega
      simp [hnot_all]
    · simp [show lam d = 0 from TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp htb]
  have hlog_ge : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W'),
        ArithmeticFunction.vonMangoldt (n + h m) * wm n) -
      ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 * (4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) ≤
      Real.log (3 * (X : ℝ)) *
        ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => (n + h m).Prime), wm n := by
    have hsplit := Finset.sum_filter_add_sum_filter_not ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W'))
      (fun n => (n + h m).Prime) (fun n => ArithmeticFunction.vonMangoldt (n + h m) * wm n)
    rw [← hsplit]
    have hprime_le : (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => (n + h m).Prime),
          ArithmeticFunction.vonMangoldt (n + h m) * wm n) ≤
        Real.log (3 * (X : ℝ)) *
          ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => (n + h m).Prime), wm n := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      have h2 : Real.log ((n + h m : ℕ) : ℝ) ≤ Real.log (3 * (X : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < n + h m by omega)) (by exact_mod_cast (show n + h m ≤ 3 * X by have := hhX m; omega))
      exact mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans h2) (hwm_nn n)
    have hnonprime_le : (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => ¬ (n + h m).Prime),
          ArithmeticFunction.vonMangoldt (n + h m) * wm n) ≤
        ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 * (4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) := by
      have h1 : (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => ¬ (n + h m).Prime),
            ArithmeticFunction.vonMangoldt (n + h m) * wm n) ≤
          (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => ¬ (n + h m).Prime),
            ArithmeticFunction.vonMangoldt (n + h m)) * (((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hwm_bd n) ArithmeticFunction.vonMangoldt_nonneg
      have hsub : ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => ¬ (n + h m).Prime) ⊆
          (Finset.Icc X (2 * X)).filter (fun n => ¬ (n + h m).Prime) := fun n hn =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2⟩
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun n => ArithmeticFunction.vonMangoldt (n + h m))
        fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have h3 := TZPS.sum_vonMangoldt_nonprime_le hX3 (hhX m)
      have h4 := h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity))
      linarith only [h4]
    linarith only [hprime_le, hnonprime_le]
  have hQ2_lo := (Q2Gen_one_tight_bounds hWb hR hz hzR ({m} : Finset (Fin K)) y hy_supp hy_nn hy_dec).1
  rw [Q2Gen_singleton_one, D2Gen_singleton] at hQ2_lo
  have hmul_Q2 := mul_le_mul_of_nonneg_left hQ2_lo (by positivity : 0 ≤ (X : ℝ) / (W'.totient : ℝ))
  rw [Finset.sum_congr rfl hprime_eq]
  rw [abs_le] at hgrh_approx
  have hre1 : (X : ℝ) / (W'.totient : ℝ) * ((1 - 1 / (10 ^ 7 : ℝ)) * TZPS.D2_diag R W m y) =
      (1 - 1 / (10 ^ 7 : ℝ)) * ((X : ℝ) / (W'.totient : ℝ)) * TZPS.D2_diag R W m y := by ring
  have hre2 : ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
          4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) =
      ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) +
      ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        (4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) := by ring
  linarith only [hlog_ge, hgrh_approx.1, hmul_Q2, hre1, hre2]

/-- Pair Maynard-Tao weight with coordinates `i` and `j` pinned to `1`. -/
noncomputable def wPair {K : ℕ} (R W : ℕ) (h : Fin K → ℕ) (i j : Fin K) (lam : (Fin K → ℕ) → ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => d i = 1 ∧ d j = 1),
    if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then lam d else 0) ^ 2

lemma wPair_nonneg {K R W : ℕ} (h : Fin K → ℕ) (i j : Fin K) (lam : (Fin K → ℕ) → ℝ) (n : ℕ) :
    0 ≤ wPair R W h i j lam n := sq_nonneg _

lemma wPair_eq_full_of_primes {K R W X : ℕ} {h : Fin K → ℕ} {i j : Fin K}
    (hRX : R < X) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TZPS.TupleBox K R W → y r = 0)
    {n : ℕ} (hnX : X ≤ n) (hpi : (n + h i).Prime) (hpj : (n + h j).Prime) :
    (∑ d ∈ TZPS.SqfTupleBox K R W, if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then TZPS.lambdaOfY K R W y d else 0) ^ 2 =
      wPair R W h i j (TZPS.lambdaOfY K R W y) n := by
  unfold wPair; congr 1; symm
  refine Finset.sum_subset (fun d hd => (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1) fun d hd hnd => ?_
  by_cases htb : d ∈ TZPS.TupleBox K R W
  · have hne : ¬ (d i = 1 ∧ d j = 1) := fun h1 => hnd (Finset.mem_filter.mpr ⟨htb, h1⟩)
    have hnot : ¬ ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ := fun hall => by
      have hi1 : d i = 1 := by
        rcases (Nat.dvd_prime hpi).mp (hall i) with h1 | h2; exact h1
        have := (TZPS.mem_SqfTupleBox_iff.mp hd i).2.1; omega
      have hj1 : d j = 1 := by
        rcases (Nat.dvd_prime hpj).mp (hall j) with h1 | h2; exact h1
        have := (TZPS.mem_SqfTupleBox_iff.mp hd j).2.1; omega
      exact hne ⟨hi1, hj1⟩
    simp [hnot]
  · simp [TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp htb]

/-- Unified GRH congruence approximation for `∑_{q ∣ n + h j} Λ(n + h i) * wPair(n)`! -/
lemma wij_sum_vonMangoldt_mod_approx {K R W' W_z X v0 q : ℕ} {h : Fin K → ℕ} {i j : Fin K}
    (hij : i ≠ j) (hX3 : 3 ≤ X) (hhX : h i ≤ X)
    (hW'_pos : 1 ≤ W') (hW'_dvd : W' ∣ W_z) (hq_pos : 1 ≤ q) (hqW' : Nat.Coprime q W')
    (hv0_cop : Nat.Coprime (v0 + h i) W')
    (hdiff : ∀ u v : Fin K, u ≠ v → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h u : ℤ) - (h v : ℤ)) → p ∣ W')
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (lam : (Fin K → ℕ) → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ d ∈ TZPS.TupleBox K R W_z, |lam d| ≤ B) :
    |(∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j),
        ArithmeticFunction.vonMangoldt (n + h i) * wPair R W_z h i j lam n) -
      ((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * Q2Gen R W_z ({i, j} : Finset (Fin K)) q lam| ≤
      ((TZPS.TupleBox K R W_z).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (q : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by
  set Dij := (TZPS.TupleBox K R W_z).filter (fun d => d i = 1 ∧ d j = 1)
  set Dijq := (TZPS.TupleBox K R W_z).filter (fun d => (∀ k ∈ ({i, j} : Finset (Fin K)), d k = 1) ∧ ∀ ℓ, Nat.Coprime (d ℓ) q)
  have hDijq_sub : Dijq ⊆ Dij := fun d hd => by
    obtain ⟨htb, hZ, _⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨htb, hZ i (by simp), hZ j (by simp)⟩
  -- Step 1: Expand `wPair` and drop `(d, e)` where some coordinate is not coprime to `q` (empty `n`-set!)
  have hexp : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j),
        ArithmeticFunction.vonMangoldt (n + h i) * wPair R W_z h i j lam n) =
      ∑ d ∈ Dijq, ∑ e ∈ Dijq, lam d * lam e *
        ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j ∧ ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ),
          ArithmeticFunction.vonMangoldt (n + h i) := by
    have h1 : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W_z h i j lam n) =
        ∑ d ∈ Dij, ∑ e ∈ Dij, lam d * lam e *
          ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j ∧ ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ),
            ArithmeticFunction.vonMangoldt (n + h i) := by
      have hpt : ∀ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W_z h i j lam n =
          ∑ d ∈ Dij, ∑ e ∈ Dij, if ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ then
            lam d * lam e * ArithmeticFunction.vonMangoldt (n + h i) else 0 := fun n _ => by
        unfold wPair; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hiff : ((∀ ℓ, d ℓ ∣ n + h ℓ) ∧ (∀ ℓ, e ℓ ∣ n + h ℓ)) ↔ ∀ ℓ, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ :=
          ⟨fun ⟨a, b⟩ ℓ => Nat.lcm_dvd (a ℓ) (b ℓ),
           fun h => ⟨fun ℓ => (Nat.dvd_lcm_left _ _).trans (h ℓ), fun ℓ => (Nat.dvd_lcm_right _ _).trans (h ℓ)⟩⟩
        by_cases hd : ∀ ℓ, d ℓ ∣ n + h ℓ <;> by_cases he : ∀ ℓ, e ℓ ∣ n + h ℓ
        · rw [if_pos hd, if_pos he, if_pos (hiff.mp ⟨hd, he⟩)]; ring
        · rw [if_pos hd, if_neg he, if_neg (fun h => he (hiff.mpr h).2)]; ring
        · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h).1)]; ring
        · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h).1)]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp only [Finset.mem_filter]; tauto
    rw [h1]
    have hemp_of_ncop : ∀ d ∈ Dij, ∀ e ∈ Dij, (d ∉ Dijq ∨ e ∉ Dijq) →
        (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j ∧ ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ) = ∅ := by
      intro d hd e he hbad
      rw [Finset.filter_eq_empty_iff]; intro n _ ⟨_, hqn, hnd⟩
      have hcheck : ∀ f ∈ Dij, (∀ ℓ : Fin K, f ℓ ∣ n + h ℓ) → f ∈ Dijq := fun f hf hfn => by
        obtain ⟨hftb, hfi, hfj⟩ := Finset.mem_filter.mp hf
        refine Finset.mem_filter.mpr ⟨hftb, fun k hk => by rcases Finset.mem_insert.mp hk with rfl | hk2; exact hfi; rw [Finset.mem_singleton.mp hk2]; exact hfj, fun ℓ => ?_⟩
        by_cases hℓj : ℓ = j
        · subst hℓj; rw [hfj]; exact Nat.coprime_one_left q
        · exact (coprime_of_dvd_shifted_of_diff hdiff hℓj (hfn ℓ) hqn
            ((TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hftb).1 ℓ).2.2.2.coprime_dvd_right hW'_dvd))
      rcases hbad with hndq | hneq
      · exact hndq (hcheck d hd fun ℓ => (Nat.dvd_lcm_left _ _).trans (hnd ℓ))
      · exact hneq (hcheck e he fun ℓ => (Nat.dvd_lcm_right _ _).trans (hnd ℓ))
    symm
    refine (Finset.sum_subset hDijq_sub fun d hd hnd => Finset.sum_eq_zero fun e he => by
      rw [hemp_of_ncop d hd e (hDijq_sub he) (Or.inl hnd), Finset.sum_empty, mul_zero]).trans ?_
    exact Finset.sum_congr rfl fun d hd => (Finset.sum_subset hDijq_sub fun e he hne => by
      rw [hemp_of_ncop d hd e he (Or.inr hne), Finset.sum_empty, mul_zero])
  rw [hexp]; unfold Q2Gen
  have hsub_eq : (∑ d ∈ Dijq, ∑ e ∈ Dijq, lam d * lam e *
        ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j ∧ ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ),
          ArithmeticFunction.vonMangoldt (n + h i)) -
      ((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * (∑ d ∈ Dijq, ∑ e ∈ Dijq,
        if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam d * lam e / (∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ)) else 0) =
      ∑ d ∈ Dijq, ∑ e ∈ Dijq, (lam d * lam e *
        (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j ∧ ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ),
          ArithmeticFunction.vonMangoldt (n + h i)) -
        ((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam d * lam e / (∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ)) else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  change |(_ : ℝ) - ((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * _| ≤ _
  rw [hsub_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ d ∈ Dijq, ∀ e ∈ Dijq,
      |lam d * lam e * (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j ∧
          ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ), ArithmeticFunction.vonMangoldt (n + h i)) -
        ((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam d * lam e / (∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ)) else 0)| ≤
      B ^ 2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (q : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := fun d hd e he => by
    obtain ⟨hd_tb, hdZ, hd_q⟩ := Finset.mem_filter.mp hd
    obtain ⟨he_tb, heZ, he_q⟩ := Finset.mem_filter.mp he
    have hdi : d i = 1 := hdZ i (by simp); have hdj : d j = 1 := hdZ j (by simp)
    have hei : e i = 1 := heZ i (by simp); have hej : e j = 1 := heZ j (by simp)
    have hd' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hd_tb).1
    have he' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp he_tb).1
    have hlam_bd : |lam d * lam e| ≤ B ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul (hB d hd_tb) (hB e he_tb) (abs_nonneg _) hB_nn
    split_ifs with hcop
    · have hdp := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp hd_tb).2.1
      have hep := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp he_tb).2.1
      let L : Fin K → ℕ := fun ℓ => if ℓ = j then q else Nat.lcm (d ℓ) (e ℓ)
      have hL_pos : ∀ ℓ, 1 ≤ L ℓ := fun ℓ => by
        dsimp only [L]; split_ifs; exact hq_pos
        exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd' ℓ).2.2.1.ne_zero (he' ℓ).2.2.1.ne_zero)
      have hL_copW' : ∀ ℓ, Nat.Coprime (L ℓ) W' := fun ℓ => by
        dsimp only [L]; split_ifs; exact hqW'
        exact (((hd' ℓ).2.2.2.coprime_dvd_right hW'_dvd).mul_left ((he' ℓ).2.2.2.coprime_dvd_right hW'_dvd)).coprime_dvd_left
          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      have hL_pair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (L u) (L v) := fun u v hne => by
        dsimp only [L]
        by_cases huj : u = j
        · subst huj; have hvj : v ≠ u := hne.symm; rw [if_pos rfl, if_neg hvj]
          exact ((hd_q v).symm.mul_right (he_q v).symm).coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        · by_cases hvj : v = j
          · subst hvj; rw [if_neg huj, if_pos rfl]
            exact ((hd_q u).mul_left (he_q u)).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          · rw [if_neg huj, if_neg hvj]
            exact (((hdp u v hne).mul_right (hcop u v hne)).mul_left ((hcop v u hne.symm).symm.mul_right (hep u v hne))).coprime_dvd_left
              (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) |>.coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      obtain ⟨a, ha_lt, ha⟩ := TZPS.crt_shifted_system hW'_pos v0 h L hL_pos hL_copW' hL_pair
      set Q := W' * ∏ ℓ : Fin K, L ℓ
      have hQ_pos : 1 ≤ Q := Nat.mul_pos hW'_pos (Finset.prod_pos fun ℓ _ => hL_pos ℓ)
      have ha_spec := (ha a).mpr (Nat.mod_eq_of_lt ha_lt)
      have ha_cop : Nat.Coprime (a + h i) Q := by
        refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun ℓ _ => ?_)
        · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod, ha_spec.1, ← Nat.add_mod, ← Nat.gcd_rec, Nat.gcd_comm]
          exact hv0_cop.gcd_eq_one
        · by_cases hℓi : ℓ = i
          · subst hℓi; dsimp only [L]; rw [if_neg hij]; simp [hdi, hei]
          · exact (coprime_of_dvd_shifted_of_diff hdiff hℓi (ha_spec.2 ℓ) (dvd_refl _) (hL_copW' ℓ)).symm
      have hfeq : (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j ∧ ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ) =
          (Finset.Icc X (2 * X)).filter (fun n => n % Q = a) := by
        ext n; simp only [Finset.mem_filter, ← ha n]
        constructor
        · rintro ⟨hI, hW, hq, hall⟩; refine ⟨hI, hW, fun ℓ => ?_⟩
          dsimp only [L]; split_ifs with hℓj; subst hℓj; exact hq; exact hall ℓ
        · rintro ⟨hI, hW, hall⟩; refine ⟨hI, hW, ?_, fun ℓ => ?_⟩
          · have h1 := hall j; dsimp only [L] at h1; rwa [if_pos rfl] at h1
          · by_cases hℓj : ℓ = j
            · subst hℓj; simp [hdj, hej]
            · have h1 := hall ℓ; dsimp only [L] at h1; rwa [if_neg hℓj] at h1
      rw [hfeq]
      have hgrh_Q := TZPS.sum_vonMangoldt_Icc_mod_approx hC_grh hgrh hQ_pos ha_lt ha_cop hX3 hhX
      have hprodL_eq : (∏ ℓ : Fin K, L ℓ) = q * ∏ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) := by
        rw [← Finset.mul_prod_erase Finset.univ L (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun ℓ => Nat.lcm (d ℓ) (e ℓ)) (Finset.mem_univ j)]
        have hlj : L j = q := by dsimp only [L]; simp
        have hdj_lcm : Nat.lcm (d j) (e j) = 1 := by simp [hdj, hej]
        rw [hlj, hdj_lcm, one_mul]
        congr 1; exact Finset.prod_congr rfl fun ℓ hℓ => by dsimp only [L]; rw [if_neg (Finset.ne_of_mem_erase hℓ)]
      have hQ_tot : (Q.totient : ℝ) = ((W'.totient : ℝ) * (q.totient : ℝ)) * ∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ) := by
        have hcop_W : Nat.Coprime W' (∏ ℓ : Fin K, L ℓ) := Nat.Coprime.prod_right fun ℓ _ => (hL_copW' ℓ).symm
        dsimp only [Q]
        rw [Nat.totient_mul hcop_W, finset_totient_prod_of_pairwise_coprime _ _ (fun u _ v _ hne => hL_pair u v hne)]
        rw [← Finset.mul_prod_erase Finset.univ (fun ℓ => (L ℓ).totient) (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun ℓ => ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ)) (Finset.mem_univ j)]
        have hlj : (L j).totient = q.totient := by dsimp only [L]; simp
        have hdj_t : ((Nat.lcm (d j) (e j)).totient : ℝ) = 1 := by simp [hdj, hej]
        rw [hlj, hdj_t, one_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod]
        have hrest : (∏ ℓ ∈ Finset.univ.erase j, ((L ℓ).totient : ℝ)) =
            ∏ ℓ ∈ Finset.univ.erase j, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ) :=
          Finset.prod_congr rfl fun ℓ hℓ => by dsimp only [L]; rw [if_neg (Finset.ne_of_mem_erase hℓ)]
        rw [hrest]; ring
      have hQ_le : Q ≤ W' * q * R ^ 2 := by
        dsimp only [Q]; rw [hprodL_eq, ← mul_assoc]; refine Nat.mul_le_mul_left (W' * q) ?_
        have h1 : (∏ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ)) ≤ ∏ ℓ : Fin K, (d ℓ * e ℓ) :=
          Finset.prod_le_prod fun ℓ _ => Nat.le_of_dvd (Nat.mul_pos (hd' ℓ).1 (he' ℓ).1) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        rw [Finset.prod_mul_distrib] at h1; rw [sq]
        exact h1.trans (Nat.mul_le_mul (Finset.mem_filter.mp hd_tb).2.2 (Finset.mem_filter.mp he_tb).2.2)
      have hlog_Q : Real.log (6 * (Q : ℝ) * (X : ℝ)) ≤ Real.log (6 * (W' : ℝ) * (q : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        have hQR : (Q : ℝ) ≤ (W' : ℝ) * (q : ℝ) * (R : ℝ) ^ 2 := by exact_mod_cast hQ_le
        nlinarith [Nat.cast_nonneg (α := ℝ) X]
      have hlog_Q_nn : 0 ≤ Real.log (6 * (Q : ℝ) * (X : ℝ)) :=
        Real.log_nonneg (by have h1Q : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
                            have h1X : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
                            nlinarith)
      have herr_le : 1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (Q : ℝ) * (X : ℝ))) ^ 2 ≤
          1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (q : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 := by
        have hsq := pow_le_pow_left₀ hlog_Q_nn hlog_Q 2
        linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * C_grh * Real.sqrt (3 * (X : ℝ)))]
      have hre : lam d * lam e * (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % Q = a), ArithmeticFunction.vonMangoldt (n + h i)) -
          (X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ)) * (lam d * lam e / (∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ))) =
          (lam d * lam e) * ((∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % Q = a), ArithmeticFunction.vonMangoldt (n + h i)) -
            (X : ℝ) / (Q.totient : ℝ)) := by rw [hQ_tot]; ring
      rw [hre, abs_mul]
      exact mul_le_mul hlam_bd (hgrh_Q.trans herr_le) (abs_nonneg _) (sq_nonneg B)
    · rw [mul_zero, sub_zero]
      have hemp : (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j ∧
          ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro n _ ⟨_, _, hnd⟩; apply hcop; intro u v hne
        exact coprime_of_dvd_shifted_of_diff hdiff hne ((Nat.dvd_lcm_left _ _).trans (hnd u))
          ((Nat.dvd_lcm_right _ _).trans (hnd v)) ((hd' u).2.2.2.coprime_dvd_right hW'_dvd)
      rw [hemp, Finset.sum_empty, mul_zero, abs_zero]; positivity
  have hsum1 : (∑ d ∈ Dijq, |∑ e ∈ Dijq, _|) ≤ (Dijq.card : ℝ) ^ 2 *
      (B ^ 2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (q : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)) :=
    (Finset.sum_le_sum fun d hd => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => hterm d hd e he)).trans_eq
      (by simp only [Finset.sum_const, nsmul_eq_mul]; ring)
  have hcle : (Dijq.card : ℝ) ≤ ((TZPS.TupleBox K R W_z).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcle 2)
    (by positivity : 0 ≤ B ^ 2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (q : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2))
  linarith only [hsum1, hm]

end Merikoski4
