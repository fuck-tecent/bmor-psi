import Conjectures.TwinPrimes.ChenMidRangeGrh.Core2F

namespace MidZoneOrdCell
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open ChenSections.UpperMassProof ChenSections.PrimitiveCharacters
open SwitchedFold19Proto MidZoneBinBounds MidZoneAnalytic
open scoped BigOperators Classical
theorem unitRow_markedRowFee_sq_le {x q : ℕ} (hx : 4 * 10 ^ 20 ≤ x) (hL : Real.log (x : ℝ) ≤ 4600)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hlogq : 2 * Real.log (q : ℝ) ≤ 4600) :
    markedRowFee x (q ^ 2) unitRow ≤
      (((50 / 193 : ℝ) * (2 * Real.log (q : ℝ)) +
          (600000 + 1 / 16 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) * Real.sqrt (x : ℝ)) +
      Real.log (x : ℝ) / 4 := by
  have hq_pos : 0 < q := by omega
  have hm_pos : 0 < q ^ 2 := by positivity
  have hlog_md : ∀ d ∈ unitRow.divisors, Real.log ((q ^ 2 * d : ℕ) : ℝ) ≤ 4600 := by
    intro d hd
    simp only [unitRow, Finset.mem_singleton] at hd; subst hd
    rw [mul_one, Nat.cast_pow, Real.log_pow]; norm_num; exact hlogq
  have hmf := marked_fee_mid hx hL hm_pos unitRow.divisors unitRow.coefficient
    (fun d hd => by simp only [unitRow, Finset.mem_singleton] at hd; omega)
    (fun d hd => by simp only [unitRow, Finset.mem_singleton] at hd; subst hd; exact Nat.coprime_one_right _)
    hlog_md
  have hbi : unitRow.divisors.biUnion Nat.divisors = {1} := by
    ext r; simp [unitRow]
  have hsc1 : WeightedChenRows.Folded.signedCoeff unitRow.divisors unitRow.coefficient 1 = 1 := by
    unfold WeightedChenRows.Folded.signedCoeff unitRow
    simp
  have hpf1 : ((primitiveFamily 1).card : ℝ) = 1 := by
    simpa using primitive_card_divisors (m := 1) (by decide)
  have hpf_q2 : (q ^ 2).primeFactors.card = 1 := by
    rw [Nat.primeFactors_pow q (by decide : 2 ≠ 0), hq.primeFactors, Finset.card_singleton]
  have htot_q2 : ((q ^ 2).totient : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
    rw [Nat.totient_prime_pow hq (by decide : 0 < 2), pow_one, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hlog_q2 : Real.log ((q ^ 2 : ℕ) : ℝ) = 2 * Real.log (q : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  have hdel : (∑ d ∈ unitRow.divisors, |unitRow.coefficient d| *
      ((d.primeFactors.card : ℝ) + ((q ^ 2).primeFactors.card : ℝ))) = 1 := by
    unfold unitRow; simp [hpf_q2]
  change mangoldtFee x (unitRow.divisors.image (fun d => q ^ 2 * d)) (fun v => unitRow.coefficient (v / q ^ 2)) ≤ _
  refine hmf.trans ?_
  rw [hbi, Finset.sum_singleton, Finset.sum_singleton, hsc1, abs_one, hpf1, htot_q2, hlog_q2, hdel]
  simp only [Nat.cast_one, Real.log_one, mul_one, mul_zero, add_zero, one_mul]
  have hsq_nn : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
  have hstep : (-1 / 16 + 1 / 10 ^ 6 + 50 / 193 * (2 * Real.log (q : ℝ))) ≤
      50 / 193 * (2 * Real.log (q : ℝ)) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hstep hsq_nn
  linarith
private theorem volume_pos (z : ℕ) : 0 < CellSpec.volume z := by
  unfold CellSpec.volume
  refine Finset.prod_pos fun q hq => ?_
  have hq2 := (Finset.mem_filter.mp hq).2.2
  have hqR : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
  have h1 : 1 / ((q : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith
private theorem signedCoeff_one_eq_mass (R : ChenSections.UpperBranchWeights.DivisorRow)
    (hpos : ∀ d ∈ R.divisors, 0 < d) :
    WeightedChenRows.Folded.signedCoeff R.divisors R.coefficient 1 = R.mass := by
  unfold WeightedChenRows.Folded.signedCoeff ChenSections.UpperBranchWeights.DivisorRow.mass
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [ite_eq_left (Nat.one_mem_divisors.mpr (hpos d hd).ne')]
theorem sieveProduct_nonneg_of_le_one {g : ℕ → ℝ} :
    ∀ {ps : List ℕ}, (∀ p ∈ ps, g p ≤ 1) → 0 ≤ ChenSections.UpperMass.sieveProduct g ps
  | [], _ => by simp [ChenSections.UpperMass.sieveProduct]
  | p :: rest, h => by
    simp only [ChenSections.UpperMass.sieveProduct]
    exact mul_nonneg (sub_nonneg.mpr (h p List.mem_cons_self))
      (sieveProduct_nonneg_of_le_one fun q hq => h q (List.mem_cons_of_mem _ hq))
private theorem rejectedMass_nonneg (passes : List ℕ → ℕ → Bool) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, 0 ≤ primeDensity p) → (∀ p ∈ ps, primeDensity p ≤ 1) →
      ∀ sel, 0 ≤ (ChenSections.UpperMass.rejectedMass primeDensity passes ps sel).1 ∧
        0 ≤ (ChenSections.UpperMass.rejectedMass primeDensity passes ps sel).2 := by
  intro ps
  induction ps with
  | nil => intro _ _ _; simp [ChenSections.UpperMass.rejectedMass]
  | cons a t ih =>
    intro h0 h1 sel
    have ht0 : ∀ p ∈ t, 0 ≤ primeDensity p := fun p hp => h0 p (List.mem_cons_of_mem _ hp)
    have ht1 : ∀ p ∈ t, primeDensity p ≤ 1 := fun p hp => h1 p (List.mem_cons_of_mem _ hp)
    simp only [ChenSections.UpperMass.rejectedMass]
    constructor
    · refine add_nonneg (ih ht0 ht1 sel).1 ?_
      split_ifs
      · exact mul_nonneg (h0 a List.mem_cons_self) (ih ht0 ht1 (a :: sel)).2
      · exact mul_nonneg (h0 a List.mem_cons_self) (sieveProduct_nonneg_of_le_one ht1)
    · exact add_nonneg (ih ht0 ht1 sel).2 (mul_nonneg (h0 a List.mem_cons_self) (ih ht0 ht1 (a :: sel)).1)
theorem stoppedRow_true_mass_nonneg (passes : List ℕ → ℕ → Bool) (z_cut : ℕ) :
    0 ≤ (stoppedRow passes true z_cut).mass := by
  rw [stoppedRow_mass]; simp only [ite_true]
  have hdecomp := (ChenSections.UpperMass.firstRejectionDecomposition primeDensity passes (sievePrimes z_cut) []).1
  have hg0 : ∀ p ∈ sievePrimes z_cut, 0 ≤ primeDensity p := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (mem_sievePrimes.mp hp).1.1; omega)
    unfold primeDensity; exact div_nonneg zero_le_one (by linarith)
  have hg1 : ∀ p ∈ sievePrimes z_cut, primeDensity p ≤ 1 := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (mem_sievePrimes.mp hp).1.1; omega)
    unfold primeDensity; rw [div_le_one (by linarith)]; linarith
  have hsp : 0 ≤ ChenSections.UpperMass.sieveProduct primeDensity (sievePrimes z_cut) :=
    sieveProduct_nonneg_of_le_one hg1
  have hrej := (rejectedMass_nonneg passes (sievePrimes z_cut) hg0 hg1 []).1
  linarith
private theorem stoppedRow_false_mass_le_volume (passes : List ℕ → ℕ → Bool) (z_cut : ℕ) :
    (stoppedRow passes false z_cut).mass ≤ CellSpec.volume z_cut := by
  rw [stoppedRow_mass, ← sieveProduct_sievePrimes_eq_volume z_cut]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hdecomp := (ChenSections.UpperMass.firstRejectionDecomposition primeDensity passes (sievePrimes z_cut) []).2
  have hg0 : ∀ p ∈ sievePrimes z_cut, 0 ≤ primeDensity p := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (mem_sievePrimes.mp hp).1.1; omega)
    unfold primeDensity; exact div_nonneg zero_le_one (by linarith)
  have hg1 : ∀ p ∈ sievePrimes z_cut, primeDensity p ≤ 1 := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (mem_sievePrimes.mp hp).1.1; omega)
    unfold primeDensity; rw [div_le_one (by linarith)]; linarith
  have hrej := (rejectedMass_nonneg passes (sievePrimes z_cut) hg0 hg1 []).2
  linarith
theorem stoppedRow_markedRowFee_m1_le {x K z : ℕ} (deg : ℕ → ℕ) {h hi gL L0 : ℝ}
    (hx : 4 * 10 ^ 20 ≤ x) (hL_hi : Real.log (x : ℝ) ≤ hi) (hhi4600 : hi ≤ 4600)
    (hz19 : 19 ≤ z) (hh : 0 ≤ h) (_hgL_nn : 0 ≤ gL)
    (hanti : ((sievePrimes z).map deg).Pairwise (· ≥ ·))
    (hlog_all : ∀ p ∈ sievePrimes z, Real.log (p : ℝ) ≤ (deg p : ℝ) * h)
    (hfalse : ∀ p ∈ sievePrimes z, 2 * deg p ≤ K)
    (hKh4600 : (K : ℝ) * h ≤ 4600)
    (hgL : gapColumn deg primeDensity K (sievePrimes z) (some (false, 0)) ≤ gL * CellSpec.volume z)
    (hL0 : tailLogSum deg K (fun _ => 1) (headMass19 deg wSmall0) (headDeg19 deg wSmall0) false []
      (retainedWords (binGate deg K) false ((sievePrimes z).filter (fun p => decide (19 < p))) []) ≤ L0) :
    let L := stoppedRow (binGate deg K) false z
    markedRowFee x 1 L ≤
      ((50 / 193 : ℝ) * h * L0 + (600000 : ℝ) * ((1 + gL) * CellSpec.volume z)) * Real.sqrt (x : ℝ) +
      Real.exp ((K : ℝ) * h) * ((K : ℝ) * h) * (hi / 4) := by
  intro L
  have hL4600 : Real.log (x : ℝ) ≤ 4600 := hL_hi.trans hhi4600
  have h1eq : markedRowFee x 1 L = mangoldtFee x L.divisors L.coefficient := by
    unfold markedRowFee
    have himg : L.divisors.image (fun d => 1 * d) = L.divisors := by
      ext v; simp
    have hfun : (fun v => L.coefficient (v / 1)) = L.coefficient := by
      funext v; simp
    rw [himg, hfun]
  rw [h1eq]
  have harith : ∀ d ∈ L.divisors, Real.log (d : ℝ) ≤ (K : ℝ) * h ∧ Squarefree d ∧ Odd d ∧ 0 < d ∧
      (∀ p ∈ d.primeFactors, p ≤ z) ∧ |L.coefficient d| = 1 := fun d hd =>
    stoppedRow_arith_gen deg K z false hh hanti hlog_all (fun _ => hfalse) hd
  have hmf := marked_fee_mid_m1 hx hL4600 L.divisors L.coefficient
    (fun d hd => (harith d hd).2.2.2.1)
    (fun d hd => (harith d hd).1.trans hKh4600)
  have hfold := folded19_signedCoeff_bound deg K z false hz19 hh hlog_all
  have hsc1_le : |WeightedChenRows.Folded.signedCoeff L.divisors L.coefficient 1| ≤
      (1 + gL) * CellSpec.volume z := by
    rw [signedCoeff_one_eq_mass L (fun d hd => (harith d hd).2.2.2.1), abs_le]
    have hV_pos : 0 < CellSpec.volume z := volume_pos z
    have hL_le : L.mass ≤ CellSpec.volume z := stoppedRow_false_mass_le_volume _ z
    have hL_ge : (1 - gL) * CellSpec.volume z ≤ L.mass := by
      have hgap := (binRow_mass_gaps deg K z).2
      rw [sieveProduct_sievePrimes_eq_volume z] at hgap
      linarith
    constructor <;> nlinarith
  have hdel0 := stoppedRow_deletion_bound deg K z 1 false hh hanti hlog_all (fun _ => hfalse)
  simp only [Nat.primeFactors_one, Finset.card_empty, Nat.cast_zero, add_zero] at hdel0
  have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hdel_le : (∑ d ∈ L.divisors, |L.coefficient d| * (d.primeFactors.card : ℝ)) * (Real.log (x : ℝ) / 4) ≤
      Real.exp ((K : ℝ) * h) * ((K : ℝ) * h) * (hi / 4) :=
    mul_le_mul hdel0 (div_le_div_of_nonneg_right hL_hi (by norm_num))
      (div_nonneg hlogx_nn (by norm_num)) (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg K) hh))
  have hlog_sum_le : (∑ r ∈ L.divisors.biUnion Nat.divisors,
        |WeightedChenRows.Folded.signedCoeff L.divisors L.coefficient r| * ((primitiveFamily r).card : ℝ) * Real.log (r : ℝ)) ≤
      h * L0 := hfold.2.trans (mul_le_mul_of_nonneg_left hL0 hh)
  refine hmf.trans (add_le_add ?_ hdel_le)
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hlog_sum_le (by norm_num : (0 : ℝ) ≤ 50 / 193)
  have h2 := mul_le_mul_of_nonneg_left hsc1_le (by norm_num : (0 : ℝ) ≤ 600000)
  linarith
theorem stoppedRow_markedRowFee_m_le {x m K z : ℕ} (deg : ℕ → ℕ) {h hi mLog gU M0 L0 : ℝ}
    (hx : 4 * 10 ^ 20 ≤ x) (hL_hi : Real.log (x : ℝ) ≤ hi) (hhi4600 : hi ≤ 4600)
    (hm : 0 < m) (hm_pf : m.primeFactors.card ≤ 1)
    (hm_cop : ∀ p : ℕ, p.Prime → p ≤ z → m.Coprime p)
    (hm_log : Real.log (m : ℝ) ≤ mLog) (hKh_m : mLog + (K : ℝ) * h ≤ 4600)
    (hz19 : 19 ≤ z) (hh : 0 ≤ h)
    (hanti : ((sievePrimes z).map deg).Pairwise (· ≥ ·))
    (hlog_all : ∀ p ∈ sievePrimes z, Real.log (p : ℝ) ≤ (deg p : ℝ) * h)
    (hgU : gapColumn deg primeDensity K (sievePrimes z) (some (true, 0)) ≤ gU * CellSpec.volume z)
    (hM0 : tailMassSum deg K (fun _ => 1) (headMass19 deg wSmall0) true []
      (retainedWords (binGate deg K) true ((sievePrimes z).filter (fun p => decide (19 < p))) []) ≤ M0)
    (hL0 : tailLogSum deg K (fun _ => 1) (headMass19 deg wSmall0) (headDeg19 deg wSmall0) true []
      (retainedWords (binGate deg K) true ((sievePrimes z).filter (fun p => decide (19 < p))) []) ≤ L0) :
    let U := stoppedRow (binGate deg K) true z
    markedRowFee x m U ≤
      ((max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) * M0 +
          (50 / 193 : ℝ) * h * L0 +
          (600000 + 1 / 16 : ℝ) * ((1 + gU) * CellSpec.volume z) / (m.totient : ℝ)) * Real.sqrt (x : ℝ)) +
      Real.exp ((K : ℝ) * h) * ((K : ℝ) * h + 1) * (hi / 4) := by
  intro U
  have hL4600 : Real.log (x : ℝ) ≤ 4600 := hL_hi.trans hhi4600
  have harith : ∀ d ∈ U.divisors, Real.log (d : ℝ) ≤ (K : ℝ) * h ∧ Squarefree d ∧ Odd d ∧ 0 < d ∧
      (∀ p ∈ d.primeFactors, p ≤ z) ∧ |U.coefficient d| = 1 := fun d hd =>
    stoppedRow_arith_gen deg K z true hh hanti hlog_all (fun hc => by simp at hc) hd
  have hcop : ∀ d ∈ U.divisors, m.Coprime d := fun d hd => by
    obtain ⟨_, _, _, hd_pos, hd_sm, _⟩ := harith d hd
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := dvd_trans hpd (Nat.gcd_dvd_left m d)
    have hp_d : p ∣ d := dvd_trans hpd (Nat.gcd_dvd_right m d)
    have hp_le : p ≤ z := hd_sm p (Nat.mem_primeFactors.mpr ⟨hp, hp_d, hd_pos.ne'⟩)
    exact hp.not_dvd_one ((hm_cop p hp hp_le).gcd_eq_one ▸ Nat.dvd_gcd hpm (dvd_refl p))
  have hlog_md : ∀ d ∈ U.divisors, Real.log ((m * d : ℕ) : ℝ) ≤ 4600 := fun d hd => by
    obtain ⟨hld, _, _, hd_pos, _, _⟩ := harith d hd
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hd_pos.ne')]
    linarith
  have hmf := marked_fee_mid hx hL4600 hm U.divisors U.coefficient (fun d hd => (harith d hd).2.2.2.1) hcop hlog_md
  have hfold := folded19_signedCoeff_bound deg K z true hz19 hh hlog_all
  have hM0_sum_nn : 0 ≤ ∑ r ∈ U.divisors.biUnion Nat.divisors,
      |WeightedChenRows.Folded.signedCoeff U.divisors U.coefficient r| * ((primitiveFamily r).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hM0_le := hfold.1.trans hM0
  have hL0_le := hfold.2.trans (mul_le_mul_of_nonneg_left hL0 hh)
  have hsc1_le : |WeightedChenRows.Folded.signedCoeff U.divisors U.coefficient 1| ≤
      (1 + gU) * CellSpec.volume z := by
    rw [signedCoeff_one_eq_mass U (fun d hd => (harith d hd).2.2.2.1),
      abs_of_nonneg (stoppedRow_true_mass_nonneg _ z)]
    have hgap := (binRow_mass_gaps deg K z).1
    rw [sieveProduct_sievePrimes_eq_volume z] at hgap
    linarith
  have hdel := stoppedRow_deletion_bound deg K z m true hh hanti hlog_all (fun hc => by simp at hc)
  have hpf_le : (m.primeFactors.card : ℝ) ≤ 1 := by exact_mod_cast hm_pf
  have hdel_le : (∑ d ∈ U.divisors, |U.coefficient d| * ((d.primeFactors.card : ℝ) + (m.primeFactors.card : ℝ))) *
        (Real.log (x : ℝ) / 4) ≤ Real.exp ((K : ℝ) * h) * ((K : ℝ) * h + 1) * (hi / 4) := by
    have h1 : Real.exp ((K : ℝ) * h) * ((K : ℝ) * h + (m.primeFactors.card : ℝ)) ≤
        Real.exp ((K : ℝ) * h) * ((K : ℝ) * h + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have hKh1_nn : 0 ≤ Real.exp ((K : ℝ) * h) * ((K : ℝ) * h + 1) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (Nat.cast_nonneg K) hh) zero_le_one)
    exact mul_le_mul (hdel.trans h1) (div_le_div_of_nonneg_right hL_hi (by norm_num))
      (div_nonneg (Real.log_natCast_nonneg x) (by norm_num)) hKh1_nn
  have hc_le : -1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * Real.log (m : ℝ) ≤
      max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) :=
    (by linarith : -1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * Real.log (m : ℝ) ≤
      -1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog).trans (le_max_right _ _)
  have hterm1 : (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * Real.log (m : ℝ)) *
        (∑ r ∈ U.divisors.biUnion Nat.divisors, |WeightedChenRows.Folded.signedCoeff U.divisors U.coefficient r| *
          ((primitiveFamily r).card : ℝ)) ≤
      max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) * M0 :=
    (mul_le_mul_of_nonneg_right hc_le hM0_sum_nn).trans
      (mul_le_mul_of_nonneg_left hM0_le (le_max_left _ _))
  have hterm2 : (50 / 193 : ℝ) *
        (∑ r ∈ U.divisors.biUnion Nat.divisors, |WeightedChenRows.Folded.signedCoeff U.divisors U.coefficient r| *
          ((primitiveFamily r).card : ℝ) * Real.log (r : ℝ)) ≤ (50 / 193 : ℝ) * h * L0 := by
    have := mul_le_mul_of_nonneg_left hL0_le (by norm_num : (0 : ℝ) ≤ 50 / 193)
    linarith
  have hphi_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hterm3 : (600000 + 1 / 16 : ℝ) * |WeightedChenRows.Folded.signedCoeff U.divisors U.coefficient 1| / (m.totient : ℝ) ≤
      (600000 + 1 / 16 : ℝ) * ((1 + gU) * CellSpec.volume z) / (m.totient : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsc1_le (by norm_num)) hphi_pos.le
  refine hmf.trans (add_le_add ?_ hdel_le)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
structure OrdBand where
  A : ℕ
  B : ℕ
  K : ℕ
  Bq : ℝ
  Cq : ℝ
  qHiLog : ℝ
  gU : ℝ
  M0 : ℝ
  L0 : ℝ
noncomputable def bandRow (deg : ℕ → ℕ) (z : ℕ) (defaultRow : ChenSections.UpperBranchWeights.DivisorRow) :
    List OrdBand → ℕ → ChenSections.UpperBranchWeights.DivisorRow
  | [], _ => defaultRow
  | b :: rest, q => if b.A < q ∧ q ≤ b.B then stoppedRow (binGate deg b.K) true z else bandRow deg z defaultRow rest q
def BandsCover (A0 B0 : ℕ) : List OrdBand → Prop
  | [] => A0 = B0
  | b :: rest => b.A = A0 ∧ b.A ≤ b.B ∧ BandsCover b.B B0 rest
private theorem bandsCover_mono {A0 B0 : ℕ} {bs : List OrdBand} (hc : BandsCover A0 B0 bs) :
    A0 ≤ B0 := by
  induction bs generalizing A0 with
  | nil => exact le_of_eq hc
  | cons b rest ih => exact hc.1 ▸ hc.2.1.trans (ih hc.2.2)
private theorem bandRow_eq_of_mem_head (deg : ℕ → ℕ) (z : ℕ) (defR : ChenSections.UpperBranchWeights.DivisorRow)
    (b : OrdBand) (rest : List OrdBand) {q : ℕ} (hq : b.A < q ∧ q ≤ b.B) :
    bandRow deg z defR (b :: rest) q = stoppedRow (binGate deg b.K) true z := by
  unfold bandRow; rw [ite_eq_left hq]
private theorem bandRow_eq_tail_of_gt (deg : ℕ → ℕ) (z : ℕ) (defR : ChenSections.UpperBranchWeights.DivisorRow)
    (b : OrdBand) (rest : List OrdBand) {q : ℕ} (hq : b.B < q) :
    bandRow deg z defR (b :: rest) q = bandRow deg z defR rest q := by
  conv_lhs => unfold bandRow
  rw [ite_eq_right (fun ⟨_, h⟩ => by omega)]
private theorem bandRow_eq_default_of_gt (deg : ℕ → ℕ) (z : ℕ) (defR : ChenSections.UpperBranchWeights.DivisorRow)
    {A0 B0 : ℕ} {bs : List OrdBand} (hc : BandsCover A0 B0 bs) {q : ℕ} (hq : B0 < q) :
    bandRow deg z defR bs q = defR := by
  induction bs generalizing A0 with
  | nil => rfl
  | cons b rest ih =>
    have hB_le := bandsCover_mono hc.2.2
    rw [bandRow_eq_tail_of_gt _ _ _ _ _ (by omega)]
    exact ih hc.2.2
private theorem bandRow_props (deg : ℕ → ℕ) (z : ℕ) (defR : ChenSections.UpperBranchWeights.DivisorRow)
    (bs : List OrdBand) (q : ℕ) :
    bandRow deg z defR bs q = defR ∨ ∃ b ∈ bs, bandRow deg z defR bs q = stoppedRow (binGate deg b.K) true z := by
  induction bs with
  | nil => exact Or.inl rfl
  | cons b rest ih =>
    unfold bandRow
    split_ifs
    · exact Or.inr ⟨b, List.mem_cons_self, rfl⟩
    · rcases ih with h | ⟨b', hb', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', h⟩
private theorem sum_Ioc_primes_split {A B C : ℕ} (hAB : A ≤ B) (hBC : B ≤ C) (f : ℕ → ℝ) :
    (∑ q ∈ (Finset.Ioc A C).filter Nat.Prime, f q) =
    (∑ q ∈ (Finset.Ioc A B).filter Nat.Prime, f q) +
    (∑ q ∈ (Finset.Ioc B C).filter Nat.Prime, f q) := by
  have hu : (Finset.Ioc A C).filter Nat.Prime =
      (Finset.Ioc A B).filter Nat.Prime ∪ (Finset.Ioc B C).filter Nat.Prime := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hqB : q ≤ B
      · exact Or.inl ⟨⟨h1, hqB⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hBC⟩, hp⟩
      · exact ⟨⟨hAB.trans_lt h1, h2⟩, hp⟩
  have hdisj : Disjoint ((Finset.Ioc A B).filter Nat.Prime) ((Finset.Ioc B C).filter Nat.Prime) := by
    refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [hu, Finset.sum_union hdisj]
theorem sum_inv_prime_sq_totient_telescope {A B : ℕ} (hA : 2 ≤ A) :
    (∑ q ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) ≤ 1 / (A : ℝ) := by
  by_cases hAB : A ≤ B
  · have hstep1 : (∑ q ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) ≤
        ∑ n ∈ Finset.Ioc A B, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
      calc ∑ q ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)
          = ∑ q ∈ (Finset.Ioc A B).filter Nat.Prime, ((1 : ℝ) / ((q : ℝ) - 1) - 1 / (q : ℝ)) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
            have hqpr := (Finset.mem_filter.mp hq).2
            have hq2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (show 2 < q by omega)
            rw [Nat.totient_prime_pow hqpr (by decide : 0 < 2), pow_one, Nat.cast_mul,
              Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
            field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) - 1 ≠ 0 by linarith]; ring
        _ ≤ ∑ n ∈ Finset.Ioc A B, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => ?_
            have hnA := (Finset.mem_Ioc.mp hn).1
            have hn2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
            have hsub : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
              field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]; ring
            rw [hsub]
            exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    have htele : ∀ m : ℕ, (∑ n ∈ Finset.Ioc A (A + m), ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ))) =
        1 / (A : ℝ) - 1 / ((A + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have hsp : Finset.Ioc A (A + (k + 1)) = insert (A + k + 1) (Finset.Ioc A (A + k)) := by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hni : A + k + 1 ∉ Finset.Ioc A (A + k) := by simp
        rw [hsp, Finset.sum_insert hni, ih]
        push_cast; ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hAB
    refine hstep1.trans ?_
    rw [htele m]
    have hpos : (0 : ℝ) ≤ 1 / ((A + m : ℕ) : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
    linarith
  · have hemp : Finset.Ioc A B = ∅ := by ext n; simp; omega
    rw [hemp]; simp
theorem sum_inv_prime_sq_totient_band_le {A B : ℕ} {B_ub : ℝ} (hA : 2 ≤ A)
    (hB : ((primeBinList A B).map primeDensity).sum ≤ B_ub) :
    (∑ q ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) ≤ B_ub / (A : ℝ) := by
  rw [primeBinList_map_sum] at hB
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  calc ∑ q ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)
      ≤ ∑ q ∈ (Finset.Ioc A B).filter Nat.Prime, primeDensity q / (A : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
        have hqpr := (Finset.mem_filter.mp hq).2
        have hq_ge : (A : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqI.1.le
        have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
          have : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (show 2 < q by omega)
          linarith
        rw [Nat.totient_prime_pow hqpr (by decide : 0 < 2), pow_one, Nat.cast_mul,
          Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        unfold primeDensity
        rw [div_div, mul_comm ((q : ℝ) - 1)]
        exact one_div_le_one_div_of_le (mul_pos hA_pos hq1_pos) (mul_le_mul_of_nonneg_right hq_ge hq1_pos.le)
    _ = (∑ q ∈ (Finset.Ioc A B).filter Nat.Prime, primeDensity q) / (A : ℝ) := by rw [Finset.sum_div]
    _ ≤ B_ub / (A : ℝ) := div_le_div_of_nonneg_right hB hA_pos.le
def OrdBandValid (deg : ℕ → ℕ) (z : ℕ) (h : ℝ) (isSq : Bool) (b : OrdBand) : Prop :=
  z ≤ b.A ∧
  0 ≤ b.gU ∧
  ((primeBinList b.A b.B).map primeDensity).sum ≤ b.Bq ∧
  ((primeBinList b.A b.B).length : ℝ) ≤ b.Cq ∧
  Real.log (b.B : ℝ) ≤ b.qHiLog ∧
  (if isSq then 2 * b.qHiLog else b.qHiLog) + (b.K : ℝ) * h ≤ 4600 ∧
  gapColumn deg primeDensity b.K (sievePrimes z) (some (true, 0)) ≤ b.gU * CellSpec.volume z ∧
  tailMassSum deg b.K (fun _ => 1) (headMass19 deg wSmall0) true []
    (retainedWords (binGate deg b.K) true ((sievePrimes z).filter (fun p => decide (19 < p))) []) ≤ b.M0 ∧
  tailLogSum deg b.K (fun _ => 1) (headMass19 deg wSmall0) (headDeg19 deg wSmall0) true []
    (retainedWords (binGate deg b.K) true ((sievePrimes z).filter (fun p => decide (19 < p))) []) ≤ b.L0
noncomputable def ordQBandMain (b : OrdBand) : ℝ :=
  b.Bq * (1 + b.gU)
noncomputable def ordQBandFeeNoPole (h hi xR : ℝ) (b : OrdBand) : ℝ :=
  b.Cq * (((max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * b.qHiLog) * b.M0 +
      (50 / 193 : ℝ) * h * b.L0) * Real.sqrt xR) +
    Real.exp ((b.K : ℝ) * h) * ((b.K : ℝ) * h + 1) * (hi / 4))
noncomputable def ordQBandFeePole (xR : ℝ) (b : OrdBand) : ℝ :=
  b.Cq * (((600000 + 1 / 16 : ℝ) * (1 + b.gU) / (b.A : ℝ)) * Real.sqrt xR)
noncomputable def ordSqBandMain (b : OrdBand) : ℝ :=
  (b.Bq / (b.A : ℝ)) * (1 + b.gU)
noncomputable def ordSqBandFeeNoPole (h hi xR : ℝ) (b : OrdBand) : ℝ :=
  b.Cq * (((max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * (2 * b.qHiLog)) * b.M0 +
      (50 / 193 : ℝ) * h * b.L0) * Real.sqrt xR) +
    Real.exp ((b.K : ℝ) * h) * ((b.K : ℝ) * h + 1) * (hi / 4))
noncomputable def ordSqBandFeePole (xR : ℝ) (b : OrdBand) : ℝ :=
  b.Cq * (((600000 + 1 / 16 : ℝ) * (1 + b.gU) / ((b.A : ℝ) * ((b.A : ℝ) - 1))) * Real.sqrt xR)
private theorem ord_qband_list_bound {x z : ℕ} (deg : ℕ → ℕ) {h hi : ℝ}
    (hx : 4 * 10 ^ 20 ≤ x) (hL_hi : Real.log (x : ℝ) ≤ hi) (hhi4600 : hi ≤ 4600)
    (hz19 : 19 ≤ z) (hh : 0 ≤ h)
    (hanti : ((sievePrimes z).map deg).Pairwise (· ≥ ·))
    (hlog_all : ∀ p ∈ sievePrimes z, Real.log (p : ℝ) ≤ (deg p : ℝ) * h)
    (defR : ChenSections.UpperBranchWeights.DivisorRow)
    {A0 B0 : ℕ} (bs : List OrdBand) (hcov : BandsCover A0 B0 bs)
    (hval : ∀ b ∈ bs, OrdBandValid deg z h false b) :
    let U := bandRow deg z defR bs
    let W := (x : ℝ) / 6
    (∑ q ∈ (Finset.Ioc A0 B0).filter Nat.Prime, W / (q.totient : ℝ) * (U q).mass) ≤
      W * CellSpec.volume z * (bs.map ordQBandMain).sum ∧
    (∑ q ∈ (Finset.Ioc A0 B0).filter Nat.Prime, markedRowFee x q (U q)) ≤
      (bs.map (ordQBandFeeNoPole h hi (x : ℝ))).sum +
      CellSpec.volume z * (bs.map (ordQBandFeePole (x : ℝ))).sum := by
  induction bs generalizing A0 with
  | nil =>
    subst hcov
    simp
  | cons b rest ih =>
    obtain ⟨rfl, hAB, hcov_rest⟩ := hcov
    have hbV := hval b List.mem_cons_self
    obtain ⟨hzA, hgU_nn, hBq, hCq, hqLog, hKh, hgU, hM0, hL0⟩ := hbV
    simp only [Bool.false_eq_true, ↓reduceIte] at hKh
    have hB_le := bandsCover_mono hcov_rest
    have hih := ih hcov_rest (fun b' hb' => hval b' (List.mem_cons_of_mem _ hb'))
    have hV_pos : 0 < CellSpec.volume z := volume_pos z
    have hmass_le : (stoppedRow (binGate deg b.K) true z).mass ≤ (1 + b.gU) * CellSpec.volume z := by
      have hgap := (binRow_mass_gaps deg b.K z).1
      rw [sieveProduct_sievePrimes_eq_volume z] at hgap
      linarith
    have hmass_nn : 0 ≤ (1 + b.gU) * CellSpec.volume z := mul_nonneg (by linarith) hV_pos.le
    have hhead_main : (∑ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime,
          ((x : ℝ) / 6) / (q.totient : ℝ) * (bandRow deg z defR (b :: rest) q).mass) ≤
        ((x : ℝ) / 6) * CellSpec.volume z * ordQBandMain b := by
      have heq : (∑ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime,
            ((x : ℝ) / 6) / (q.totient : ℝ) * (bandRow deg z defR (b :: rest) q).mass) =
          ((x : ℝ) / 6) * (stoppedRow (binGate deg b.K) true z).mass *
            (∑ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime, primeDensity q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
        have hqpr := (Finset.mem_filter.mp hq).2
        rw [bandRow_eq_of_mem_head _ _ _ _ _ hqI, Nat.totient_prime hqpr,
          Nat.cast_sub hqpr.one_le, Nat.cast_one]
        unfold primeDensity; ring
      rw [heq]
      rw [primeBinList_map_sum] at hBq
      have hsum_nn : 0 ≤ ∑ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime, primeDensity q :=
        Finset.sum_nonneg fun q hq => by
          have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
          unfold primeDensity
          have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
          exact div_nonneg zero_le_one (by linarith)
      have hW_nn : 0 ≤ (x : ℝ) / 6 := by positivity
      calc ((x : ℝ) / 6) * (stoppedRow (binGate deg b.K) true z).mass *
              (∑ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime, primeDensity q)
          ≤ ((x : ℝ) / 6) * ((1 + b.gU) * CellSpec.volume z) * b.Bq :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmass_le hW_nn) hBq hsum_nn (mul_nonneg hW_nn hmass_nn)
        _ = ((x : ℝ) / 6) * CellSpec.volume z * ordQBandMain b := by unfold ordQBandMain; ring
    have hhead_fee : (∑ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime,
          markedRowFee x q (bandRow deg z defR (b :: rest) q)) ≤
        ordQBandFeeNoPole h hi (x : ℝ) b + CellSpec.volume z * ordQBandFeePole (x : ℝ) b := by
      have hM0_nn : 0 ≤ b.M0 := by
        have h1 := (folded19_signedCoeff_bound deg b.K z true hz19 hh hlog_all).1
        have hnn : 0 ≤ ∑ r ∈ (stoppedRow (binGate deg b.K) true z).divisors.biUnion Nat.divisors,
            |WeightedChenRows.Folded.signedCoeff (stoppedRow (binGate deg b.K) true z).divisors
              (stoppedRow (binGate deg b.K) true z).coefficient r| * ((primitiveFamily r).card : ℝ) :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
        linarith
      have hA_pos : (0 : ℝ) < (b.A : ℝ) := by exact_mod_cast (show 0 < b.A by omega)
      have hpt : ∀ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime,
          markedRowFee x q (bandRow deg z defR (b :: rest) q) ≤
            (((max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * b.qHiLog) * b.M0 +
              (50 / 193 : ℝ) * h * b.L0) * Real.sqrt (x : ℝ)) +
            Real.exp ((b.K : ℝ) * h) * ((b.K : ℝ) * h + 1) * (hi / 4)) +
            CellSpec.volume z * (((600000 + 1 / 16 : ℝ) * (1 + b.gU) / (b.A : ℝ)) * Real.sqrt (x : ℝ)) := fun q hq => by
        have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
        have hqpr := (Finset.mem_filter.mp hq).2
        rw [bandRow_eq_of_mem_head _ _ _ _ _ hqI]
        have hfee := stoppedRow_markedRowFee_m_le deg hx hL_hi hhi4600 hqpr.pos
          (by rw [hqpr.primeFactors, Finset.card_singleton])
          (fun p hp hpz => (Nat.coprime_primes hqpr hp).mpr (by omega))
          ((Real.log_le_log (by exact_mod_cast hqpr.pos) (by exact_mod_cast hqI.2)).trans hqLog)
          hKh hz19 hh hanti hlog_all hgU hM0 hL0
        have hqphi : (b.A : ℝ) ≤ (q.totient : ℝ) := by
          rw [Nat.totient_prime hqpr]; exact_mod_cast (show b.A ≤ q - 1 by omega)
        have hdiv := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 600000 + 1 / 16) hmass_nn) hA_pos hqphi
        have hmul_sq := mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg (x : ℝ))
        have hrew : (600000 + 1 / 16 : ℝ) * ((1 + b.gU) * CellSpec.volume z) / (b.A : ℝ) * Real.sqrt (x : ℝ) =
            CellSpec.volume z * (((600000 + 1 / 16 : ℝ) * (1 + b.gU) / (b.A : ℝ)) * Real.sqrt (x : ℝ)) := by ring
        linarith
      have hsum_le := (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [primeBinList_length_eq_card] at hCq
      have hterm_nn : 0 ≤ (((max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * b.qHiLog) * b.M0 +
          (50 / 193 : ℝ) * h * b.L0) * Real.sqrt (x : ℝ)) +
          Real.exp ((b.K : ℝ) * h) * ((b.K : ℝ) * h + 1) * (hi / 4)) +
          CellSpec.volume z * (((600000 + 1 / 16 : ℝ) * (1 + b.gU) / (b.A : ℝ)) * Real.sqrt (x : ℝ)) := by
        have hL0_nn : 0 ≤ h * b.L0 := by
          have h1 := (folded19_signedCoeff_bound deg b.K z true hz19 hh hlog_all).2
          have hnn : 0 ≤ ∑ r ∈ (stoppedRow (binGate deg b.K) true z).divisors.biUnion Nat.divisors,
              |WeightedChenRows.Folded.signedCoeff (stoppedRow (binGate deg b.K) true z).divisors
                (stoppedRow (binGate deg b.K) true z).coefficient r| * ((primitiveFamily r).card : ℝ) * Real.log (r : ℝ) :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
          exact (hnn.trans h1).trans (mul_le_mul_of_nonneg_left hL0 hh)
        have hhi_nn : 0 ≤ hi := (Real.log_natCast_nonneg x).trans hL_hi
        have h1 : 0 ≤ max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * b.qHiLog) * b.M0 :=
          mul_nonneg (le_max_left _ _) hM0_nn
        have h2 : 0 ≤ (50 / 193 : ℝ) * h * b.L0 := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 50 / 193) hL0_nn]
        have h3 : 0 ≤ CellSpec.volume z * (((600000 + 1 / 16 : ℝ) * (1 + b.gU) / (b.A : ℝ)) * Real.sqrt (x : ℝ)) := by positivity
        have h4 : 0 ≤ Real.exp ((b.K : ℝ) * h) * ((b.K : ℝ) * h + 1) * (hi / 4) := by positivity
        have h5 : 0 ≤ (max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * b.qHiLog) * b.M0 +
            (50 / 193 : ℝ) * h * b.L0) * Real.sqrt (x : ℝ) :=
          mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        linarith
      exact (hsum_le.trans (mul_le_mul_of_nonneg_right hCq hterm_nn)).trans_eq (by
        unfold ordQBandFeeNoPole ordQBandFeePole; ring)
    have htail_main : (∑ q ∈ (Finset.Ioc b.B B0).filter Nat.Prime,
          ((x : ℝ) / 6) / (q.totient : ℝ) * (bandRow deg z defR (b :: rest) q).mass) =
        ∑ q ∈ (Finset.Ioc b.B B0).filter Nat.Prime,
          ((x : ℝ) / 6) / (q.totient : ℝ) * (bandRow deg z defR rest q).mass :=
      Finset.sum_congr rfl fun q hq => by
        rw [bandRow_eq_tail_of_gt _ _ _ _ _ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1]
    have htail_fee : (∑ q ∈ (Finset.Ioc b.B B0).filter Nat.Prime,
          markedRowFee x q (bandRow deg z defR (b :: rest) q)) =
        ∑ q ∈ (Finset.Ioc b.B B0).filter Nat.Prime, markedRowFee x q (bandRow deg z defR rest q) :=
      Finset.sum_congr rfl fun q hq => by
        rw [bandRow_eq_tail_of_gt _ _ _ _ _ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1]
    constructor
    · rw [sum_Ioc_primes_split hAB hB_le, htail_main, List.map_cons, List.sum_cons, mul_add]
      exact add_le_add hhead_main hih.1
    · rw [sum_Ioc_primes_split hAB hB_le, htail_fee, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add]
      linarith [hhead_fee, hih.2]
private theorem ord_sqband_list_bound {x z : ℕ} (deg : ℕ → ℕ) {h hi : ℝ}
    (hx : 4 * 10 ^ 20 ≤ x) (hL_hi : Real.log (x : ℝ) ≤ hi) (hhi4600 : hi ≤ 4600)
    (hz19 : 19 ≤ z) (hh : 0 ≤ h)
    (hanti : ((sievePrimes z).map deg).Pairwise (· ≥ ·))
    (hlog_all : ∀ p ∈ sievePrimes z, Real.log (p : ℝ) ≤ (deg p : ℝ) * h)
    (defR : ChenSections.UpperBranchWeights.DivisorRow)
    {A0 B0 : ℕ} (bs : List OrdBand) (hcov : BandsCover A0 B0 bs)
    (hval : ∀ b ∈ bs, OrdBandValid deg z h true b) :
    let S := bandRow deg z defR bs
    let W := (x : ℝ) / 6
    (∑ q ∈ (Finset.Ioc A0 B0).filter Nat.Prime, W / ((q ^ 2).totient : ℝ) * (S q).mass) ≤
      W * CellSpec.volume z * (bs.map ordSqBandMain).sum ∧
    (∑ q ∈ (Finset.Ioc A0 B0).filter Nat.Prime, markedRowFee x (q ^ 2) (S q)) ≤
      (bs.map (ordSqBandFeeNoPole h hi (x : ℝ))).sum +
      CellSpec.volume z * (bs.map (ordSqBandFeePole (x : ℝ))).sum := by
  induction bs generalizing A0 with
  | nil =>
    subst hcov; simp
  | cons b rest ih =>
    obtain ⟨rfl, hAB, hcov_rest⟩ := hcov
    have hbV := hval b List.mem_cons_self
    obtain ⟨hzA, hgU_nn, hBq, hCq, hqLog, hKh, hgU, hM0, hL0⟩ := hbV
    simp only [↓reduceIte] at hKh
    have hB_le := bandsCover_mono hcov_rest
    have hih := ih hcov_rest (fun b' hb' => hval b' (List.mem_cons_of_mem _ hb'))
    have hV_pos : 0 < CellSpec.volume z := volume_pos z
    have hmass_le : (stoppedRow (binGate deg b.K) true z).mass ≤ (1 + b.gU) * CellSpec.volume z := by
      have hgap := (binRow_mass_gaps deg b.K z).1
      rw [sieveProduct_sievePrimes_eq_volume z] at hgap
      linarith
    have hmass_nn : 0 ≤ (1 + b.gU) * CellSpec.volume z := mul_nonneg (by linarith) hV_pos.le
    have hhead_main : (∑ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime,
          ((x : ℝ) / 6) / ((q ^ 2).totient : ℝ) * (bandRow deg z defR (b :: rest) q).mass) ≤
        ((x : ℝ) / 6) * CellSpec.volume z * ordSqBandMain b := by
      have heq : (∑ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime,
            ((x : ℝ) / 6) / ((q ^ 2).totient : ℝ) * (bandRow deg z defR (b :: rest) q).mass) =
          ((x : ℝ) / 6) * (stoppedRow (binGate deg b.K) true z).mass *
            (∑ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
        rw [bandRow_eq_of_mem_head _ _ _ _ _ hqI]; ring
      rw [heq]
      have hsq_b := sum_inv_prime_sq_totient_band_le (show 2 ≤ b.A by omega) hBq
      have hsum_nn : 0 ≤ ∑ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hW_nn : 0 ≤ (x : ℝ) / 6 := by positivity
      calc ((x : ℝ) / 6) * (stoppedRow (binGate deg b.K) true z).mass *
              (∑ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ))
          ≤ ((x : ℝ) / 6) * ((1 + b.gU) * CellSpec.volume z) * (b.Bq / (b.A : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmass_le hW_nn) hsq_b hsum_nn (mul_nonneg hW_nn hmass_nn)
        _ = ((x : ℝ) / 6) * CellSpec.volume z * ordSqBandMain b := by unfold ordSqBandMain; ring
    have hhead_fee : (∑ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime,
          markedRowFee x (q ^ 2) (bandRow deg z defR (b :: rest) q)) ≤
        ordSqBandFeeNoPole h hi (x : ℝ) b + CellSpec.volume z * ordSqBandFeePole (x : ℝ) b := by
      have hM0_nn : 0 ≤ b.M0 := by
        have h1 := (folded19_signedCoeff_bound deg b.K z true hz19 hh hlog_all).1
        have hnn : 0 ≤ ∑ r ∈ (stoppedRow (binGate deg b.K) true z).divisors.biUnion Nat.divisors,
            |WeightedChenRows.Folded.signedCoeff (stoppedRow (binGate deg b.K) true z).divisors
              (stoppedRow (binGate deg b.K) true z).coefficient r| * ((primitiveFamily r).card : ℝ) :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
        linarith
      have hA_pos : (0 : ℝ) < (b.A : ℝ) * ((b.A : ℝ) - 1) := by
        have : (19 : ℝ) ≤ (b.A : ℝ) := by exact_mod_cast (show 19 ≤ b.A by omega)
        nlinarith
      have hpt : ∀ q ∈ (Finset.Ioc b.A b.B).filter Nat.Prime,
          markedRowFee x (q ^ 2) (bandRow deg z defR (b :: rest) q) ≤
            (((max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * (2 * b.qHiLog)) * b.M0 +
              (50 / 193 : ℝ) * h * b.L0) * Real.sqrt (x : ℝ)) +
            Real.exp ((b.K : ℝ) * h) * ((b.K : ℝ) * h + 1) * (hi / 4)) +
            CellSpec.volume z * (((600000 + 1 / 16 : ℝ) * (1 + b.gU) / ((b.A : ℝ) * ((b.A : ℝ) - 1))) * Real.sqrt (x : ℝ)) := fun q hq => by
        have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
        have hqpr := (Finset.mem_filter.mp hq).2
        rw [bandRow_eq_of_mem_head _ _ _ _ _ hqI]
        have hq2_log : Real.log ((q ^ 2 : ℕ) : ℝ) ≤ 2 * b.qHiLog := by
          rw [Nat.cast_pow, Real.log_pow]; norm_num
          have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpr.pos
          have hq_leR : (q : ℝ) ≤ (b.B : ℝ) := by exact_mod_cast hqI.2
          linarith [Real.log_le_log hq_posR hq_leR]
        have hfee := stoppedRow_markedRowFee_m_le deg hx hL_hi hhi4600 (pow_pos hqpr.pos 2)
          (by rw [Nat.primeFactors_pow q (by decide : 2 ≠ 0), hqpr.primeFactors, Finset.card_singleton])
          (fun p hp hpz => ((Nat.coprime_primes hqpr hp).mpr (by omega)).pow_left 2)
          hq2_log hKh hz19 hh hanti hlog_all hgU hM0 hL0
        have hqphi : (b.A : ℝ) * ((b.A : ℝ) - 1) ≤ ((q ^ 2).totient : ℝ) := by
          rw [Nat.totient_prime_pow hqpr (by decide : 0 < 2), pow_one, Nat.cast_mul,
            Nat.cast_sub hqpr.one_le, Nat.cast_one]
          have h1 : (b.A : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqI.1.le
          have h2 : (b.A : ℝ) - 1 ≤ (q : ℝ) - 1 := by linarith
          have hA1 : (0 : ℝ) ≤ (b.A : ℝ) - 1 := by
            have : (19 : ℝ) ≤ (b.A : ℝ) := by exact_mod_cast (show 19 ≤ b.A by omega)
            linarith
          exact mul_le_mul h1 h2 hA1 (by linarith)
        have hdiv := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 600000 + 1 / 16) hmass_nn) hA_pos hqphi
        have hmul_sq := mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg (x : ℝ))
        have hrew : (600000 + 1 / 16 : ℝ) * ((1 + b.gU) * CellSpec.volume z) / ((b.A : ℝ) * ((b.A : ℝ) - 1)) * Real.sqrt (x : ℝ) =
            CellSpec.volume z * (((600000 + 1 / 16 : ℝ) * (1 + b.gU) / ((b.A : ℝ) * ((b.A : ℝ) - 1))) * Real.sqrt (x : ℝ)) := by ring
        linarith
      have hsum_le := (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [primeBinList_length_eq_card] at hCq
      have hterm_nn : 0 ≤ (((max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * (2 * b.qHiLog)) * b.M0 +
          (50 / 193 : ℝ) * h * b.L0) * Real.sqrt (x : ℝ)) +
          Real.exp ((b.K : ℝ) * h) * ((b.K : ℝ) * h + 1) * (hi / 4)) +
          CellSpec.volume z * (((600000 + 1 / 16 : ℝ) * (1 + b.gU) / ((b.A : ℝ) * ((b.A : ℝ) - 1))) * Real.sqrt (x : ℝ)) := by
        have hL0_nn : 0 ≤ h * b.L0 := by
          have h1 := (folded19_signedCoeff_bound deg b.K z true hz19 hh hlog_all).2
          have hnn : 0 ≤ ∑ r ∈ (stoppedRow (binGate deg b.K) true z).divisors.biUnion Nat.divisors,
              |WeightedChenRows.Folded.signedCoeff (stoppedRow (binGate deg b.K) true z).divisors
                (stoppedRow (binGate deg b.K) true z).coefficient r| * ((primitiveFamily r).card : ℝ) * Real.log (r : ℝ) :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
          exact (hnn.trans h1).trans (mul_le_mul_of_nonneg_left hL0 hh)
        have hhi_nn : 0 ≤ hi := (Real.log_natCast_nonneg x).trans hL_hi
        have h1 : 0 ≤ max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * (2 * b.qHiLog)) * b.M0 :=
          mul_nonneg (le_max_left _ _) hM0_nn
        have h2 : 0 ≤ (50 / 193 : ℝ) * h * b.L0 := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 50 / 193) hL0_nn]
        have h3 : 0 ≤ CellSpec.volume z * (((600000 + 1 / 16 : ℝ) * (1 + b.gU) / ((b.A : ℝ) * ((b.A : ℝ) - 1))) * Real.sqrt (x : ℝ)) := by positivity
        have h4 : 0 ≤ Real.exp ((b.K : ℝ) * h) * ((b.K : ℝ) * h + 1) * (hi / 4) := by positivity
        have h5 : 0 ≤ (max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * (2 * b.qHiLog)) * b.M0 +
            (50 / 193 : ℝ) * h * b.L0) * Real.sqrt (x : ℝ) :=
          mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        linarith
      exact (hsum_le.trans (mul_le_mul_of_nonneg_right hCq hterm_nn)).trans_eq (by
        unfold ordSqBandFeeNoPole ordSqBandFeePole; ring)
    have htail_main : (∑ q ∈ (Finset.Ioc b.B B0).filter Nat.Prime,
          ((x : ℝ) / 6) / ((q ^ 2).totient : ℝ) * (bandRow deg z defR (b :: rest) q).mass) =
        ∑ q ∈ (Finset.Ioc b.B B0).filter Nat.Prime,
          ((x : ℝ) / 6) / ((q ^ 2).totient : ℝ) * (bandRow deg z defR rest q).mass :=
      Finset.sum_congr rfl fun q hq => by
        rw [bandRow_eq_tail_of_gt _ _ _ _ _ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1]
    have htail_fee : (∑ q ∈ (Finset.Ioc b.B B0).filter Nat.Prime,
          markedRowFee x (q ^ 2) (bandRow deg z defR (b :: rest) q)) =
        ∑ q ∈ (Finset.Ioc b.B B0).filter Nat.Prime, markedRowFee x (q ^ 2) (bandRow deg z defR rest q) :=
      Finset.sum_congr rfl fun q hq => by
        rw [bandRow_eq_tail_of_gt _ _ _ _ _ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1]
    constructor
    · rw [sum_Ioc_primes_split hAB hB_le, htail_main, List.map_cons, List.sum_cons, mul_add]
      exact add_le_add hhead_main hih.1
    · rw [sum_Ioc_primes_split hAB hB_le, htail_fee, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add]
      linarith [hhead_fee, hih.2]
theorem ord_triv_sq_fee_le {x A R : ℕ} {hi : ℝ} (hx : 4 * 10 ^ 20 ≤ x)
    (hL_hi : Real.log (x : ℝ) ≤ hi) (hhi4600 : hi ≤ 4600)
    (hA : 19 ≤ A) (_hAR : A ≤ R) (hR_log : 2 * Real.log (R : ℝ) ≤ 4600) :
    (∑ q ∈ (Finset.Ioc A R).filter Nat.Prime, markedRowFee x (q ^ 2) unitRow) ≤
      (((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * (R : ℝ) +
          (600000 + 1 / 16 : ℝ) / (A : ℝ)) * Real.sqrt (x : ℝ)) +
      (R : ℝ) * (hi / 4) := by
  have hL4600 : Real.log (x : ℝ) ≤ 4600 := hL_hi.trans hhi4600
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_natCast_nonneg R
  have hpt : ∀ q ∈ (Finset.Ioc A R).filter Nat.Prime,
      markedRowFee x (q ^ 2) unitRow ≤
        ((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * Real.sqrt (x : ℝ) + hi / 4) +
        (600000 + 1 / 16 : ℝ) * Real.sqrt (x : ℝ) * ((1 : ℝ) / ((q ^ 2).totient : ℝ)) := fun q hq => by
    have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    have hqpr := (Finset.mem_filter.mp hq).2
    have hlogq : Real.log (q : ℝ) ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by exact_mod_cast hqpr.pos) (by exact_mod_cast hqI.2)
    have h1 := unitRow_markedRowFee_sq_le hx hL4600 hqpr (by omega) (by linarith)
    have htot : ((q ^ 2).totient : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
      rw [Nat.totient_prime_pow hqpr (by decide : 0 < 2), pow_one, Nat.cast_mul,
        Nat.cast_sub hqpr.one_le, Nat.cast_one]
    rw [htot]
    have hrew : (600000 + 1 / 16 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) * Real.sqrt (x : ℝ) =
        (600000 + 1 / 16 : ℝ) * Real.sqrt (x : ℝ) * (1 / ((q : ℝ) * ((q : ℝ) - 1))) := by ring
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : 2 * Real.log (q : ℝ) ≤ 2 * Real.log (R : ℝ))
      (by norm_num : (0 : ℝ) ≤ 50 / 193)) (Real.sqrt_nonneg (x : ℝ))
    linarith [div_le_div_of_nonneg_right hL_hi (by norm_num : (0 : ℝ) ≤ 4), hrew]
  have hcard : (((Finset.Ioc A R).filter Nat.Prime).card : ℝ) ≤ (R : ℝ) := by
    have h1 : ((Finset.Ioc A R).filter Nat.Prime).card ≤ (Finset.Ioc A R).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Ioc] at h1
    exact_mod_cast (h1.trans (Nat.sub_le R A))
  have htele := sum_inv_prime_sq_totient_telescope (A := A) (B := R) (by omega)
  calc ∑ q ∈ (Finset.Ioc A R).filter Nat.Prime, markedRowFee x (q ^ 2) unitRow
      ≤ ∑ q ∈ (Finset.Ioc A R).filter Nat.Prime,
          (((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * Real.sqrt (x : ℝ) + hi / 4) +
            (600000 + 1 / 16 : ℝ) * Real.sqrt (x : ℝ) * ((1 : ℝ) / ((q ^ 2).totient : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = (((Finset.Ioc A R).filter Nat.Prime).card : ℝ) *
          ((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * Real.sqrt (x : ℝ) + hi / 4) +
        (600000 + 1 / 16 : ℝ) * Real.sqrt (x : ℝ) *
          (∑ q ∈ (Finset.Ioc A R).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (R : ℝ) * ((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * Real.sqrt (x : ℝ) + hi / 4) +
        (600000 + 1 / 16 : ℝ) * Real.sqrt (x : ℝ) * (1 / (A : ℝ)) := by
        have hhi_nn : 0 ≤ hi := (Real.log_natCast_nonneg x).trans hL_hi
        exact add_le_add (mul_le_mul_of_nonneg_right hcard (by positivity))
          (mul_le_mul_of_nonneg_left htele (by positivity))
    _ = _ := by ring
theorem mid_ordinary_cell_lb (H : ChenMidRange.GRH) {x z y A_triv R K_L : ℕ}
    (deg : ℕ → ℕ) {h hi V_lb gL L0_L sqTrivMain ord_lb : ℝ}
    (hx : 4 * 10 ^ 20 ≤ x) (hL_hi : Real.log (x : ℝ) ≤ hi) (hhi4600 : hi ≤ 4600)
    (hz19 : 19 ≤ z) (_hzy : z ≤ y) (hzAt : z ≤ A_triv) (hAtR : A_triv ≤ R)
    (hR_log : 2 * Real.log (R : ℝ) ≤ 4600)
    (hV_lb : V_lb ≤ CellSpec.volume z) (hV_pos : 0 < V_lb)
    (hh : 0 ≤ h) (hgL_nn : 0 ≤ gL)
    (hanti : ((sievePrimes z).map deg).Pairwise (· ≥ ·))
    (hlog_all : ∀ p ∈ sievePrimes z, Real.log (p : ℝ) ≤ (deg p : ℝ) * h)
    (hfalse_L : ∀ p ∈ sievePrimes z, 2 * deg p ≤ K_L)
    (hKL4600 : (K_L : ℝ) * h ≤ 4600)
    (hgL : gapColumn deg primeDensity K_L (sievePrimes z) (some (false, 0)) ≤ gL * CellSpec.volume z)
    (hL0_L : tailLogSum deg K_L (fun _ => 1) (headMass19 deg wSmall0) (headDeg19 deg wSmall0) false []
      (retainedWords (binGate deg K_L) false ((sievePrimes z).filter (fun p => decide (19 < p))) []) ≤ L0_L)
    (qBands sqBands : List OrdBand)
    (hqCov : BandsCover z y qBands) (hqVal : ∀ b ∈ qBands, OrdBandValid deg z h false b)
    (hsqCov : BandsCover z A_triv sqBands) (hsqVal : ∀ b ∈ sqBands, OrdBandValid deg z h true b)
    (hsqTriv : (∑ q ∈ (Finset.Ioc A_triv R).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) ≤ sqTrivMain)
    (hbudget :
      let W := (x : ℝ) / 6
      let feeL_noPole := (50 / 193 : ℝ) * h * L0_L * Real.sqrt (x : ℝ) +
        Real.exp ((K_L : ℝ) * h) * ((K_L : ℝ) * h) * (hi / 4)
      let feeL_pole := (600000 : ℝ) * (1 + gL) * Real.sqrt (x : ℝ)
      let feeQ_noPole := (qBands.map (ordQBandFeeNoPole h hi (x : ℝ))).sum
      let feeQ_pole := (qBands.map (ordQBandFeePole (x : ℝ))).sum
      let feeSq_noPole := (sqBands.map (ordSqBandFeeNoPole h hi (x : ℝ))).sum
      let feeSq_pole := (sqBands.map (ordSqBandFeePole (x : ℝ))).sum
      let feeTriv := (((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * (R : ℝ) +
          (600000 + 1 / 16 : ℝ) / (A_triv : ℝ)) * Real.sqrt (x : ℝ)) + (R : ℝ) * (hi / 4)
      let tailR := (((x : ℝ) + 2) / (4 * ((R : ℝ) - 1)) + Real.sqrt ((x : ℝ) + 2) + 1) * (hi / 4)
      let pdeb := (Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * hi) / 4 + hi / 4
      ord_lb ≤ (1 - gL) - (qBands.map ordQBandMain).sum / 2 - (sqBands.map ordSqBandMain).sum -
        sqTrivMain / V_lb - (feeL_noPole + feeQ_noPole / 2 + feeSq_noPole + feeTriv + pdeb + tailR) / (W * V_lb) -
        (feeL_pole + feeQ_pole / 2 + feeSq_pole) / W) :
    ord_lb * ((x : ℝ) / 6 * CellSpec.volume z) ≤
      ∑ p ∈ sifted x z, ordinaryWeight y (p + 2) (weight x p) := by
  let L := stoppedRow (binGate deg K_L) false z
  let U := bandRow deg z unitRow qBands
  let S := bandRow deg z unitRow sqBands
  have hmed_eq : ∀ b : ℕ, medium z b = (Finset.Ioc z b).filter Nat.Prime := fun b => by
    ext q; simp only [medium, Finset.mem_filter, Finset.mem_Ioc]
  have hU_class : ∀ q, U q = unitRow ∨ ∃ K, U q = stoppedRow (binGate deg K) true z := fun q => by
    rcases bandRow_props deg z unitRow qBands q with h | ⟨b, _, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨b.K, h⟩
  have hS_class : ∀ q, S q = unitRow ∨ ∃ K, S q = stoppedRow (binGate deg K) true z := fun q => by
    rcases bandRow_props deg z unitRow sqBands q with h | ⟨b, _, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨b.K, h⟩
  have hcop_of_gt : ∀ (q d : ℕ), q.Prime → z < q → (∀ p ∈ d.primeFactors, p ≤ z) → 0 < d → q.Coprime d := by
    intro q d hq hqz hsm hdpos
    refine hq.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have := hsm q (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hdpos.ne'⟩); omega
  have hord := ordinary_mangoldt_square_rows_of_tail H hx L U S
    (fun n _ => by convert (stoppedRow_pointwise (binGate deg K_L) z (n + 2)).1)
    (fun q _ n _ _ => by
      rcases hU_class q with h | ⟨K, h⟩
      · rw [h, unitRow_value]; split_ifs <;> norm_num
      · rw [h]; convert (stoppedRow_pointwise (binGate deg K) z (n + 2)).2)
    (fun q hq d hd => by
      have hqm := (Finset.mem_filter.mp (hmed_eq y ▸ hq))
      have hqgt := (Finset.mem_Ioc.mp hqm.1).1
      rcases hU_class q with h | ⟨K, h⟩
      · rw [h] at hd; simp only [unitRow, Finset.mem_singleton] at hd; subst hd; exact Nat.coprime_one_right q
      · rw [h] at hd
        have ha := stoppedRow_arith_gen deg K z true hh hanti hlog_all (fun hc => by simp at hc) hd
        exact hcop_of_gt q d hqm.2 hqgt ha.2.2.2.2.1 ha.2.2.2.1)
    (fun q _ n _ _ => by
      rcases hS_class q with h | ⟨K, h⟩
      · rw [h, unitRow_value]; split_ifs <;> norm_num
      · rw [h]; convert (stoppedRow_pointwise (binGate deg K) z (n + 2)).2)
    (fun q hq d hd => by
      have hqm := (Finset.mem_filter.mp (hmed_eq R ▸ hq))
      have hqgt := (Finset.mem_Ioc.mp hqm.1).1
      rcases hS_class q with h | ⟨K, h⟩
      · rw [h] at hd; simp only [unitRow, Finset.mem_singleton] at hd; subst hd; exact Nat.coprime_one_right _
      · rw [h] at hd
        have ha := stoppedRow_arith_gen deg K z true hh hanti hlog_all (fun hc => by simp at hc) hd
        exact (hcop_of_gt q d hqm.2 hqgt ha.2.2.2.2.1 ha.2.2.2.1).pow_left 2)
    (fun d hd => by
      unfold jointSupport rowSupport at hd
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hd
      rcases hd with (hdL | ⟨q, hq, d', hd', rfl⟩) | ⟨q, hq, d', hd', rfl⟩
      · exact (stoppedRow_arith_gen deg K_L z false hh hanti hlog_all (fun _ => hfalse_L) hdL).2.2.1
      · have hqm := Finset.mem_filter.mp (hmed_eq y ▸ hq)
        have hqgt := (Finset.mem_Ioc.mp hqm.1).1
        have hqodd : Odd q := hqm.2.odd_of_ne_two (by omega)
        rcases hU_class q with h | ⟨K, h⟩
        · rw [h] at hd'; simp only [unitRow, Finset.mem_singleton] at hd'; subst hd'; simpa using hqodd
        · rw [h] at hd'
          exact hqodd.mul (stoppedRow_arith_gen deg K z true hh hanti hlog_all (fun hc => by simp at hc) hd').2.2.1
      · have hqm := Finset.mem_filter.mp (hmed_eq R ▸ hq)
        have hqgt := (Finset.mem_Ioc.mp hqm.1).1
        have hqodd : Odd q := hqm.2.odd_of_ne_two (by omega)
        rcases hS_class q with h | ⟨K, h⟩
        · rw [h] at hd'; simp only [unitRow, Finset.mem_singleton] at hd'; subst hd'; simpa using hqodd.pow
        · rw [h] at hd'
          exact (hqodd.pow).mul (stoppedRow_arith_gen deg K z true hh hanti hlog_all (fun hc => by simp at hc) hd').2.2.1)
    ((((x : ℝ) + 2) / (4 * ((R : ℝ) - 1)) + Real.sqrt ((x : ℝ) + 2) + 1) * (Real.log (x : ℝ) / 4))
    (square_loss_split_sifted_parity (by omega) (by omega))
  dsimp only at hord
  have hmin : min (mangoldtFee x (jointSupport (medium z y) (medium z R) L U S)
        (jointCoeff (medium z y) (medium z R) L U S))
      (separateRowFees x (medium z y) (medium z R) L U S) ≤
      separateRowFees x (medium z y) (medium z R) L U S := min_le_right _ _
  have hL_mass : (1 - gL) * CellSpec.volume z ≤ L.mass := by
    have hgap := (binRow_mass_gaps deg K_L z).2
    rw [sieveProduct_sievePrimes_eq_volume z] at hgap
    linarith
  have hL_fee := stoppedRow_markedRowFee_m1_le deg hx hL_hi hhi4600 hz19 hh hgL_nn hanti hlog_all hfalse_L hKL4600 hgL hL0_L
  have hQ_res := ord_qband_list_bound deg hx hL_hi hhi4600 hz19 hh hanti hlog_all unitRow qBands hqCov hqVal
  have hSq_res := ord_sqband_list_bound deg hx hL_hi hhi4600 hz19 hh hanti hlog_all unitRow sqBands hsqCov hsqVal
  have hSq_triv_main : (∑ q ∈ (Finset.Ioc A_triv R).filter Nat.Prime,
        ((x : ℝ) / 6) / ((q ^ 2).totient : ℝ) * (S q).mass) ≤ ((x : ℝ) / 6) * sqTrivMain := by
    have heq : (∑ q ∈ (Finset.Ioc A_triv R).filter Nat.Prime,
          ((x : ℝ) / 6) / ((q ^ 2).totient : ℝ) * (S q).mass) =
        ((x : ℝ) / 6) * (∑ q ∈ (Finset.Ioc A_triv R).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hSeq : S q = unitRow := bandRow_eq_default_of_gt deg z unitRow hsqCov hgt
      rw [hSeq, unitRow_mass]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hsqTriv (by positivity)
  have hSq_triv_fee : (∑ q ∈ (Finset.Ioc A_triv R).filter Nat.Prime, markedRowFee x (q ^ 2) (S q)) ≤
      (((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * (R : ℝ) +
          (600000 + 1 / 16 : ℝ) / (A_triv : ℝ)) * Real.sqrt (x : ℝ)) + (R : ℝ) * (hi / 4) := by
    have heq : (∑ q ∈ (Finset.Ioc A_triv R).filter Nat.Prime, markedRowFee x (q ^ 2) (S q)) =
        ∑ q ∈ (Finset.Ioc A_triv R).filter Nat.Prime, markedRowFee x (q ^ 2) unitRow :=
      Finset.sum_congr rfl fun q hq => by
        rw [show S q = unitRow from bandRow_eq_default_of_gt deg z unitRow hsqCov
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1]
    rw [heq]
    exact ord_triv_sq_fee_le hx hL_hi hhi4600 (by omega) hAtR hR_log
  have hP_main : (∑ q ∈ medium z R, ((x : ℝ) / 6) / ((q ^ 2).totient : ℝ) * (S q).mass) ≤
      ((x : ℝ) / 6) * CellSpec.volume z * (sqBands.map ordSqBandMain).sum + ((x : ℝ) / 6) * sqTrivMain := by
    rw [hmed_eq R, sum_Ioc_primes_split hzAt hAtR]
    exact add_le_add hSq_res.1 hSq_triv_main
  have hP_fee : (∑ q ∈ medium z R, markedRowFee x (q ^ 2) (S q)) ≤
      (sqBands.map (ordSqBandFeeNoPole h hi (x : ℝ))).sum +
      CellSpec.volume z * (sqBands.map (ordSqBandFeePole (x : ℝ))).sum +
      ((((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * (R : ℝ) +
          (600000 + 1 / 16 : ℝ) / (A_triv : ℝ)) * Real.sqrt (x : ℝ)) + (R : ℝ) * (hi / 4)) := by
    rw [hmed_eq R, sum_Ioc_primes_split hzAt hAtR]
    exact add_le_add hSq_res.2 hSq_triv_fee
  have htail_le : (((x : ℝ) + 2) / (4 * ((R : ℝ) - 1)) + Real.sqrt ((x : ℝ) + 2) + 1) * (Real.log (x : ℝ) / 4) ≤
      (((x : ℝ) + 2) / (4 * ((R : ℝ) - 1)) + Real.sqrt ((x : ℝ) + 2) + 1) * (hi / 4) := by
    have hR1 : (0 : ℝ) < (R : ℝ) - 1 := by
      have : (19 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 19 ≤ R by omega)
      linarith
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_hi (by norm_num)) (by positivity)
  have hpdeb_le : powerDebit x ≤ (Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * hi) / 4 + hi / 4 := by
    unfold powerDebit
    have hw2 := (weight_bounds (x := x) (p := 2) (by omega) (by omega)).2
    have h1 := mul_le_mul_of_nonneg_left hL_hi
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg (Nat.cast_nonneg x) (1 / 3 : ℝ)))
    linarith
  have hW_pos : (0 : ℝ) < (x : ℝ) / 6 := by positivity
  have hV_pos' : 0 < CellSpec.volume z := hV_pos.trans_le hV_lb
  have hWV_pos : 0 < ((x : ℝ) / 6) * CellSpec.volume z := mul_pos hW_pos hV_pos'
  have hWV_lb_pos : 0 < ((x : ℝ) / 6) * V_lb := mul_pos hW_pos hV_pos
  have hWV_le : ((x : ℝ) / 6) * V_lb ≤ ((x : ℝ) / 6) * CellSpec.volume z :=
    mul_le_mul_of_nonneg_left hV_lb hW_pos.le
  have hsqT_nn : 0 ≤ sqTrivMain :=
    (Finset.sum_nonneg fun _ _ => by positivity).trans hsqTriv
  have hdiv_sq : ((x : ℝ) / 6) * sqTrivMain ≤ (sqTrivMain / V_lb) * (((x : ℝ) / 6) * CellSpec.volume z) := by
    have h1 : sqTrivMain ≤ (sqTrivMain / V_lb) * CellSpec.volume z := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hV_pos]; exact mul_le_mul_of_nonneg_left hV_lb hsqT_nn
    have := mul_le_mul_of_nonneg_left h1 hW_pos.le
    linarith
  have hhi_nn : 0 ≤ hi := (Real.log_natCast_nonneg x).trans hL_hi
  have hR1_pos : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (19 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 19 ≤ R by omega)
    linarith
  have hfold_L := folded19_signedCoeff_bound deg K_L z false hz19 hh hlog_all
  have hhL0_L_nn : 0 ≤ h * L0_L :=
    (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg _)).trans (hfold_L.2.trans (mul_le_mul_of_nonneg_left hL0_L hh))
  have hfeeL_nn : 0 ≤ (50 / 193 : ℝ) * h * L0_L * Real.sqrt (x : ℝ) +
      Real.exp ((K_L : ℝ) * h) * ((K_L : ℝ) * h) * (hi / 4) := by
    have h1 : 0 ≤ (50 / 193 : ℝ) * h * L0_L := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 50 / 193) hhL0_L_nn]
    have h3 : 0 ≤ (50 / 193 : ℝ) * h * L0_L * Real.sqrt (x : ℝ) := mul_nonneg h1 (Real.sqrt_nonneg _)
    have h4 : 0 ≤ Real.exp ((K_L : ℝ) * h) * ((K_L : ℝ) * h) * (hi / 4) := by positivity
    linarith
  have hlist_nn : ∀ (L' : List ℝ), (∀ v ∈ L', 0 ≤ v) → 0 ≤ L'.sum := fun L' hL' => by
    induction L' with
    | nil => simp
    | cons a t ih => simp only [List.sum_cons]; exact add_nonneg (hL' a List.mem_cons_self) (ih fun v hv => hL' v (List.mem_cons_of_mem _ hv))
  have hfeeQ_nn : 0 ≤ (qBands.map (ordQBandFeeNoPole h hi (x : ℝ))).sum := by
    refine hlist_nn _ fun v hv => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    obtain ⟨_, _, _, hCq, _, _, _, hM0b, hL0b⟩ := hqVal b hb
    have hfb := folded19_signedCoeff_bound deg b.K z true hz19 hh hlog_all
    have hMb_nn : 0 ≤ b.M0 := (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)).trans (hfb.1.trans hM0b)
    have hLb_nn : 0 ≤ h * b.L0 := (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg _)).trans (hfb.2.trans (mul_le_mul_of_nonneg_left hL0b hh))
    have hCq_nn : 0 ≤ b.Cq := (Nat.cast_nonneg _).trans hCq
    unfold ordQBandFeeNoPole
    have h1 : 0 ≤ max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * b.qHiLog) * b.M0 := mul_nonneg (le_max_left _ _) hMb_nn
    have h2 : 0 ≤ (50 / 193 : ℝ) * h * b.L0 := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 50 / 193) hLb_nn]
    have h4 : 0 ≤ Real.exp ((b.K : ℝ) * h) * ((b.K : ℝ) * h + 1) * (hi / 4) := by positivity
    exact mul_nonneg hCq_nn (add_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) h4)
  have hfeeSq_nn : 0 ≤ (sqBands.map (ordSqBandFeeNoPole h hi (x : ℝ))).sum := by
    refine hlist_nn _ fun v hv => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    obtain ⟨_, _, _, hCq, _, _, _, hM0b, hL0b⟩ := hsqVal b hb
    have hfb := folded19_signedCoeff_bound deg b.K z true hz19 hh hlog_all
    have hMb_nn : 0 ≤ b.M0 := (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)).trans (hfb.1.trans hM0b)
    have hLb_nn : 0 ≤ h * b.L0 := (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg _)).trans (hfb.2.trans (mul_le_mul_of_nonneg_left hL0b hh))
    have hCq_nn : 0 ≤ b.Cq := (Nat.cast_nonneg _).trans hCq
    unfold ordSqBandFeeNoPole
    have h1 : 0 ≤ max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * (2 * b.qHiLog)) * b.M0 := mul_nonneg (le_max_left _ _) hMb_nn
    have h2 : 0 ≤ (50 / 193 : ℝ) * h * b.L0 := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 50 / 193) hLb_nn]
    have h4 : 0 ≤ Real.exp ((b.K : ℝ) * h) * ((b.K : ℝ) * h + 1) * (hi / 4) := by positivity
    exact mul_nonneg hCq_nn (add_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) h4)
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_natCast_nonneg R
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hfeeTriv_nn : 0 ≤ (((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * (R : ℝ) +
      (600000 + 1 / 16 : ℝ) / (A_triv : ℝ)) * Real.sqrt (x : ℝ)) + (R : ℝ) * (hi / 4) := by positivity
  have hpdeb_nn : 0 ≤ (Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * hi) / 4 + hi / 4 := by positivity
  have htailR_nn : 0 ≤ (((x : ℝ) + 2) / (4 * ((R : ℝ) - 1)) + Real.sqrt ((x : ℝ) + 2) + 1) * (hi / 4) := by positivity
  set Fnp : ℝ := ((50 / 193 : ℝ) * h * L0_L * Real.sqrt (x : ℝ) +
        Real.exp ((K_L : ℝ) * h) * ((K_L : ℝ) * h) * (hi / 4)) +
      (qBands.map (ordQBandFeeNoPole h hi (x : ℝ))).sum / 2 +
      (sqBands.map (ordSqBandFeeNoPole h hi (x : ℝ))).sum +
      ((((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * (R : ℝ) +
          (600000 + 1 / 16 : ℝ) / (A_triv : ℝ)) * Real.sqrt (x : ℝ)) + (R : ℝ) * (hi / 4)) +
      ((Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * hi) / 4 + hi / 4) +
      (((x : ℝ) + 2) / (4 * ((R : ℝ) - 1)) + Real.sqrt ((x : ℝ) + 2) + 1) * (hi / 4)
  set Fpole : ℝ := (600000 : ℝ) * (1 + gL) * Real.sqrt (x : ℝ) +
      (qBands.map (ordQBandFeePole (x : ℝ))).sum / 2 +
      (sqBands.map (ordSqBandFeePole (x : ℝ))).sum
  have hFnp_nn : 0 ≤ Fnp := by dsimp only [Fnp]; linarith
  dsimp only at hbudget
  have hmul_b := mul_le_mul_of_nonneg_right hbudget hWV_pos.le
  rw [hmed_eq y] at hord hmin
  have hmin' : min (mangoldtFee x (jointSupport ((Finset.Ioc z y).filter Nat.Prime) (medium z R) L U S)
        (jointCoeff ((Finset.Ioc z y).filter Nat.Prime) (medium z R) L U S))
      (separateRowFees x ((Finset.Ioc z y).filter Nat.Prime) (medium z R) L U S) ≤
      markedRowFee x 1 L + (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime, markedRowFee x q (U q)) / 2 +
        ∑ q ∈ medium z R, markedRowFee x (q ^ 2) (S q) := hmin
  have hQ_m := hQ_res.1
  have hQ_f := hQ_res.2
  have hL_m := mul_le_mul_of_nonneg_left hL_mass hW_pos.le
  have hfee_ratio : Fnp ≤ (Fnp / (((x : ℝ) / 6) * V_lb)) * (((x : ℝ) / 6) * CellSpec.volume z) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hWV_lb_pos]
    exact mul_le_mul_of_nonneg_left hWV_le hFnp_nn
  have hpole_eq : (Fpole / ((x : ℝ) / 6)) * (((x : ℝ) / 6) * CellSpec.volume z) = CellSpec.volume z * Fpole := by
    field_simp [hW_pos.ne']
  have hmul_b' : ord_lb * (((x : ℝ) / 6) * CellSpec.volume z) ≤
      ((x : ℝ) / 6) * ((1 - gL) * CellSpec.volume z) -
      (((x : ℝ) / 6) * CellSpec.volume z * (qBands.map ordQBandMain).sum) / 2 -
      ((x : ℝ) / 6) * CellSpec.volume z * (sqBands.map ordSqBandMain).sum -
      (sqTrivMain / V_lb) * (((x : ℝ) / 6) * CellSpec.volume z) -
      (Fnp / (((x : ℝ) / 6) * V_lb)) * (((x : ℝ) / 6) * CellSpec.volume z) -
      CellSpec.volume z * Fpole := by
    rw [← hpole_eq]
    refine hmul_b.trans_eq ?_; dsimp only [Fnp, Fpole]; ring
  dsimp only [U, S] at hord hmin' hP_main hP_fee
  have hL_fee' : markedRowFee x 1 L ≤
      ((50 / 193 : ℝ) * h * L0_L * Real.sqrt (x : ℝ) +
        Real.exp ((K_L : ℝ) * h) * ((K_L : ℝ) * h) * (hi / 4)) +
      CellSpec.volume z * ((600000 : ℝ) * (1 + gL) * Real.sqrt (x : ℝ)) := by
    refine hL_fee.trans_eq ?_; ring
  have hsep_le :
      (markedRowFee x 1 L + (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime, markedRowFee x q (bandRow deg z unitRow qBands q)) / 2 +
        ∑ q ∈ medium z R, markedRowFee x (q ^ 2) (bandRow deg z unitRow sqBands q)) +
      powerDebit x +
      (((x : ℝ) + 2) / (4 * ((R : ℝ) - 1)) + Real.sqrt ((x : ℝ) + 2) + 1) * (Real.log (x : ℝ) / 4) ≤
      Fnp + CellSpec.volume z * Fpole := by
    have hVfp : CellSpec.volume z * Fpole =
        CellSpec.volume z * ((600000 : ℝ) * (1 + gL) * Real.sqrt (x : ℝ)) +
        CellSpec.volume z * (qBands.map (ordQBandFeePole (x : ℝ))).sum / 2 +
        CellSpec.volume z * (sqBands.map (ordSqBandFeePole (x : ℝ))).sum := by
      dsimp only [Fpole]; ring
    dsimp only [Fnp]
    linarith only [hL_fee', hQ_f, hP_fee, hpdeb_le, htail_le, hVfp]
  linarith only [hord, hmin', hsep_le, hL_m, hQ_m, hP_main, hdiv_sq, hfee_ratio, hmul_b']
end MidZoneOrdCell
namespace MidZoneSwCell
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open ChenSections.UpperMassProof ChenSections.PrimitiveCharacters
open SwitchedMainTermProto SwitchedFold19Proto SwitchedSourceAndSieveProto SwitchedPrincipalAssemblyProto
open SwitchedMasterGlueProto SwitchedPrincipalBridgeProto SwitchedCertCoreProto
open MidZoneBinBounds MidZoneAnalytic
open scoped BigOperators Classical
noncomputable def P_rem_ub (u : ℝ) : ℝ :=
  5 / (36 * u ^ 2) + 19 / (108 * u ^ 3) + 23 / (54 * u ^ 4) +
    (52 / 375 : ℝ) * u * Real.exp (-(1 / 2 : ℝ) * u) + 4 * Real.exp (-2 * (u - 8))
noncomputable def Q_rem_ub (u : ℝ) : ℝ :=
  (107 / 750 : ℝ) * u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u) + 4 * Real.exp (-2 * (u - 8))
private theorem mul_exp_neg_half_anti_sw {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * Real.exp (-(1 / 2 : ℝ) * b) ≤ a * Real.exp (-(1 / 2 : ℝ) * a) := by
  have ha0 : 0 < a := by linarith
  have hexp : 1 + (b - a) / 2 ≤ Real.exp ((b - a) / 2) := by linarith [Real.add_one_le_exp ((b - a) / 2)]
  have hstep : b ≤ a * Real.exp ((b - a) / 2) :=
    (by nlinarith : b ≤ a * (1 + (b - a) / 2)).trans (mul_le_mul_of_nonneg_left hexp ha0.le)
  refine (mul_le_mul_of_nonneg_right hstep (Real.exp_pos (-(1 / 2 : ℝ) * b)).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
private theorem sq_mul_exp_neg_half_anti_sw {a b : ℝ} (ha : 4 ≤ a) (hab : a ≤ b) :
    b ^ 2 * Real.exp (-(1 / 2 : ℝ) * b) ≤ a ^ 2 * Real.exp (-(1 / 2 : ℝ) * a) := by
  have h1 : b * Real.exp (-(1 / 4 : ℝ) * b) ≤ a * Real.exp (-(1 / 4 : ℝ) * a) := by
    have ha0 : 0 < a := by linarith
    have hexp : 1 + (b - a) / 4 ≤ Real.exp ((b - a) / 4) := by linarith [Real.add_one_le_exp ((b - a) / 4)]
    have hstep : b ≤ a * Real.exp ((b - a) / 4) :=
      (by nlinarith : b ≤ a * (1 + (b - a) / 4)).trans (mul_le_mul_of_nonneg_left hexp ha0.le)
    refine (mul_le_mul_of_nonneg_right hstep (Real.exp_pos (-(1 / 4 : ℝ) * b)).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.exp_pos _).le) h1 2
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hsq
  convert hsq using 2 <;> congr 1 <;> ring
theorem P_rem_ub_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ P_rem_ub u := by
  unfold P_rem_ub; positivity
theorem Q_rem_ub_nonneg {u : ℝ} : 0 ≤ Q_rem_ub u := by
  unfold Q_rem_ub; positivity
theorem P_rem_ub_anti {a b : ℝ} (ha : 16 ≤ a) (hab : a ≤ b) : P_rem_ub b ≤ P_rem_ub a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  unfold P_rem_ub
  have h2 : 5 / (36 * b ^ 2) ≤ 5 / (36 * a ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have h3 : 19 / (108 * b ^ 3) ≤ 19 / (108 * a ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le hab 3) (by norm_num))
  have h4 : 23 / (54 * b ^ 4) ≤ 23 / (54 * a ^ 4) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le hab 4) (by norm_num))
  have h5 : (52 / 375 : ℝ) * b * Real.exp (-(1 / 2 : ℝ) * b) ≤ (52 / 375 : ℝ) * a * Real.exp (-(1 / 2 : ℝ) * a) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_exp_neg_half_anti_sw (by linarith) hab) (by norm_num)
  have h6 : 4 * Real.exp (-2 * (b - 8)) ≤ 4 * Real.exp (-2 * (a - 8)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  linarith
theorem Q_rem_ub_anti {a b : ℝ} (ha : 16 ≤ a) (hab : a ≤ b) : Q_rem_ub b ≤ Q_rem_ub a := by
  unfold Q_rem_ub
  have h1 : (107 / 750 : ℝ) * b ^ 2 * Real.exp (-(1 / 2 : ℝ) * b) ≤
      (107 / 750 : ℝ) * a ^ 2 * Real.exp (-(1 / 2 : ℝ) * a) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sq_mul_exp_neg_half_anti_sw (by linarith) hab) (by norm_num)
  have h2 : 4 * Real.exp (-2 * (b - 8)) ≤ 4 * Real.exp (-2 * (a - 8)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  linarith
theorem normPk_diff_le_inv_add_Prem {u : ℝ} (hu : 16 ≤ u) :
    normPkHi u 1 - normPkLo u 2 ≤ 1 / (6 * u) + P_rem_ub u := by
  have hu0 : 0 < u := by linarith
  have hexp32 : Real.exp (-3 * (u - 8)) ≤ Real.exp (-2 * (u - 8)) := Real.exp_le_exp.mpr (by linarith)
  unfold normPkHi normPkLo P_rem_ub
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  have hpoly : (1 + 1 / (2 * u) + 2 / (2 * u) ^ 2) / (2 * u) + 8 / (2 * u) ^ 4 -
      ((1 + 1 / (3 * u) + 2 / (3 * u) ^ 2) / (3 * u) + 6 / (3 * u) ^ 4) =
      1 / (6 * u) + 5 / (36 * u ^ 2) + 19 / (108 * u ^ 3) + 23 / (54 * u ^ 4) := by
    field_simp [hu0.ne']; ring
  linarith [hpoly, hexp32]
theorem normQk_diff_le_sixth_add_Qrem {u : ℝ} (hu : 16 ≤ u) :
    normQkHi u 1 - normQkLo u 2 ≤ 1 / 6 + Q_rem_ub u := by
  have hexp32 : Real.exp (-3 * (u - 8)) ≤ Real.exp (-2 * (u - 8)) := Real.exp_le_exp.mpr (by linarith)
  unfold normQkHi normQkLo Q_rem_ub
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  linarith [hexp32]
theorem six_logx_twinMomentUpper_le {logx c c_hi u_min hi : ℝ}
    (humin16 : 16 ≤ u_min) (hc_nn : 0 ≤ c) (hc_le : c ≤ c_hi)
    (humin_le : u_min ≤ logx - c) (hlogx_hi : logx ≤ hi) :
    6 * logx * twinMomentUpper (logx - c) hi ≤
      (1 + c_hi / u_min) + 6 * hi * (P_rem_ub u_min * (1 - u_min / hi) + Q_rem_ub u_min / hi) := by
  set u := logx - c
  have hu16 : 16 ≤ u := humin16.trans humin_le
  have hu0 : 0 < u := by linarith
  have humin0 : 0 < u_min := by linarith
  have hlogx0 : 0 < logx := by linarith
  have hhi0 : 0 < hi := by linarith
  have hu_le_hi : u ≤ hi := by linarith
  have h1u_nn : 0 ≤ 1 - u / hi := sub_nonneg.mpr ((div_le_one hhi0).mpr hu_le_hi)
  have h1u_le : 1 - u / hi ≤ 1 - u_min / hi := sub_le_sub_left (div_le_div_of_nonneg_right humin_le hhi0.le) 1
  have hP := (normPk_diff_le_inv_add_Prem hu16).trans
    (add_le_add le_rfl (P_rem_ub_anti humin16 humin_le))
  have hQ := (normQk_diff_le_sixth_add_Qrem hu16).trans
    (add_le_add le_rfl (Q_rem_ub_anti humin16 humin_le))
  have htmu : twinMomentUpper u hi ≤ 1 / (6 * u) + P_rem_ub u_min * (1 - u_min / hi) + Q_rem_ub u_min / hi := by
    unfold twinMomentUpper
    have h1 := mul_le_mul_of_nonneg_right hP h1u_nn
    have h2 := div_le_div_of_nonneg_right hQ hhi0.le
    have hP_nn := P_rem_ub_nonneg humin0
    have h3 : P_rem_ub u_min * (1 - u / hi) ≤ P_rem_ub u_min * (1 - u_min / hi) :=
      mul_le_mul_of_nonneg_left h1u_le hP_nn
    have hcancel : (1 / (6 * u)) * (1 - u / hi) + (1 / 6) / hi = 1 / (6 * u) := by
      field_simp [hu0.ne', hhi0.ne']; ring
    have hdist : (1 / (6 * u) + P_rem_ub u_min) * (1 - u / hi) + (1 / 6 + Q_rem_ub u_min) / hi =
        ((1 / (6 * u)) * (1 - u / hi) + (1 / 6) / hi) + P_rem_ub u_min * (1 - u / hi) + Q_rem_ub u_min / hi := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left htmu (by positivity : (0 : ℝ) ≤ 6 * logx)
  have hmain_eq : 6 * logx * (1 / (6 * u)) = 1 + c / u := by
    have : logx = u + c := by dsimp [u]; ring
    rw [this]; field_simp [hu0.ne']
  have hmain_le : 1 + c / u ≤ 1 + c_hi / u_min := by
    have h1 : c / u ≤ c / u_min := div_le_div_of_nonneg_left hc_nn humin0 humin_le
    have h2 : c / u_min ≤ c_hi / u_min := div_le_div_of_nonneg_right hc_le humin0.le
    linarith
  have hrem_nn : 0 ≤ P_rem_ub u_min * (1 - u_min / hi) + Q_rem_ub u_min / hi := by
    have hP_nn := P_rem_ub_nonneg humin0
    have hQ_nn : 0 ≤ Q_rem_ub u_min := Q_rem_ub_nonneg
    have h1m_nn : 0 ≤ 1 - u_min / hi := sub_nonneg.mpr ((div_le_one hhi0).mpr (humin_le.trans hu_le_hi))
    positivity
  have hrem_le : 6 * logx * (P_rem_ub u_min * (1 - u_min / hi) + Q_rem_ub u_min / hi) ≤
      6 * hi * (P_rem_ub u_min * (1 - u_min / hi) + Q_rem_ub u_min / hi) :=
    mul_le_mul_of_nonneg_right (by linarith) hrem_nn
  linarith
noncomputable def errPkReal (t : ℝ) (k : ℕ) : ℝ :=
  (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * t / 25 * Real.exp (-(1 / 2 : ℝ) * t) +
    2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8))
noncomputable def errQkReal (t : ℝ) (k : ℕ) : ℝ :=
  (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * t ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * t) +
    2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8))
noncomputable def normPkLoBoxLB (r_lo r_hi : ℝ) : ℝ :=
  let d := 2 * r_hi
  (1 + 1 / d + 2 / d ^ 2) / d + 6 / d ^ 4 - errPkReal r_lo 1
noncomputable def twinPrefixBoxLB (r_lo r_hi u_min u_hi hi : ℝ) : ℝ :=
  let e1 := Real.exp (r_lo - u_hi)
  let e2 := Real.exp (min 0 (r_hi - u_min))
  let pA := normPkLoBoxLB r_lo r_hi
  let pB := normPkHi r_lo 2
  let qA := normQkLo r_lo 1
  let qB := normQkHi r_lo 2
  let plain := max 0 (min (e1 ^ 2 * (pA - e1 * pB)) (e2 ^ 2 * (pA - e2 * pB)))
  let logged := max 0 (min (e1 ^ 2 * (qA - e1 * qB)) (e2 ^ 2 * (qA - e2 * qB)))
  plain * max 0 (1 - u_hi / hi) + logged / hi
private theorem errPkReal_anti {a b : ℝ} {k : ℕ} (ha : 16 ≤ a) (hab : a ≤ b) :
    errPkReal b k ≤ errPkReal a k := by
  unfold errPkReal
  have hc_nn : 0 ≤ (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) / 25 := by positivity
  have h1 : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * b / 25 * Real.exp (-(1 / 2 : ℝ) * b) ≤
      (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * a / 25 * Real.exp (-(1 / 2 : ℝ) * a) := by
    have hrew1 : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * b / 25 * Real.exp (-(1 / 2 : ℝ) * b) =
        ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) / 25) * (b * Real.exp (-(1 / 2 : ℝ) * b)) := by ring
    have hrew2 : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * a / 25 * Real.exp (-(1 / 2 : ℝ) * a) =
        ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) / 25) * (a * Real.exp (-(1 / 2 : ℝ) * a)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left (mul_exp_neg_half_anti_sw (by linarith) hab) hc_nn
  have h2 : 2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (b - 8)) ≤ 2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (a - 8)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith
private theorem errQkReal_anti {a b : ℝ} {k : ℕ} (ha : 16 ≤ a) (hab : a ≤ b) :
    errQkReal b k ≤ errQkReal a k := by
  unfold errQkReal
  have hc_nn : 0 ≤ (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) / 25 := by positivity
  have h1 : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * b ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * b) ≤
      (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * a ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * a) := by
    have hrew1 : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * b ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * b) =
        ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) / 25) * (b ^ 2 * Real.exp (-(1 / 2 : ℝ) * b)) := by ring
    have hrew2 : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * a ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * a) =
        ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) / 25) * (a ^ 2 * Real.exp (-(1 / 2 : ℝ) * a)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left (sq_mul_exp_neg_half_anti_sw (by linarith) hab) hc_nn
  have h2 : 2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (b - 8)) ≤ 2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (a - 8)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith
theorem twinPrefixBoxLB_sound {r_lo r_hi u_min u_hi hi r u : ℝ}
    (hr16 : 16 ≤ r_lo) (hr_lo : r_lo ≤ r) (hr_hi : r ≤ r_hi)
    (hru : r ≤ u) (hu_min : u_min ≤ u) (hu_hi : u ≤ u_hi) (hu_le_hi : u ≤ hi) (hhi : 0 < hi) :
    twinPrefixBoxLB r_lo r_hi u_min u_hi hi ≤ twinPrefixLowerAt r u hi := by
  have hr0 : 0 < r := by linarith
  have hrhi0 : 0 < r_hi := by linarith
  have hrlo0 : 0 < r_lo := by linarith
  have hpA : normPkLoBoxLB r_lo r_hi ≤ normPkLo r 1 := by
    unfold normPkLoBoxLB normPkLo errPkReal
    have herr := errPkReal_anti (k := 1) hr16 hr_lo
    unfold errPkReal at herr
    have hd_le : 2 * r ≤ 2 * r_hi := by linarith
    have hd0 : 0 < 2 * r := by linarith
    have h1 : 1 / (2 * r_hi) ≤ 1 / (2 * r) := one_div_le_one_div_of_le hd0 hd_le
    have h2 : 2 / (2 * r_hi) ^ 2 ≤ 2 / (2 * r) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h3 : (1 + 1 / (2 * r_hi) + 2 / (2 * r_hi) ^ 2) / (2 * r_hi) ≤
        (1 + 1 / (2 * r) + 2 / (2 * r) ^ 2) / (2 * r) :=
      div_le_div₀ (by positivity) (by linarith) hd0 hd_le
    have h4 : 6 / (2 * r_hi) ^ 4 ≤ 6 / (2 * r) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hd0.le hd_le 4)
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at herr ⊢
    linarith
  have hpB : normPkHi r 2 ≤ normPkHi r_lo 2 := by
    unfold normPkHi
    have herr := errPkReal_anti (k := 2) hr16 hr_lo
    unfold errPkReal at herr
    have hd_le : 3 * r_lo ≤ 3 * r := by linarith
    have hd0 : 0 < 3 * r_lo := by linarith
    have h1 : 1 / (3 * r) ≤ 1 / (3 * r_lo) := one_div_le_one_div_of_le hd0 hd_le
    have h2 : 2 / (3 * r) ^ 2 ≤ 2 / (3 * r_lo) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h3 : (1 + 1 / (3 * r) + 2 / (3 * r) ^ 2) / (3 * r) ≤
        (1 + 1 / (3 * r_lo) + 2 / (3 * r_lo) ^ 2) / (3 * r_lo) :=
      div_le_div₀ (by positivity) (by linarith) hd0 hd_le
    have h4 : 8 / (3 * r) ^ 4 ≤ 8 / (3 * r_lo) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hd0.le hd_le 4)
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at herr ⊢
    linarith
  have hqA : normQkLo r_lo 1 ≤ normQkLo r 1 := by
    unfold normQkLo
    have herr := errQkReal_anti (k := 1) hr16 hr_lo
    unfold errQkReal at herr
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at herr ⊢
    linarith
  have hqB : normQkHi r 2 ≤ normQkHi r_lo 2 := by
    unfold normQkHi
    have herr := errQkReal_anti (k := 2) hr16 hr_lo
    unfold errQkReal at herr
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at herr ⊢
    linarith
  have hpB_nn : 0 ≤ normPkHi r_lo 2 := by unfold normPkHi; positivity
  have hqB_nn : 0 ≤ normQkHi r_lo 2 := by unfold normQkHi; positivity
  set e := Real.exp (r - u)
  set e1 := Real.exp (r_lo - u_hi)
  set e2 := Real.exp (min 0 (r_hi - u_min))
  have he1_le : e1 ≤ e := Real.exp_le_exp.mpr (by linarith)
  have he_le2 : e ≤ e2 := Real.exp_le_exp.mpr (le_min (by linarith) (by linarith))
  have hcub_p : min (e1 ^ 2 * (normPkLoBoxLB r_lo r_hi - e1 * normPkHi r_lo 2))
        (e2 ^ 2 * (normPkLoBoxLB r_lo r_hi - e2 * normPkHi r_lo 2)) ≤
      e ^ 2 * (normPkLo r 1 - e * normPkHi r 2) := by
    have hc := cubic_min_at_endpoints hpB_nn (Real.exp_pos _).le he1_le he_le2
      (A := normPkLoBoxLB r_lo r_hi)
    have hrew1 : e1 ^ 2 * (normPkLoBoxLB r_lo r_hi - e1 * normPkHi r_lo 2) =
        e1 ^ 2 * (normPkLoBoxLB r_lo r_hi - normPkHi r_lo 2 * e1) := by ring
    have hrew2 : e2 ^ 2 * (normPkLoBoxLB r_lo r_hi - e2 * normPkHi r_lo 2) =
        e2 ^ 2 * (normPkLoBoxLB r_lo r_hi - normPkHi r_lo 2 * e2) := by ring
    have hrew3 : e ^ 2 * (normPkLoBoxLB r_lo r_hi - normPkHi r_lo 2 * e) =
        e ^ 2 * (normPkLoBoxLB r_lo r_hi - e * normPkHi r_lo 2) := by ring
    rw [hrew1, hrew2]; refine hc.trans ?_; rw [hrew3]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg e)
    have he_nn : 0 ≤ e := (Real.exp_pos _).le
    nlinarith
  have hcub_q : min (e1 ^ 2 * (normQkLo r_lo 1 - e1 * normQkHi r_lo 2))
        (e2 ^ 2 * (normQkLo r_lo 1 - e2 * normQkHi r_lo 2)) ≤
      e ^ 2 * (normQkLo r 1 - e * normQkHi r 2) := by
    have hc := cubic_min_at_endpoints hqB_nn (Real.exp_pos _).le he1_le he_le2
      (A := normQkLo r_lo 1)
    have hrew1 : e1 ^ 2 * (normQkLo r_lo 1 - e1 * normQkHi r_lo 2) =
        e1 ^ 2 * (normQkLo r_lo 1 - normQkHi r_lo 2 * e1) := by ring
    have hrew2 : e2 ^ 2 * (normQkLo r_lo 1 - e2 * normQkHi r_lo 2) =
        e2 ^ 2 * (normQkLo r_lo 1 - normQkHi r_lo 2 * e2) := by ring
    have hrew3 : e ^ 2 * (normQkLo r_lo 1 - normQkHi r_lo 2 * e) =
        e ^ 2 * (normQkLo r_lo 1 - e * normQkHi r_lo 2) := by ring
    rw [hrew1, hrew2]; refine hc.trans ?_; rw [hrew3]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg e)
    have he_nn : 0 ≤ e := (Real.exp_pos _).le
    nlinarith
  have h1u_le : max 0 (1 - u_hi / hi) ≤ 1 - u / hi := by
    by_cases hle : u_hi ≤ hi
    · rw [max_eq_right (sub_nonneg.mpr ((div_le_one hhi).mpr hle))]
      exact sub_le_sub_left (div_le_div_of_nonneg_right hu_hi hhi.le) 1
    · rw [max_eq_left (sub_nonpos.mpr ((one_le_div hhi).mpr (by linarith)))]
      exact sub_nonneg.mpr ((div_le_one hhi).mpr hu_le_hi)
  unfold twinPrefixBoxLB twinPrefixLowerAt
  have hp_le := max_le_max (le_refl (0 : ℝ)) hcub_p
  have hq_le := max_le_max (le_refl (0 : ℝ)) hcub_q
  have ht1 : max 0 (min (e1 ^ 2 * (normPkLoBoxLB r_lo r_hi - e1 * normPkHi r_lo 2))
        (e2 ^ 2 * (normPkLoBoxLB r_lo r_hi - e2 * normPkHi r_lo 2))) * max 0 (1 - u_hi / hi) ≤
      max 0 (e ^ 2 * (normPkLo r 1 - e * normPkHi r 2)) * (1 - u / hi) :=
    mul_le_mul hp_le h1u_le (le_max_left _ _) (le_max_left _ _)
  have ht2 : max 0 (min (e1 ^ 2 * (normQkLo r_lo 1 - e1 * normQkHi r_lo 2))
        (e2 ^ 2 * (normQkLo r_lo 1 - e2 * normQkHi r_lo 2))) / hi ≤
      max 0 (e ^ 2 * (normQkLo r 1 - e * normQkHi r 2)) / hi :=
    div_le_div_of_nonneg_right hq_le hhi.le
  exact (add_le_add ht1 ht2).trans (le_max_right _ _)
noncomputable def sixLogxTripleBoxUB (r_lo r_hi c_hi lo hi u_hi_box : ℝ) : ℝ :=
  let u_min := max r_lo (lo - c_hi)
  max 0 ((1 + c_hi / u_min) +
    6 * hi * (P_rem_ub u_min * max 0 (1 - u_min / hi) + Q_rem_ub u_min / hi) -
    6 * lo * twinPrefixBoxLB r_lo r_hi u_min u_hi_box hi)
theorem sum_profile_Ioc_six_le (H : ChenMidRange.GRH) {x q p2 : ℕ}
    {r_lo r_hi c_hi lo hi u_hi_box : ℝ}
    (hx : 1 < x) (hq : 0 < q) (hp2 : 0 < p2)
    (hlo : lo ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ hi)
    (hr16 : 16 ≤ r_lo) (hr_lo : r_lo ≤ Real.log (p2 : ℝ)) (hr_hi : Real.log (p2 : ℝ) ≤ r_hi)
    (hc_hi : Real.log (q : ℝ) + Real.log (p2 : ℝ) ≤ c_hi)
    (hu_hi : Real.log (x : ℝ) - (Real.log (q : ℝ) + Real.log (p2 : ℝ)) ≤ u_hi_box)
    (hlt : p2 < x / (q * p2)) :
    (∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x hi (q * p2 * p3)) ≤
      ((x : ℝ) / ((q * p2 : ℕ) : ℝ)) * (sixLogxTripleBoxUB r_lo r_hi c_hi lo hi u_hi_box / 6) := by
  have hqp2_pos : 0 < q * p2 := Nat.mul_pos hq hp2
  have hqp2R : (0 : ℝ) < ((q * p2 : ℕ) : ℝ) := by exact_mod_cast hqp2_pos
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hU_eq : (⌊(x : ℝ) / ((q * p2 : ℕ) : ℝ)⌋₊ : ℕ) = x / (q * p2) := by
    rw [Nat.floor_div_eq_div]
  have hp2_le_U : (p2 : ℝ) ≤ (x : ℝ) / ((q * p2 : ℕ) : ℝ) := by
    have : p2 ≤ ⌊(x : ℝ) / ((q * p2 : ℕ) : ℝ)⌋₊ := by rw [hU_eq]; omega
    exact (Nat.le_floor_iff (div_nonneg hxR.le hqp2R.le)).mp this
  have hbase := sum_profile_Ioc_le H (a := q * p2) (r_nat := p2) hx hqp2_pos hhi (hr16.trans hr_lo) hp2_le_U
  dsimp only at hbase
  rw [hU_eq] at hbase
  set u := Real.log ((x : ℝ) / ((q * p2 : ℕ) : ℝ))
  have hu_eq : u = Real.log (x : ℝ) - (Real.log (q : ℝ) + Real.log (p2 : ℝ)) := by
    dsimp [u]
    rw [Real.log_div hxR.ne' hqp2R.ne', Nat.cast_mul, Real.log_mul (by exact_mod_cast hq.ne') (by exact_mod_cast hp2.ne')]
  have hr_le_u : Real.log (p2 : ℝ) ≤ u := Real.log_le_log (by exact_mod_cast hp2) hp2_le_U
  have hc_nn : 0 ≤ Real.log (q : ℝ) + Real.log (p2 : ℝ) := add_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg p2)
  set u_min := max r_lo (lo - c_hi)
  have humin16 : 16 ≤ u_min := hr16.trans (le_max_left _ _)
  have humin_le_u : u_min ≤ u := max_le (hr_lo.trans hr_le_u) (by linarith)
  have hhi_pos : 0 < hi := by linarith [Real.log_pos (by exact_mod_cast hx : (1 : ℝ) < (x : ℝ))]
  have hup := six_logx_twinMomentUpper_le humin16 hc_nn hc_hi (hu_eq ▸ humin_le_u) hhi
  rw [← hu_eq] at hup
  have humin_le_hi : u_min ≤ hi := humin_le_u.trans (by linarith)
  have h1m_eq : max 0 (1 - u_min / hi) = 1 - u_min / hi :=
    max_eq_right (sub_nonneg.mpr ((div_le_one hhi_pos).mpr humin_le_hi))
  have hpref := twinPrefixBoxLB_sound hr16 hr_lo hr_hi hr_le_u humin_le_u (hu_eq ▸ hu_hi) (by linarith) hhi_pos
  have hpref_nn : 0 ≤ twinPrefixBoxLB r_lo r_hi u_min u_hi_box hi := by
    unfold twinPrefixBoxLB; positivity
  have hsub : 6 * lo * twinPrefixBoxLB r_lo r_hi u_min u_hi_box hi ≤
      6 * Real.log (x : ℝ) * twinPrefixLowerAt (Real.log (p2 : ℝ)) u hi := by
    have h1 : 6 * lo * twinPrefixBoxLB r_lo r_hi u_min u_hi_box hi ≤
        6 * Real.log (x : ℝ) * twinPrefixBoxLB r_lo r_hi u_min u_hi_box hi :=
      mul_le_mul_of_nonneg_right (by linarith) hpref_nn
    have h2 : 6 * Real.log (x : ℝ) * twinPrefixBoxLB r_lo r_hi u_min u_hi_box hi ≤
        6 * Real.log (x : ℝ) * twinPrefixLowerAt (Real.log (p2 : ℝ)) u hi :=
      mul_le_mul_of_nonneg_left hpref (by positivity)
    exact h1.trans h2
  have hsix_le : 6 * Real.log (x : ℝ) * (twinMomentUpper u hi - twinPrefixLowerAt (Real.log (p2 : ℝ)) u hi) ≤
      sixLogxTripleBoxUB r_lo r_hi c_hi lo hi u_hi_box := by
    unfold sixLogxTripleBoxUB
    dsimp only [u_min] at hup hsub h1m_eq ⊢
    rw [h1m_eq]
    refine (by linarith : 6 * Real.log (x : ℝ) * (twinMomentUpper u hi - twinPrefixLowerAt (Real.log (p2 : ℝ)) u hi) ≤ _).trans
      (le_max_right _ _)
  have hfin : Real.log (x : ℝ) * (twinMomentUpper u hi - twinPrefixLowerAt (Real.log (p2 : ℝ)) u hi) ≤
      sixLogxTripleBoxUB r_lo r_hi c_hi lo hi u_hi_box / 6 := by linarith
  refine hbase.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hfin (div_nonneg hxR.le hqp2R.le)
theorem sum_profile_full_six_le (H : ChenMidRange.GRH) {x q p2 : ℕ}
    {c_hi u_min hi : ℝ}
    (hx : 1 < x) (hq : 0 < q) (hp2 : 0 < p2)
    (hhi : Real.log (x : ℝ) ≤ hi)
    (humin16 : 16 ≤ u_min)
    (hc_hi : Real.log (q : ℝ) + Real.log (p2 : ℝ) ≤ c_hi)
    (humin_le : u_min ≤ Real.log (x : ℝ) - (Real.log (q : ℝ) + Real.log (p2 : ℝ))) :
    (∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x hi (q * p2 * p3)) ≤
      ((x : ℝ) / ((q * p2 : ℕ) : ℝ)) *
        (((1 + c_hi / u_min) + 6 * hi * (P_rem_ub u_min * (1 - u_min / hi) + Q_rem_ub u_min / hi)) / 6) := by
  have hqp2_pos : 0 < q * p2 := Nat.mul_pos hq hp2
  have hqp2R : (0 : ℝ) < ((q * p2 : ℕ) : ℝ) := by exact_mod_cast hqp2_pos
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hU_eq : (⌊(x : ℝ) / ((q * p2 : ℕ) : ℝ)⌋₊ : ℕ) = x / (q * p2) := by
    rw [Nat.floor_div_eq_div]
  have hu_eq : Real.log ((x : ℝ) / ((q * p2 : ℕ) : ℝ)) = Real.log (x : ℝ) - (Real.log (q : ℝ) + Real.log (p2 : ℝ)) := by
    rw [Real.log_div hxR.ne' hqp2R.ne', Nat.cast_mul, Real.log_mul (by exact_mod_cast hq.ne') (by exact_mod_cast hp2.ne')]
  have hbase := sum_profile_full_le H (a := q * p2) hx hqp2_pos hhi (by rw [hu_eq]; linarith)
  dsimp only at hbase
  rw [hU_eq, hu_eq] at hbase
  have hc_nn : 0 ≤ Real.log (q : ℝ) + Real.log (p2 : ℝ) := add_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg p2)
  have hup := six_logx_twinMomentUpper_le humin16 hc_nn hc_hi humin_le hhi
  refine hbase.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hxR.le hqp2R.le)
theorem ordered_bin_triple_sum_six_le {x : ℕ} {hi W_six : ℝ}
    (hx : 0 < x) (hW : 0 ≤ W_six) (Qset P2set : Finset ℕ)
    (hinner : ∀ q ∈ Qset, ∀ p2 ∈ P2set, p2 < x / (q * p2) →
      (∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x hi (q * p2 * p3)) ≤
        ((x : ℝ) / ((q * p2 : ℕ) : ℝ)) * (W_six / 6)) :
    (∑ q ∈ Qset, ∑ p2 ∈ P2set,
      ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x hi (q * p2 * p3)) ≤
      (∑ q ∈ Qset, (1 : ℝ) / (q : ℝ)) * (∑ p2 ∈ P2set, (1 : ℝ) / (p2 : ℝ)) * ((x : ℝ) / 6) * W_six := by
  have hxR : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hstep : ∀ q ∈ Qset, ∀ p2 ∈ P2set,
      (∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x hi (q * p2 * p3)) ≤
        ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (p2 : ℝ)) * (((x : ℝ) / 6) * W_six) := fun q hq p2 hp2 => by
    by_cases hlt : p2 < x / (q * p2)
    · refine (hinner q hq p2 hp2 hlt).trans_eq ?_; rw [Nat.cast_mul]; ring
    · have hemp : Finset.Ioc p2 (x / (q * p2)) = ∅ := by ext n; simp; omega
      rw [hemp]; simp; positivity
  refine (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun p2 hp2 => hstep q hq p2 hp2).trans_eq ?_
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring
theorem same_bin_triple_sum_six_le {x : ℕ} {hi W_six : ℝ}
    (hx : 0 < x) (hW : 0 ≤ W_six) (S : Finset ℕ)
    (hinner : ∀ q ∈ S, ∀ p2 ∈ S, q < p2 → p2 < x / (q * p2) →
      (∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x hi (q * p2 * p3)) ≤
        ((x : ℝ) / ((q * p2 : ℕ) : ℝ)) * (W_six / 6)) :
    (∑ q ∈ S, ∑ p2 ∈ S, if q < p2 then
      ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x hi (q * p2 * p3)
      else 0) ≤
      (1 / 2 : ℝ) * (∑ q ∈ S, (1 : ℝ) / (q : ℝ)) * (∑ p2 ∈ S, (1 : ℝ) / (p2 : ℝ)) * ((x : ℝ) / 6) * W_six := by
  have hxR : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  let G : ℕ → ℕ → ℝ := fun q p2 => ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (p2 : ℝ)) * (((x : ℝ) / 6) * W_six)
  have hsym : ∀ q p2, G q p2 = G p2 q := fun q p2 => by dsimp [G]; ring
  have hG_nn : ∀ q p2, 0 ≤ G q p2 := fun q p2 => by dsimp [G]; positivity
  have hpt : ∀ q ∈ S, ∀ p2 ∈ S,
      (if q < p2 then ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x hi (q * p2 * p3) else 0) ≤
      if q < p2 then G q p2 else 0 := fun q hq p2 hp2 => by
    split_ifs with hqp
    · by_cases hlt : p2 < x / (q * p2)
      · refine (hinner q hq p2 hp2 hqp hlt).trans_eq ?_; dsimp [G]; rw [Nat.cast_mul]; ring
      · have hemp : Finset.Ioc p2 (x / (q * p2)) = ∅ := by ext n; simp; omega
        rw [hemp]; simp; exact hG_nn q p2
    · exact le_rfl
  have h1 := Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun p2 hp2 => hpt q hq p2 hp2
  have h2 : 2 * (∑ q ∈ S, ∑ p2 ∈ S, if q < p2 then G q p2 else 0) ≤ ∑ q ∈ S, ∑ p2 ∈ S, G q p2 := by
    have hswap : (∑ q ∈ S, ∑ p2 ∈ S, if q < p2 then G q p2 else 0) =
        ∑ q ∈ S, ∑ p2 ∈ S, if p2 < q then G q p2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p2 _ => ?_
      rw [hsym]
    have hadd : 2 * (∑ q ∈ S, ∑ p2 ∈ S, if q < p2 then G q p2 else 0) =
        ∑ q ∈ S, ∑ p2 ∈ S, ((if q < p2 then G q p2 else 0) + (if p2 < q then G q p2 else 0)) := by
      rw [two_mul]; nth_rw 2 [hswap]
      simp_rw [← Finset.sum_add_distrib]
    rw [hadd]
    refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p2 _ => ?_
    by_cases hlt : q < p2
    · rw [ite_eq_left hlt, ite_eq_right (by omega), add_zero]
    · by_cases hgt : p2 < q
      · rw [ite_eq_right hlt, ite_eq_left hgt, zero_add]
      · rw [ite_eq_right hlt, ite_eq_right hgt, add_zero]; exact hG_nn q p2
  have htot : (∑ q ∈ S, ∑ p2 ∈ S, G q p2) =
      (∑ q ∈ S, (1 : ℝ) / (q : ℝ)) * (∑ p2 ∈ S, (1 : ℝ) / (p2 : ℝ)) * (((x : ℝ) / 6) * W_six) := by
    dsimp [G]; simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  linarith
theorem strip_triple_sum_six_le {x : ℕ} {hi W_six : ℝ} (Qset StripP2 : Finset ℕ)
    (hinner : ∀ q ∈ Qset, ∀ p2 ∈ StripP2,
      (∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x hi (q * p2 * p3)) ≤
        ((x : ℝ) / ((q * p2 : ℕ) : ℝ)) * (W_six / 6)) :
    (∑ q ∈ Qset, ∑ p2 ∈ StripP2,
      ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x hi (q * p2 * p3)) ≤
      (∑ q ∈ Qset, (1 : ℝ) / (q : ℝ)) * (∑ p2 ∈ StripP2, (1 : ℝ) / (p2 : ℝ)) * ((x : ℝ) / 6) * W_six := by
  have hstep : ∀ q ∈ Qset, ∀ p2 ∈ StripP2,
      (∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x hi (q * p2 * p3)) ≤
        ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (p2 : ℝ)) * (((x : ℝ) / 6) * W_six) := fun q hq p2 hp2 =>
    (hinner q hq p2 hp2).trans_eq (by rw [Nat.cast_mul]; ring)
  refine (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun p2 hp2 => hstep q hq p2 hp2).trans_eq ?_
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring
theorem sum_recip_le_primeDensity_sum {A B : ℕ} (hA : 2 ≤ A) :
    (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      ((primeBinList A B).map primeDensity).sum := by
  rw [primeBinList_map_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  unfold primeDensity
  exact one_div_le_one_div_of_le (by linarith) (by linarith)
theorem switched_sifted_le_multi_rows {x z y : ℕ} {b : ℝ}
    (hx : 1 < x) (hb : Real.log (x : ℝ) ≤ b)
    (pairs : List (SmoothTripleFam × ℝ × ChenSections.UpperBranchWeights.DivisorRow))
    (hpairs : ∀ t ∈ pairs,
      t.1.Valid ∧
      t.2.1 + 2 ≤ (((z + 1) * (y + 1) ^ 2 : ℕ) : ℝ) ∧
      ∀ n : ℕ, (if ∀ q ∈ eligiblePrimes 2 t.2.1, ¬ q ∣ n then 1 else 0) ≤ t.2.2.value n)
    (hdom : ∀ p ∈ ChenMidRange.sifted x z,
      ChenMidRange.switchedWeight y (p + 2) (ChenMidRange.profile x b (p + 2)) ≤
        (pairs.map fun t => t.1.fac * famWeight x b t.1 (p + 2)).sum) :
    (∑ p ∈ ChenMidRange.sifted x z,
        ChenMidRange.switchedWeight y (p + 2) (ChenMidRange.profile x b (p + 2))) ≤
      (pairs.map fun t => t.1.fac * ∑ d ∈ t.2.2.divisors, t.2.2.coefficient d * famAP x b t.1 d).sum := by
  classical
  have hR_nn : ∀ t ∈ pairs, ∀ p : ℕ, 0 ≤ t.2.2.value p := fun t ht p => by
    have h1 := (hpairs t ht).2.2 p
    have h0 : (0 : ℝ) ≤ if ∀ q ∈ eligiblePrimes 2 t.2.1, ¬ q ∣ p then 1 else 0 := by
      split_ifs <;> norm_num
    exact h0.trans h1
  have hstep1 : (∑ p ∈ ChenMidRange.sifted x z,
        ChenMidRange.switchedWeight y (p + 2) (ChenMidRange.profile x b (p + 2))) ≤
      ∑ p ∈ ChenMidRange.sifted x z,
        (pairs.map fun t => t.1.fac * famWeight x b t.1 (p + 2) * t.2.2.value p).sum := by
    refine Finset.sum_le_sum fun p hp => ?_
    by_cases hsml : ∃ t ∈ pairs, (p : ℝ) < t.2.1
    · obtain ⟨t0, ht0, hlt⟩ := hsml
      have hT0 := (hpairs t0 ht0).2.1
      have hv : ChenMidRange.SwitchedRows.rowWeight x y b p = 0 :=
        ChenMidRange.SwitchedRows.small_endpoint_vanish b hp
          (by exact_mod_cast (show (p : ℝ) + 2 < (((z + 1) * (y + 1) ^ 2 : ℕ) : ℝ) by linarith))
      change ChenMidRange.SwitchedRows.rowWeight x y b p ≤ _
      rw [hv]
      exact List.sum_nonneg fun v hv' => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv'
        exact mul_nonneg (mul_nonneg (hpairs t ht).1.1 (famWeight_nonneg hx hb (hpairs t ht).1 (p + 2)))
          (hR_nn t ht p)
    · push Not at hsml
      refine (hdom p hp).trans ?_
      have hlist_le : ∀ (L : List (SmoothTripleFam × ℝ × ChenSections.UpperBranchWeights.DivisorRow)),
          (∀ t ∈ L, t ∈ pairs) →
          (L.map fun t => t.1.fac * famWeight x b t.1 (p + 2)).sum ≤
          (L.map fun t => t.1.fac * famWeight x b t.1 (p + 2) * t.2.2.value p).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons t rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have ht := hL t List.mem_cons_self
          have hkeep : ∀ q ∈ eligiblePrimes 2 t.2.1, ¬ q ∣ p := fun q hq hdiv => by
            obtain ⟨⟨hqp, hqt⟩, _⟩ := mem_eligible.mp hq
            have hp_pr : p.Prime := (by simpa only [ChenMidRange.sifted, Finset.mem_filter] using hp :
              p ∈ Finset.range (x + 1) ∧ p.Prime ∧ 2 < p ∧ ∀ r ∈ (p + 2).primeFactors, z < r).2.1
            have he := (Nat.prime_dvd_prime_iff_eq hqp hp_pr).mp hdiv
            linarith [hsml t ht, he ▸ hqt]
          have h1R : (1 : ℝ) ≤ t.2.2.value p := by
            have := (hpairs t ht).2.2 p
            rwa [ite_eq_left hkeep] at this
          have hfw_nn : 0 ≤ t.1.fac * famWeight x b t.1 (p + 2) :=
            mul_nonneg (hpairs t ht).1.1 (famWeight_nonneg hx hb (hpairs t ht).1 (p + 2))
          have hterm : t.1.fac * famWeight x b t.1 (p + 2) ≤
              t.1.fac * famWeight x b t.1 (p + 2) * t.2.2.value p :=
            le_mul_of_one_le_right hfw_nn h1R
          exact add_le_add hterm (ih fun u hu => hL u (List.mem_cons_of_mem _ hu))
      exact hlist_le pairs (fun _ h => h)
  have hsub : ChenMidRange.sifted x z ⊆ (Finset.range (x + 1)).filter (fun p => 2 < p) := by
    intro p hp; simp only [ChenMidRange.sifted, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.2.1⟩
  have hstep2 : (∑ p ∈ ChenMidRange.sifted x z,
        (pairs.map fun t => t.1.fac * famWeight x b t.1 (p + 2) * t.2.2.value p).sum) ≤
      ∑ p ∈ (Finset.range (x + 1)).filter (fun p => 2 < p),
        (pairs.map fun t => t.1.fac * famWeight x b t.1 (p + 2) * t.2.2.value p).sum :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
      List.sum_nonneg fun v hv' => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv'
        exact mul_nonneg (mul_nonneg (hpairs t ht).1.1 (famWeight_nonneg hx hb (hpairs t ht).1 (p + 2)))
          (hR_nn t ht p)
  refine (hstep1.trans hstep2).trans_eq ?_
  have hswap : ∀ (L : List (SmoothTripleFam × ℝ × ChenSections.UpperBranchWeights.DivisorRow)),
      (∀ t ∈ L, t.1.Valid) →
      (∑ p ∈ (Finset.range (x + 1)).filter (fun p => 2 < p),
        (L.map fun t => t.1.fac * famWeight x b t.1 (p + 2) * t.2.2.value p).sum) =
      (L.map fun t => t.1.fac * ∑ d ∈ t.2.2.divisors, t.2.2.coefficient d * famAP x b t.1 d).sum := by
    intro L hLv
    induction L with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      congr 1
      · have hFv := hLv t List.mem_cons_self
        calc
          (∑ p ∈ (Finset.range (x + 1)).filter (fun p => 2 < p),
              t.1.fac * famWeight x b t.1 (p + 2) * t.2.2.value p)
            = t.1.fac * ∑ p ∈ (Finset.range (x + 1)).filter (fun p => 2 < p),
                famWeight x b t.1 (p + 2) * ∑ d ∈ t.2.2.divisors, if d ∣ p then t.2.2.coefficient d else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
              unfold ChenSections.UpperBranchWeights.DivisorRow.value ChenSections.UpperBranchProof.divisorWeight
              ring
          _ = t.1.fac * ∑ d ∈ t.2.2.divisors, t.2.2.coefficient d *
                ∑ p ∈ (Finset.range (x + 1)).filter (fun p => 2 < p ∧ d ∣ p), famWeight x b t.1 (p + 2) := by
              congr 1
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_filter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases h2p : 2 < p <;> by_cases hdp : d ∣ p <;> simp [h2p, hdp, mul_comm]
          _ = t.1.fac * ∑ d ∈ t.2.2.divisors, t.2.2.coefficient d * famAP x b t.1 d := by
              congr 1; refine Finset.sum_congr rfl fun d _ => by rw [famWeight_ap_eq_famAP hFv d]
      · exact ih fun u hu => hLv u (List.mem_cons_of_mem _ hu)
  exact hswap pairs (fun t ht => (hpairs t ht).1)
theorem switched_subfams_ap_le {x z z_sw K_sw : ℕ} (deg : ℕ → ℕ)
    {hi Vz_lb Vzsw_ub gU_sw I_ub np_ub : ℝ}
    (hx : 4 * 10 ^ 20 ≤ x)
    (fams : List SmoothTripleFam) (hfams : ∀ F ∈ fams, F.Valid)
    (hVz : Vz_lb ≤ CellSpec.volume z) (hVz_pos : 0 < Vz_lb)
    (hVzsw : CellSpec.volume z_sw ≤ Vzsw_ub)
    (hgU : gapColumn deg primeDensity K_sw (sievePrimes z_sw) (some (true, 0)) ≤ gU_sw * CellSpec.volume z_sw)
    (hgU_nn : 0 ≤ gU_sw) (hI_nn : 0 ≤ I_ub)
    (hprin :
      let R := stoppedRow (binGate deg K_sw) true z_sw
      (fams.map fun F => F.fac * ∑ d ∈ R.divisors, R.coefficient d * famPrincipal x hi F d).sum ≤
        R.mass * (((x : ℝ) / 6) * I_ub))
    (hnonprin :
      let R := stoppedRow (binGate deg K_sw) true z_sw
      (fams.map fun F => F.fac * |∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x hi F d|).sum ≤
        np_ub * (((x : ℝ) / 6) * Vz_lb)) :
    let R := stoppedRow (binGate deg K_sw) true z_sw
    (fams.map fun F => F.fac * ∑ d ∈ R.divisors, R.coefficient d * famAP x hi F d).sum ≤
      ((Vzsw_ub / Vz_lb) * (1 + gU_sw) * I_ub + np_ub) * (((x : ℝ) / 6) * CellSpec.volume z) := by
  intro R
  have hsplit_ap : (fams.map fun F => F.fac * ∑ d ∈ R.divisors, R.coefficient d * famAP x hi F d).sum ≤
      (fams.map fun F => F.fac * ∑ d ∈ R.divisors, R.coefficient d * famPrincipal x hi F d).sum +
      (fams.map fun F => F.fac * |∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x hi F d|).sum := by
    have hR_odd : ∀ d ∈ R.divisors, 0 < d ∧ Odd d := fun d hd => by
      have ha := stoppedRow_arithmetic (binGate deg K_sw) true hd
      exact ⟨by obtain ⟨k, hk⟩ := ha.1; omega, ha.1⟩
    have hF_split : ∀ F : SmoothTripleFam, F.Valid →
        F.fac * (∑ d ∈ R.divisors, R.coefficient d * famAP x hi F d) ≤
        F.fac * (∑ d ∈ R.divisors, R.coefficient d * famPrincipal x hi F d) +
        F.fac * |∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x hi F d| := fun F hFv => by
      have hfac_nn : 0 ≤ F.fac := hFv.1
      have hsum_eq : (∑ d ∈ R.divisors, R.coefficient d * famAP x hi F d) =
          (∑ d ∈ R.divisors, R.coefficient d * famPrincipal x hi F d) +
          (∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x hi F d) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hd_pos, hd_odd⟩ := hR_odd d hd
        have : NeZero d := ⟨hd_pos.ne'⟩
        rw [famAP_by_conductor x hi F d hd_odd, mul_add]
      rw [hsum_eq, mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _) hfac_nn)
    have hlist : ∀ L : List SmoothTripleFam, (∀ F ∈ L, F.Valid) →
        (L.map fun F => F.fac * ∑ d ∈ R.divisors, R.coefficient d * famAP x hi F d).sum ≤
        (L.map fun F => F.fac * ∑ d ∈ R.divisors, R.coefficient d * famPrincipal x hi F d).sum +
        (L.map fun F => F.fac * |∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x hi F d|).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons F rest ih =>
        intro hL
        simp only [List.map_cons, List.sum_cons]
        linarith [hF_split F (hL F List.mem_cons_self), ih fun G hG => hL G (List.mem_cons_of_mem _ hG)]
    exact hlist fams hfams
  have hR_mass : R.mass ≤ (1 + gU_sw) * Vzsw_ub := by
    have hgap := (binRow_mass_gaps deg K_sw z_sw).1
    rw [sieveProduct_sievePrimes_eq_volume z_sw] at hgap
    exact (by linarith : R.mass ≤ (1 + gU_sw) * CellSpec.volume z_sw).trans
      (mul_le_mul_of_nonneg_left hVzsw (by linarith))
  have hW_pos : (0 : ℝ) < (x : ℝ) / 6 := by positivity
  have hWV_lb_pos : 0 < ((x : ℝ) / 6) * Vz_lb := mul_pos hW_pos hVz_pos
  have hVzsw_nn : 0 ≤ Vzsw_ub := by
    have hV0 : 0 < CellSpec.volume z_sw := by
      unfold CellSpec.volume
      refine Finset.prod_pos fun q hq => ?_
      have hq2 := (Finset.mem_filter.mp hq).2.2
      have hqR : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
      have : 1 / ((q : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    linarith
  have hprin_fin : R.mass * (((x : ℝ) / 6) * I_ub) ≤
      ((Vzsw_ub / Vz_lb) * (1 + gU_sw) * I_ub) * (((x : ℝ) / 6) * CellSpec.volume z) := by
    have h1 : R.mass * (((x : ℝ) / 6) * I_ub) ≤ ((1 + gU_sw) * Vzsw_ub) * (((x : ℝ) / 6) * I_ub) :=
      mul_le_mul_of_nonneg_right hR_mass (mul_nonneg hW_pos.le hI_nn)
    have h2 : Vzsw_ub ≤ (Vzsw_ub / Vz_lb) * CellSpec.volume z := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hVz_pos]; exact mul_le_mul_of_nonneg_left hVz hVzsw_nn
    have h3 : ((1 + gU_sw) * Vzsw_ub) * (((x : ℝ) / 6) * I_ub) ≤
        ((1 + gU_sw) * ((Vzsw_ub / Vz_lb) * CellSpec.volume z)) * (((x : ℝ) / 6) * I_ub) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) (mul_nonneg hW_pos.le hI_nn)
    exact (h1.trans h3).trans_eq (by ring)
  have hnonprin_nn : 0 ≤ np_ub := by
    have hlist_nn : ∀ L : List SmoothTripleFam, (∀ F ∈ L, F.Valid) →
        0 ≤ (L.map fun F => F.fac * |∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x hi F d|).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons F rest ih =>
        intro hL
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (mul_nonneg (hL F List.mem_cons_self).1 (abs_nonneg _))
          (ih fun G hG => hL G (List.mem_cons_of_mem _ hG))
    exact nonneg_of_mul_nonneg_left ((hlist_nn fams hfams).trans hnonprin) hWV_lb_pos
  have hnonprin_fin : np_ub * (((x : ℝ) / 6) * Vz_lb) ≤ np_ub * (((x : ℝ) / 6) * CellSpec.volume z) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVz hW_pos.le) hnonprin_nn
  linarith
end MidZoneSwCell
