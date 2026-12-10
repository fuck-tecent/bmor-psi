import Mathlib

namespace GouPrimitiveConductorProjectionAux

private noncomputable def twinFactor (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private noncomputable def sigmaLocal (h p : ℕ) : ℝ :=
  if p ∣ h then (p : ℝ) / ((p : ℝ) - 1) else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2

private noncomputable def localFactor (q h p : ℕ) : ℝ :=
  if Nat.Prime p ∧ ¬ p ∣ q then sigmaLocal h p else 1

private lemma twinFactor_ne_zero (p : ℕ) : twinFactor p ≠ 0 := by
  unfold twinFactor
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have h1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have h2 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h3 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [one_div_le_one_div (by linarith) (by norm_num)]
      exact h2
    linarith
  · exact one_ne_zero

private lemma multipliable_twinFactor : Multipliable twinFactor := by
  let g : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  have hEq : twinFactor = fun p => 1 - g p := by
    ext p
    unfold twinFactor
    dsimp [g]
    split_ifs <;> ring
  rw [hEq]
  apply multipliable_one_sub_of_summable
  have hsum_base : Summable (fun n : ℕ => (4 : ℝ) * ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 4
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hsum_base
  intro p
  dsimp [g]
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h.2)
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [abs_of_nonneg (by positivity)]
    have hsq : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by nlinarith
    rw [one_div, ← div_eq_mul_inv]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hp2_pos]
    linarith
  · simp

private lemma tprod_localFactor_eq (q h : ℕ) (hq : 0 < q) (hh : 0 < h) :
    (∏' p : ℕ, localFactor q h p) =
      (∏' p : ℕ, twinFactor p) *
        (∏ p ∈ Finset.range (max (max q h) 2 + 1), localFactor q h p / twinFactor p) := by
  let S : Finset ℕ := Finset.range (max (max q h) 2 + 1)
  let r : ℕ → ℝ := fun p => localFactor q h p / twinFactor p
  have hr_one : ∀ p, p ∉ S → r p = 1 := by
    intro p hpS
    have hgt : max (max q h) 2 < p := by
      simp only [S, Finset.mem_range, not_lt] at hpS
      omega
    have hgt_q : q < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hgt
    have hgt_h : h < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hgt
    have hgt_2 : 2 < p := lt_of_le_of_lt (le_max_right _ _) hgt
    have hndvd_h : ¬ p ∣ h := Nat.not_dvd_of_pos_of_lt hh hgt_h
    have hndvd_q : ¬ p ∣ q := Nat.not_dvd_of_pos_of_lt hq hgt_q
    have hEq : localFactor q h p = twinFactor p := by
      unfold localFactor twinFactor sigmaLocal
      by_cases hp : Nat.Prime p
      · simp only [hp, hndvd_q, hndvd_h, hgt_2, and_self, not_false_eq_true, ite_true, ite_false]
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt_2)
          linarith
        field_simp [hp1_ne]
        ring
      · simp [hp]
    dsimp [r]
    rw [hEq, div_self (twinFactor_ne_zero p)]
  have hr_mult : Multipliable r := multipliable_of_ne_finset_one hr_one
  have hr_tprod : (∏' p : ℕ, r p) = ∏ p ∈ S, r p := tprod_eq_prod hr_one
  have hfac : localFactor q h = fun p => twinFactor p * r p := by
    ext p
    dsimp [r]
    rw [mul_div_cancel₀ _ (twinFactor_ne_zero p)]
  conv_lhs => rw [hfac]
  rw [multipliable_twinFactor.tprod_mul hr_mult, hr_tprod]

private lemma tprod_localFactor_eq_zero_of_odd {q h : ℕ} (hh : 0 < h)
    (hodd : ¬ Even h) (hq2 : ¬ 2 ∣ q) :
    (∏' p : ℕ, localFactor q h p) = 0 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (fun h0 => hq2 (h0 ▸ dvd_zero 2))
  rw [tprod_localFactor_eq q h hq hh]
  have h2mem : 2 ∈ Finset.range (max (max q h) 2 + 1) := by
    rw [Finset.mem_range]
    omega
  have h2zero : localFactor q h 2 / twinFactor 2 = 0 := by
    unfold localFactor sigmaLocal
    have h2ndvd : ¬ 2 ∣ h := fun hd => hodd (even_iff_two_dvd.mpr hd)
    simp [Nat.prime_two, hq2, h2ndvd]
  rw [Finset.prod_eq_zero h2mem h2zero, mul_zero]

private lemma sigmaLocal_ne_zero_of_even {h p : ℕ} (heven : Even h) (hp : Nat.Prime p) :
    sigmaLocal h p ≠ 0 := by
  unfold sigmaLocal
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  by_cases hph : p ∣ h
  · simp only [hph, ite_true]
    exact div_ne_zero hp_pos.ne' hp1_pos.ne'
  · simp only [hph, ite_false]
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      exact hph (even_iff_two_dvd.mp heven)
    have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by
        have := hp.two_le
        exact_mod_cast (by omega : 3 ≤ p)
      linarith
    exact div_ne_zero (mul_ne_zero hp_pos.ne' hp2_pos.ne') (pow_ne_zero 2 hp1_pos.ne')

private lemma tprod_localFactor_mul_sigma_eq_S {q h : ℕ} (hq : 0 < q) (hh : 0 < h)
    (heven : Even h) :
    (∏' p : ℕ, localFactor q h p) * (∏ p ∈ q.primeFactors, sigmaLocal h p) =
      (2 : ℝ) * (∏' p : ℕ, twinFactor p) *
        ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  rw [tprod_localFactor_eq q h hq hh]
  set S : Finset ℕ := Finset.range (max (max q h) 2 + 1)
  have hq_sub : q.primeFactors ⊆ S := by
    intro p hp
    rw [Finset.mem_range]
    have hle := Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hh_sub : h.primeFactors.filter (fun p => 2 < p) ⊆ S := by
    intro p hp
    rw [Finset.mem_range]
    have hle := Nat.le_of_dvd hh (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    omega
  have h2_mem : 2 ∈ S := by
    rw [Finset.mem_range]
    omega
  have hprod_q : (∏ p ∈ q.primeFactors, sigmaLocal h p) =
      ∏ p ∈ S, if p ∈ q.primeFactors then sigmaLocal h p else 1 := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hq_sub]
  have hprod_h : (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      ∏ p ∈ S, if p ∈ h.primeFactors.filter (fun p => 2 < p) then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hh_sub]
  rw [hprod_q, hprod_h, mul_assoc]
  have hstep :
      (∏ p ∈ S, localFactor q h p / twinFactor p) *
        (∏ p ∈ S, if p ∈ q.primeFactors then sigmaLocal h p else 1) =
      2 * (∏ p ∈ S, if p ∈ h.primeFactors.filter (fun p => 2 < p)
        then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    rw [← Finset.prod_mul_distrib]
    rw [← Finset.mul_prod_erase S _ h2_mem, ← Finset.mul_prod_erase S _ h2_mem]
    have h2_lhs : (localFactor q h 2 / twinFactor 2) *
        (if 2 ∈ q.primeFactors then sigmaLocal h 2 else 1) = 2 := by
      have h2dvdh : 2 ∣ h := even_iff_two_dvd.mp heven
      unfold localFactor twinFactor sigmaLocal
      by_cases h2q : 2 ∣ q
      · have h2memq : 2 ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2q, hq.ne'⟩
        simp [Nat.prime_two, h2q, h2memq, h2dvdh]
        norm_num
      · have h2nmemq : 2 ∉ q.primeFactors := fun hm => h2q (Nat.dvd_of_mem_primeFactors hm)
        simp [Nat.prime_two, h2q, h2nmemq, h2dvdh]
        norm_num
    have h2_rhs : (if 2 ∈ h.primeFactors.filter (fun p => 2 < p)
        then (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) - 2) else 1) = 1 := by
      simp
    rw [h2_lhs, h2_rhs, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    by_cases hprime : Nat.Prime p
    · have hp_gt2 : 2 < p := by
        have := hprime.two_le
        omega
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        linarith
      have hp2_ne : (p : ℝ) - 2 ≠ 0 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        linarith
      have hp_ne0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
      have htf : (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 =
          (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 := by
        field_simp [hp1_ne]
        ring
      by_cases hpq : p ∣ q
      · have hpmemq : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hpq, hq.ne'⟩
        by_cases hph : p ∣ h
        · have hpmemh : p ∈ h.primeFactors.filter (fun p => 2 < p) :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hph, hh.ne'⟩, hp_gt2⟩
          simp only [hpmemq, hpmemh, ite_true, localFactor, twinFactor, sigmaLocal, hprime, hpq,
            hph, hp_gt2, and_self, not_true_eq_false, and_false, ite_false, htf]
          field_simp [hp_ne0, hp1_ne, hp2_ne]
        · have hpnmemh : p ∉ h.primeFactors.filter (fun p => 2 < p) := fun hm =>
            hph (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
          simp only [hpmemq, hpnmemh, ite_true, ite_false, localFactor, twinFactor, sigmaLocal,
            hprime, hpq, hph, hp_gt2, and_self, not_true_eq_false, and_false, htf]
          field_simp [hp_ne0, hp1_ne, hp2_ne]
      · have hpnmemq : p ∉ q.primeFactors := fun hm => hpq (Nat.dvd_of_mem_primeFactors hm)
        by_cases hph : p ∣ h
        · have hpmemh : p ∈ h.primeFactors.filter (fun p => 2 < p) :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hph, hh.ne'⟩, hp_gt2⟩
          simp only [hpnmemq, hpmemh, ite_true, ite_false, localFactor, twinFactor, sigmaLocal,
            hprime, hpq, hph, hp_gt2, and_self, not_false_eq_true, htf]
          field_simp [hp_ne0, hp1_ne, hp2_ne]
        · have hpnmemh : p ∉ h.primeFactors.filter (fun p => 2 < p) := fun hm =>
            hph (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
          simp only [hpnmemq, hpnmemh, ite_false, localFactor, twinFactor, sigmaLocal,
            hprime, hpq, hph, hp_gt2, and_self, not_false_eq_true, ite_true, htf]
          field_simp [hp_ne0, hp1_ne, hp2_ne]
    · have hpnmemq : p ∉ q.primeFactors := fun hm => hprime (Nat.prime_of_mem_primeFactors hm)
      have hpnmemh : p ∉ h.primeFactors.filter (fun p => 2 < p) := fun hm =>
        hprime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
      simp [localFactor, twinFactor, hprime, hpnmemq, hpnmemh]
  rw [hstep]
  ring

private noncomputable def phiStarNat (q : ℕ) : ℕ := by
  classical
  exact if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    if q = 1 then 1 else (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card

private lemma phiStarNat_eq_card {q : ℕ} [NeZero q] :
    phiStarNat q = by
      classical
      exact (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card := by
  classical
  unfold phiStarNat
  rw [dite_eq_right_iff.mpr (fun h => absurd h (NeZero.ne q))]
  split_ifs with h1
  · subst h1
    have hcard : Fintype.card (DirichletCharacter ℂ 1) = 1 := by
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 1]
      simp
    have hfilt : (Finset.univ.filter (fun χ : DirichletCharacter ℂ 1 => χ.IsPrimitive)) =
        Finset.univ := by
      rw [Finset.filter_eq_self]
      intro χ _
      exact Nat.dvd_one.mp χ.conductor_dvd_level
    rw [hfilt, Finset.card_univ, hcard]
  · rfl

private lemma conductor_changeLevel_of_isPrimitive {d q : ℕ} [NeZero d] [NeZero q]
    (hd : d ∣ q) {ψ : DirichletCharacter ℂ d} (hψ : ψ.IsPrimitive) :
    (DirichletCharacter.changeLevel hd ψ).conductor = d := by
  set χ := DirichletCharacter.changeLevel hd ψ
  have hd_mem : d ∈ χ.conductorSet := ⟨hd, ψ, rfl⟩
  have hle : χ.conductor ≤ d := Nat.sInf_le hd_mem
  have hdvd : χ.conductor ∣ d := DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hd_mem
  have hmem_ψ : χ.conductor ∈ ψ.conductorSet := by
    refine ⟨hdvd, χ.primitiveCharacter, ?_⟩
    apply DirichletCharacter.changeLevel_injective hd
    symm
    rw [← DirichletCharacter.changeLevel_trans,
      DirichletCharacter.changeLevel_primitiveCharacter]
  have hge : d ≤ χ.conductor := by
    rw [← hψ]
    exact Nat.sInf_le hmem_ψ
  exact le_antisymm hle hge

private lemma sum_divisors_phiStarNat (q : ℕ) (hq : 0 < q) :
    ∑ d ∈ q.divisors, phiStarNat d = q.totient := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  rw [← hcard]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun χ : DirichletCharacter ℂ q => χ.conductor)
    (t := q.divisors)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have : NeZero d := ⟨hd_pos.ne'⟩
    rw [phiStarNat_eq_card]
    refine Finset.card_bij
      (fun (ψ : DirichletCharacter ℂ d) _ => DirichletCharacter.changeLevel hd_dvd ψ)
      ?_ ?_ ?_
    · intro ψ hψ
      rw [Finset.mem_filter] at hψ ⊢
      exact ⟨Finset.mem_univ _, conductor_changeLevel_of_isPrimitive hd_dvd hψ.2⟩
    · intro ψ₁ _ ψ₂ _ heq
      exact DirichletCharacter.changeLevel_injective hd_dvd heq
    · intro χ hχ
      rw [Finset.mem_filter] at hχ
      have hcd : χ.conductor = d := hχ.2
      have hcd_dvd : χ.conductor ∣ d := by rw [hcd]
      refine ⟨DirichletCharacter.changeLevel hcd_dvd χ.primitiveCharacter, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
        rw [DirichletCharacter.isPrimitive_def,
          conductor_changeLevel_of_isPrimitive hcd_dvd χ.primitiveCharacter_isPrimitive, hcd]
      · rw [← DirichletCharacter.changeLevel_trans,
          DirichletCharacter.changeLevel_primitiveCharacter]
  · intro χ _
    exact Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hq.ne'⟩

private noncomputable def phiStarAF : ArithmeticFunction ℤ :=
  ⟨fun q => (phiStarNat q : ℤ), by simp [phiStarNat]⟩

private def totientAF : ArithmeticFunction ℤ :=
  ⟨fun q => (q.totient : ℤ), by simp⟩

private lemma totientAF_isMultiplicative : totientAF.IsMultiplicative := by
  refine ⟨by simp [totientAF], ?_⟩
  intro m n hcop
  simp only [totientAF, ArithmeticFunction.coe_mk, Nat.totient_mul hcop, Nat.cast_mul]

private lemma phiStarAF_eq_conv : phiStarAF = totientAF * ArithmeticFunction.moebius := by
  have hmul : phiStarAF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = totientAF := by
    ext q
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [totientAF]
    · rw [ArithmeticFunction.coe_mul_zeta_apply]
      simp only [phiStarAF, totientAF, ArithmeticFunction.coe_mk]
      norm_cast
      exact sum_divisors_phiStarNat q (Nat.pos_of_ne_zero hq0)
  calc
    phiStarAF = phiStarAF * 1 := (mul_one _).symm
    _ = phiStarAF * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) *
          ArithmeticFunction.moebius) := by
        rw [ArithmeticFunction.coe_zeta_mul_moebius]
    _ = (phiStarAF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) *
          ArithmeticFunction.moebius := (mul_assoc _ _ _).symm
    _ = totientAF * ArithmeticFunction.moebius := by rw [hmul]

private lemma phiStarAF_isMultiplicative : phiStarAF.IsMultiplicative := by
  rw [phiStarAF_eq_conv]
  exact totientAF_isMultiplicative.mul ArithmeticFunction.isMultiplicative_moebius

private lemma phiStarNat_prime_pow {p j : ℕ} (hp : Nat.Prime p) (hj : 0 < j) :
    (phiStarNat (p ^ j) : ℝ) =
      if j = 1 then (p : ℝ) - 2 else (p : ℝ) ^ (j - 2) * ((p : ℝ) - 1) ^ 2 := by
  have hZ : (phiStarNat (p ^ j) : ℤ) =
      ((p ^ j).totient : ℤ) - ((p ^ (j - 1)).totient : ℤ) := by
    have h1 : phiStarAF (p ^ j) = (totientAF * ArithmeticFunction.moebius) (p ^ j) := by
      rw [phiStarAF_eq_conv]
    simp only [phiStarAF, ArithmeticFunction.coe_mk] at h1
    rw [h1, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e =>
      totientAF d * ArithmeticFunction.moebius e)]
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hsum :
        (∑ i ∈ Finset.range (j + 1),
          totientAF (p ^ i) * ArithmeticFunction.moebius (p ^ j / p ^ i)) =
        totientAF (p ^ j) * ArithmeticFunction.moebius 1 +
          totientAF (p ^ (j - 1)) * ArithmeticFunction.moebius p := by
      have hj_eq : j + 1 = (j - 1) + 1 + 1 := by omega
      rw [hj_eq, Finset.sum_range_succ, Finset.sum_range_succ]
      have hzero : ∑ i ∈ Finset.range (j - 1),
          totientAF (p ^ i) * ArithmeticFunction.moebius (p ^ j / p ^ i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [Nat.pow_div (by omega) hp.pos]
        have hge2 : 2 ≤ j - i := by omega
        have hsq : ¬ Squarefree (p ^ (j - i)) := by
          intro hsf
          have h2dvd : p * p ∣ p ^ (j - i) := by
            rw [← pow_two]
            exact pow_dvd_pow p hge2
          exact hp.not_isUnit (hsf p h2dvd)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, mul_zero]
      rw [hzero, zero_add]
      have hdiv1 : p ^ j / p ^ (j - 1) = p := by
        rw [Nat.pow_div (by omega) hp.pos]
        have : j - (j - 1) = 1 := by omega
        rw [this, pow_one]
      have hdiv2 : p ^ j / p ^ (j - 1 + 1) = 1 := by
        have : j - 1 + 1 = j := by omega
        rw [this, Nat.div_self (pow_pos hp.pos j)]
      have hidx : j - 1 + 1 = j := by omega
      rw [hdiv1, hdiv2, hidx, add_comm]
    rw [hsum, ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp]
    simp only [totientAF, ArithmeticFunction.coe_mk, mul_one, mul_neg, sub_eq_add_neg]
  have hR : (phiStarNat (p ^ j) : ℝ) = ((p ^ j).totient : ℝ) - ((p ^ (j - 1)).totient : ℝ) := by
    exact_mod_cast hZ
  rw [hR]
  by_cases hj1 : j = 1
  · subst hj1
    simp only [ite_true, pow_one, Nat.sub_self, pow_zero, Nat.totient_one, Nat.cast_one]
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    ring
  · simp only [hj1, ite_false]
    have hj_ge2 : 2 ≤ j := by omega
    rw [Nat.totient_prime_pow hp hj, Nat.totient_prime_pow hp (by omega : 0 < j - 1)]
    push_cast [Nat.cast_sub hp.one_le]
    have hexp : j - 1 = (j - 2) + 1 := by omega
    have hexp2 : j - 1 - 1 = j - 2 := by omega
    rw [hexp2, hexp, pow_succ]
    ring

private lemma phiStarNat_eq_zero_of_two_dvd_not_four_dvd {q : ℕ} (h2 : 2 ∣ q) (h4 : ¬ 4 ∣ q) :
    phiStarNat q = 0 := by
  rcases h2 with ⟨m, rfl⟩
  have hm_odd : ¬ 2 ∣ m := fun ⟨k, hk⟩ => h4 ⟨k, by omega⟩
  have hcop : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_odd
  have hmul : phiStarAF (2 * m) = phiStarAF 2 * phiStarAF m :=
    phiStarAF_isMultiplicative.map_mul_of_coprime hcop
  have h2zero : (phiStarNat 2 : ℝ) = 0 := by
    have := phiStarNat_prime_pow Nat.prime_two one_pos
    simpa using this
  have h2zeroN : phiStarNat 2 = 0 := by exact_mod_cast h2zero
  have hZ : (phiStarNat (2 * m) : ℤ) = 0 := by
    simpa [phiStarAF, h2zeroN] using hmul
  exact_mod_cast hZ

private def dvdIdAF (h : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun d => if d ∣ h then (d : ℤ) else 0, by simp⟩

private lemma dvdIdAF_isMultiplicative (h : ℕ) : (dvdIdAF h).IsMultiplicative := by
  refine ⟨by simp [dvdIdAF], ?_⟩
  intro m n hcop
  simp only [dvdIdAF, ArithmeticFunction.coe_mk]
  by_cases hm : m ∣ h <;> by_cases hn : n ∣ h
  · have hmn : m * n ∣ h := hcop.mul_dvd_of_dvd_of_dvd hm hn
    simp [hm, hn, hmn]
  · have hmn : ¬ m * n ∣ h := fun h1 => hn (dvd_trans (dvd_mul_left n m) h1)
    simp [hm, hn, hmn]
  · have hmn : ¬ m * n ∣ h := fun h1 => hm (dvd_trans (dvd_mul_right m n) h1)
    simp [hm, hn, hmn]
  · have hmn : ¬ m * n ∣ h := fun h1 => hm (dvd_trans (dvd_mul_right m n) h1)
    simp [hm, hn, hmn]

private def ramanujanAF (h : ℕ) : ArithmeticFunction ℤ :=
  dvdIdAF h * ArithmeticFunction.moebius

private lemma ramanujanAF_isMultiplicative (h : ℕ) : (ramanujanAF h).IsMultiplicative :=
  (dvdIdAF_isMultiplicative h).mul ArithmeticFunction.isMultiplicative_moebius

private lemma ramanujanAF_apply_eq (q h : ℕ) (hq : 0 < q) :
    ((ramanujanAF h q : ℤ) : ℝ) =
      ∑ d ∈ (q.gcd h).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ) := by
  have hZ : ramanujanAF h q =
      ∑ d ∈ (q.gcd h).divisors, (d : ℤ) * ArithmeticFunction.moebius (q / d) := by
    unfold ramanujanAF
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e =>
      dvdIdAF h d * ArithmeticFunction.moebius e)]
    have hsub : (q.gcd h).divisors = q.divisors.filter (fun d => d ∣ h) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      have hgcd_ne : q.gcd h ≠ 0 := (Nat.gcd_pos_of_pos_left h hq).ne'
      have hq_ne : q ≠ 0 := hq.ne'
      tauto
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [dvdIdAF, ArithmeticFunction.coe_mk]
    split_ifs <;> simp
  rw [hZ]
  push_cast
  rfl

private lemma ramanujanAF_eq_zero_of_four_dvd_odd {q h : ℕ}
    (h4 : 4 ∣ q) (hodd : ¬ Even h) :
    (∑ d ∈ (q.gcd h).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)) = 0 := by
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd_dvd_gcd : d ∣ q.gcd h := Nat.dvd_of_mem_divisors hd
  have hd_dvd_q : d ∣ q := dvd_trans hd_dvd_gcd (Nat.gcd_dvd_left q h)
  have hd_dvd_h : d ∣ h := dvd_trans hd_dvd_gcd (Nat.gcd_dvd_right q h)
  have hd_odd : ¬ 2 ∣ d := fun h2d => hodd (even_iff_two_dvd.mpr (dvd_trans h2d hd_dvd_h))
  have hcop : Nat.Coprime 4 d := by
    have h2 : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hd_odd
    simpa using h2.pow_left 2
  have h4_dvd_div : 4 ∣ q / d := by
    have hmul : d * (q / d) = q := Nat.mul_div_cancel' hd_dvd_q
    rw [← hmul] at h4
    exact hcop.dvd_of_dvd_mul_left h4
  have hnot_sf : ¬ Squarefree (q / d) := by
    intro hsf
    have h22 : 2 * 2 ∣ q / d := by simpa using h4_dvd_div
    exact Nat.prime_two.not_isUnit (hsf 2 h22)
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf]
  simp

private lemma ramanujanAF_prime_pow {p j h : ℕ} (hp : Nat.Prime p) (hj : 0 < j) :
    ((ramanujanAF h (p ^ j) : ℤ) : ℝ) =
      if p ^ j ∣ h then (Nat.totient (p ^ j) : ℝ)
      else if p ^ (j - 1) ∣ h then -((p : ℝ) ^ (j - 1)) else 0 := by
  have hZ : ramanujanAF h (p ^ j) =
      dvdIdAF h (p ^ j) - dvdIdAF h (p ^ (j - 1)) := by
    unfold ramanujanAF
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e =>
      dvdIdAF h d * ArithmeticFunction.moebius e)]
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hj_eq : j + 1 = (j - 1) + 1 + 1 := by omega
    rw [hj_eq, Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : ∑ i ∈ Finset.range (j - 1),
        dvdIdAF h (p ^ i) * ArithmeticFunction.moebius (p ^ j / p ^ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Nat.pow_div (by omega) hp.pos]
      have hsq : ¬ Squarefree (p ^ (j - i)) := by
        intro hsf
        have h2dvd : p * p ∣ p ^ (j - i) := by
          rw [← pow_two]
          exact pow_dvd_pow p (by omega)
        exact hp.not_isUnit (hsf p h2dvd)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, mul_zero]
    rw [hzero, zero_add]
    have hdiv1 : p ^ j / p ^ (j - 1) = p := by
      rw [Nat.pow_div (by omega) hp.pos]
      have : j - (j - 1) = 1 := by omega
      rw [this, pow_one]
    have hdiv2 : p ^ j / p ^ (j - 1 + 1) = 1 := by
      have : j - 1 + 1 = j := by omega
      rw [this, Nat.div_self (pow_pos hp.pos j)]
    have hidx : j - 1 + 1 = j := by omega
    rw [hdiv1, hdiv2, hidx, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hp]
    ring
  rw [hZ]
  simp only [dvdIdAF, ArithmeticFunction.coe_mk]
  by_cases hpj : p ^ j ∣ h
  · have hpj1 : p ^ (j - 1) ∣ h := dvd_trans (pow_dvd_pow p (Nat.sub_le j 1)) hpj
    simp only [hpj, hpj1, ite_true]
    rw [Nat.totient_prime_pow hp hj]
    push_cast [Nat.cast_sub hp.one_le]
    have : (p : ℝ) ^ j = (p : ℝ) ^ (j - 1) * (p : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ]
    rw [this]
    ring
  · by_cases hpj1 : p ^ (j - 1) ∣ h
    · simp only [hpj, hpj1, ite_false, ite_true]
      push_cast
      ring
    · simp [hpj, hpj1]

private lemma totient_prime_pow_real {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) :
    (Nat.totient (p ^ k) : ℝ) = (p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) := by
  rw [Nat.totient_prime_pow hp hk]
  push_cast [Nat.cast_sub hp.one_le]
  rfl

private lemma local_prime_pow_sum {p a h : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (heven : Even h) :
    1 + (∑ j ∈ Finset.Icc 1 a,
      (phiStarNat (p ^ j) : ℝ) * (p : ℝ) ^ j * ((ramanujanAF h (p ^ j) : ℤ) : ℝ) /
        ((Nat.totient (p ^ j) : ℝ) ^ 2 * sigmaLocal h p)) =
      if p ^ a ∣ h then (Nat.totient (p ^ a) : ℝ) else 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
  have hterm : ∀ j, 0 < j →
      (phiStarNat (p ^ j) : ℝ) * (p : ℝ) ^ j * ((ramanujanAF h (p ^ j) : ℤ) : ℝ) /
        ((Nat.totient (p ^ j) : ℝ) ^ 2 * sigmaLocal h p) =
      (if j = 1 then (p : ℝ) - 2 else (p : ℝ) ^ (j - 2) * ((p : ℝ) - 1) ^ 2) *
        (p : ℝ) ^ j *
        (if p ^ j ∣ h then (Nat.totient (p ^ j) : ℝ)
          else if p ^ (j - 1) ∣ h then -((p : ℝ) ^ (j - 1)) else 0) /
        ((Nat.totient (p ^ j) : ℝ) ^ 2 * sigmaLocal h p) := by
    intro j hj
    rw [phiStarNat_prime_pow hp hj, ramanujanAF_prime_pow hp hj]
  induction a with
  | zero => exact absurd ha (Nat.lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton]
      rw [hterm 1 one_pos]
      simp only [ite_true, pow_one, Nat.sub_self, pow_zero, one_dvd]
      have htot1 : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
        simpa using totient_prime_pow_real hp one_pos
      rw [htot1]
      unfold sigmaLocal
      by_cases hph : p ∣ h
      · simp only [hph, ite_true]
        field_simp [hp_ne, hp1_ne]
        ring
      · simp only [hph, ite_false]
        have hp_ne2 : p ≠ 2 := by
          intro h2
          subst h2
          exact hph (even_iff_two_dvd.mp heven)
        have hp2_ne : (p : ℝ) - 2 ≠ 0 := by
          have : (3 : ℝ) ≤ (p : ℝ) := by
            have := hp.two_le
            exact_mod_cast (by omega : 3 ≤ p)
          linarith
        field_simp [hp_ne, hp1_ne, hp2_ne]
        ring
    | succ k =>
      set m : ℕ := k + 1 with hm_def
      have hm_pos : 0 < m := Nat.succ_pos k
      have hih := ih hm_pos
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ← add_assoc, hih,
        hterm (m + 1) (Nat.succ_pos m)]
      have hm1_ne1 : m + 1 ≠ 1 := by omega
      have hsub1 : m + 1 - 1 = m := by omega
      have hsub2 : m + 1 - 2 = k := by omega
      simp only [hm1_ne1, ite_false, hsub1, hsub2]
      by_cases hpm1 : p ^ (m + 1) ∣ h
      · have hpm : p ^ m ∣ h := dvd_trans (pow_dvd_pow p (Nat.le_succ m)) hpm1
        have hph : p ∣ h := dvd_trans (dvd_pow_self p hm_pos.ne') hpm
        simp only [hpm1, hpm, ite_true, sigmaLocal, hph]
        rw [totient_prime_pow_real hp hm_pos, totient_prime_pow_real hp (Nat.succ_pos m)]
        have hm_sub : m - 1 = k := by omega
        rw [hm_sub, hsub1]
        have hp_pow_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp_ne
        have hp_m : (p : ℝ) ^ m = (p : ℝ) ^ k * (p : ℝ) := by rw [hm_def, pow_succ]
        have hp_m1 : (p : ℝ) ^ (m + 1) = (p : ℝ) ^ k * (p : ℝ) * (p : ℝ) := by
          rw [pow_succ, hp_m]
        rw [hp_m, hp_m1]
        field_simp [hp_ne, hp1_ne, hp_pow_ne]
        ring
      · by_cases hpm : p ^ m ∣ h
        · have hph : p ∣ h := dvd_trans (dvd_pow_self p hm_pos.ne') hpm
          simp only [hpm1, hpm, ite_false, ite_true, sigmaLocal, hph]
          rw [totient_prime_pow_real hp hm_pos, totient_prime_pow_real hp (Nat.succ_pos m)]
          have hm_sub : m - 1 = k := by omega
          rw [hm_sub, hsub1]
          have hp_pow_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp_ne
          have hp_m : (p : ℝ) ^ m = (p : ℝ) ^ k * (p : ℝ) := by rw [hm_def, pow_succ]
          have hp_m1 : (p : ℝ) ^ (m + 1) = (p : ℝ) ^ k * (p : ℝ) * (p : ℝ) := by
            rw [pow_succ, hp_m]
          rw [hp_m, hp_m1]
          field_simp [hp_ne, hp1_ne, hp_pow_ne]
          ring
        · simp only [hpm1, hpm, ite_false, mul_zero, zero_div, add_zero]

private noncomputable def localWeightAF (h : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => if q = 0 then 0 else
    (phiStarNat q : ℝ) * (q : ℝ) * ((ramanujanAF h q : ℤ) : ℝ) /
      ((Nat.totient q : ℝ) ^ 2 * ∏ p ∈ q.primeFactors, sigmaLocal h p), by simp⟩

private lemma localWeightAF_isMultiplicative (h : ℕ) : (localWeightAF h).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · have h1 : ramanujanAF h 1 = 1 := (ramanujanAF_isMultiplicative h).1
    simp [localWeightAF, phiStarNat, h1]
  · intro m n hcop
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [localWeightAF]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [localWeightAF]
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
    simp only [localWeightAF, ArithmeticFunction.coe_mk, hm0, hn0, hmn0, ite_false]
    have hphiS : (phiStarNat (m * n) : ℝ) = (phiStarNat m : ℝ) * (phiStarNat n : ℝ) := by
      have hZ := phiStarAF_isMultiplicative.map_mul_of_coprime hcop
      simp only [phiStarAF, ArithmeticFunction.coe_mk] at hZ
      exact_mod_cast hZ
    have hram : ((ramanujanAF h (m * n) : ℤ) : ℝ) =
        ((ramanujanAF h m : ℤ) : ℝ) * ((ramanujanAF h n : ℤ) : ℝ) := by
      have hZ := (ramanujanAF_isMultiplicative h).map_mul_of_coprime hcop
      exact_mod_cast hZ
    have htot : (Nat.totient (m * n) : ℝ) = (Nat.totient m : ℝ) * (Nat.totient n : ℝ) := by
      rw [Nat.totient_mul hcop, Nat.cast_mul]
    have hpf_disj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
    have hpf_union : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
      Nat.primeFactors_mul hm0 hn0
    have hsig : (∏ p ∈ (m * n).primeFactors, sigmaLocal h p) =
        (∏ p ∈ m.primeFactors, sigmaLocal h p) * (∏ p ∈ n.primeFactors, sigmaLocal h p) := by
      rw [hpf_union, Finset.prod_union hpf_disj]
    rw [hphiS, hram, htot, hsig, Nat.cast_mul]
    ring

private lemma sum_localWeightAF_eq (N h : ℕ) (hN : 0 < N) (heven : Even h) :
    (∑ q ∈ N.divisors, localWeightAF h q) =
      if N ∣ h then (Nat.totient N : ℝ) else 0 := by
  let G : ArithmeticFunction ℝ := localWeightAF h * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hG_mult : G.IsMultiplicative :=
    (localWeightAF_isMultiplicative h).mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hG_apply : ∀ m, 0 < m → G m = ∑ q ∈ m.divisors, localWeightAF h q := by
    intro m _
    exact ArithmeticFunction.coe_mul_zeta_apply
  rw [← hG_apply N hN]
  have hfac := hG_mult.multiplicative_factorization G hN.ne'
  rw [hfac, Finsupp.prod, Nat.support_factorization]
  have hprime_eval : ∀ p ∈ N.primeFactors,
      G (p ^ N.factorization p) =
        if p ^ N.factorization p ∣ h then (Nat.totient (p ^ N.factorization p) : ℝ) else 0 := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have ha : 0 < N.factorization p := Nat.Prime.factorization_pos_of_dvd hpp hN.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    rw [hG_apply (p ^ N.factorization p) (pow_pos hpp.pos _)]
    rw [Nat.divisors_prime_pow hpp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
    have h0 : localWeightAF h (p ^ 0) = 1 := by
      rw [pow_zero]
      exact (localWeightAF_isMultiplicative h).1
    rw [h0]
    have hIco : Finset.Ico 1 (N.factorization p + 1) = Finset.Icc 1 (N.factorization p) := rfl
    rw [hIco]
    have hcongr :
        (∑ j ∈ Finset.Icc 1 (N.factorization p), localWeightAF h (p ^ j)) =
        ∑ j ∈ Finset.Icc 1 (N.factorization p),
          (phiStarNat (p ^ j) : ℝ) * (p : ℝ) ^ j * ((ramanujanAF h (p ^ j) : ℤ) : ℝ) /
            ((Nat.totient (p ^ j) : ℝ) ^ 2 * sigmaLocal h p) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
      have hpj_ne : p ^ j ≠ 0 := (pow_pos hpp.pos j).ne'
      simp only [localWeightAF, ArithmeticFunction.coe_mk, hpj_ne, ite_false,
        Nat.primeFactors_pow p hj_pos.ne', hpp.primeFactors, Finset.prod_singleton, Nat.cast_pow]
    rw [hcongr]
    exact local_prime_pow_sum hpp ha heven
  rw [Finset.prod_congr rfl hprime_eval]
  by_cases hNh : N ∣ h
  · simp only [hNh, ite_true]
    have hall : ∀ p ∈ N.primeFactors, p ^ N.factorization p ∣ h := fun p _ =>
      dvd_trans (Nat.ordProj_dvd N p) hNh
    have hprod_tot :
        (∏ p ∈ N.primeFactors,
          if p ^ N.factorization p ∣ h then (Nat.totient (p ^ N.factorization p) : ℝ) else 0) =
        ∏ p ∈ N.primeFactors, (Nat.totient (p ^ N.factorization p) : ℝ) := by
      refine Finset.prod_congr rfl fun p hp => by simp [hall p hp]
    rw [hprod_tot]
    have htot_fac := totientAF_isMultiplicative.multiplicative_factorization totientAF hN.ne'
    simp only [totientAF, ArithmeticFunction.coe_mk] at htot_fac
    rw [Finsupp.prod, Nat.support_factorization] at htot_fac
    have htot_facR : (Nat.totient N : ℝ) =
        ∏ p ∈ N.primeFactors, (Nat.totient (p ^ N.factorization p) : ℝ) := by
      exact_mod_cast htot_fac
    rw [htot_facR]
  · simp only [hNh, ite_false]
    have hex : ∃ p ∈ N.primeFactors, ¬ p ^ N.factorization p ∣ h := by
      by_contra hall
      push Not at hall
      apply hNh
      have hN_eq : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
        have := Nat.prod_factorization_pow_eq_self hN.ne'
        rw [Finsupp.prod, Nat.support_factorization] at this
        exact this.symm
      rw [hN_eq]
      have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
          (∀ p ∈ s, p ^ N.factorization p ∣ h) → (∏ p ∈ s, p ^ N.factorization p) ∣ h := by
        intro s
        induction s using Finset.induction_on with
        | empty => intros; simp
        | insert a t hat ih =>
          intro hpr hdvd
          rw [Finset.prod_insert hat]
          have hcop : Nat.Coprime (a ^ N.factorization a) (∏ p ∈ t, p ^ N.factorization p) := by
            refine Nat.Coprime.prod_right fun p hp => ?_
            have hap : a ≠ p := fun hEq => hat (hEq ▸ hp)
            exact ((Nat.coprime_primes (hpr a (Finset.mem_insert_self a t))
              (hpr p (Finset.mem_insert_of_mem hp))).mpr hap).pow _ _
          exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
            (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
              (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))
      exact hprod_dvd N.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) hall
    rcases hex with ⟨p, hp, hndvd⟩
    exact Finset.prod_eq_zero hp (by simp [hndvd])

end GouPrimitiveConductorProjectionAux

theorem Conjectures.Goldbach.GouPrimitiveConductorProjection : (by
  classical
  exact let S := fun h : ℕ => (2 : ℝ) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

    let K := fun q h : ℕ =>
      let Sq := ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
        if p ∣ h then (p:ℝ) / ((p:ℝ)-1) else (p:ℝ)*((p:ℝ)-2)/((p:ℝ)-1)^2 else 1
      let c := ∑ d ∈ (q.gcd h).divisors, (d:ℝ) * (ArithmeticFunction.moebius (q/d):ℝ)
      (q:ℝ)/(Nat.totient q:ℝ)^2 * c * Sq
    let φ := fun q : ℕ => if h : q=0 then 0 else
      letI : NeZero q := ⟨h⟩
      if q=1 then 1 else (prim q).card
    ∀ N h : ℕ, 0<N → 0<h →
      (∑ q ∈ N.divisors, (φ q:ℝ) * K q h) =
        if N ∣ h ∧ Even h then (Nat.totient N:ℝ)*S h else 0) := by
  classical
  dsimp only
  intro N h hN hh
  have hphi_eq : ∀ q : ℕ,
      (if hq : q = 0 then 0 else
        letI : NeZero q := ⟨hq⟩
        if q = 1 then 1 else
          (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card) =
      GouPrimitiveConductorProjectionAux.phiStarNat q := by
    intro q
    unfold GouPrimitiveConductorProjectionAux.phiStarNat
    rfl
  by_cases heven : Even h
  · simp only [heven, and_true]
    have hterm_eq : ∀ q ∈ N.divisors,
        ((if hq : q = 0 then 0 else
          letI : NeZero q := ⟨hq⟩
          if q = 1 then 1 else
            (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℕ) : ℝ) *
        ((q : ℝ) / (Nat.totient q : ℝ) ^ 2 *
          (∑ d ∈ (q.gcd h).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)) *
          ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
            if p ∣ h then (p : ℝ) / ((p : ℝ) - 1) else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2
            else 1) =
        GouPrimitiveConductorProjectionAux.localWeightAF h q *
          ((2 : ℝ) * (∏' p : ℕ, GouPrimitiveConductorProjectionAux.twinFactor p) *
            ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      intro q hq
      have hq_pos : 0 < q := Nat.pos_of_mem_divisors hq
      rw [hphi_eq q]
      have hprod_ne : (∏ p ∈ q.primeFactors, GouPrimitiveConductorProjectionAux.sigmaLocal h p) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
        exact GouPrimitiveConductorProjectionAux.sigmaLocal_ne_zero_of_even heven
          (Nat.prime_of_mem_primeFactors hp)
      have hSq :
          (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
            if p ∣ h then (p : ℝ) / ((p : ℝ) - 1) else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2
            else 1) =
          ((2 : ℝ) * (∏' p : ℕ, GouPrimitiveConductorProjectionAux.twinFactor p) *
            ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) /
          (∏ p ∈ q.primeFactors, GouPrimitiveConductorProjectionAux.sigmaLocal h p) := by
        rw [eq_div_iff hprod_ne]
        exact GouPrimitiveConductorProjectionAux.tprod_localFactor_mul_sigma_eq_S hq_pos hh heven
      rw [hSq, ← GouPrimitiveConductorProjectionAux.ramanujanAF_apply_eq q h hq_pos]
      simp only [GouPrimitiveConductorProjectionAux.localWeightAF, ArithmeticFunction.coe_mk,
        hq_pos.ne', ite_false]
      ring
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul,
      GouPrimitiveConductorProjectionAux.sum_localWeightAF_eq N h hN heven]
    by_cases hNh : N ∣ h
    · simp only [hNh, ite_true]
      rfl
    · simp [hNh]
  · simp only [heven, and_false, ite_false]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_pos : 0 < q := Nat.pos_of_mem_divisors hq
    rw [hphi_eq q]
    by_cases h2q : 2 ∣ q
    · by_cases h4q : 4 ∣ q
      · have hram0 := GouPrimitiveConductorProjectionAux.ramanujanAF_eq_zero_of_four_dvd_odd
          h4q heven
        rw [hram0]
        simp
      · have hphi0 := GouPrimitiveConductorProjectionAux.phiStarNat_eq_zero_of_two_dvd_not_four_dvd
          h2q h4q
        rw [hphi0]
        simp
    · have hSq0 := GouPrimitiveConductorProjectionAux.tprod_localFactor_eq_zero_of_odd
        hh heven h2q
      change (GouPrimitiveConductorProjectionAux.phiStarNat q : ℝ) *
        ((q : ℝ) / (Nat.totient q : ℝ) ^ 2 *
          (∑ d ∈ (q.gcd h).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)) *
          (∏' p : ℕ, GouPrimitiveConductorProjectionAux.localFactor q h p)) = 0
      rw [hSq0]
      simp
