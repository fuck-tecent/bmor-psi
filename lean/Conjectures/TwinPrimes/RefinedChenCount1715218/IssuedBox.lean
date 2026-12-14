import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedPhase
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedScale
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedChars
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedEnergy
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedMass
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedRows
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad

/-
Adapted from the Goldbach-Proofs contributors, Apache-2.0.
Sources at ef86c8cf0973cda7d79612cc4c2e2555dd69f720 are listed below.
The small conductor estimates here use CosetLograngeAp, as in
PrimeSquareMinusTwoUpperSieve. Local dispersion declarations are renamed.
-/


open TwinSwitch.Disp

section ReboundDispS1Sum

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Sum
section PartDispS1Characters

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

lemma sum_char_pair_on_units {q w : ℕ} [NeZero q] [NeZero w] (hqw : q ∣ w)
    (χ ψ : DirichletCharacter ℂ q) :
    (∑ a ∈ (range w).filter (fun a => Nat.Coprime a w),
        χ (a : ZMod q) * conj (ψ (a : ZMod q))) =
      if χ = ψ then (w.totient : ℂ) else 0 := by
  let χw := DirichletCharacter.changeLevel hqw χ
  let ψw := DirichletCharacter.changeLevel hqw ψ
  have heq : χw = ψw ↔ χ = ψ := by
    constructor
    · intro h
      apply DirichletCharacter.changeLevel_injective hqw
      exact h
    · rintro rfl
      rfl
  have hsum : (∑ a ∈ (range w).filter (fun a => Nat.Coprime a w),
        χ (a : ZMod q) * conj (ψ (a : ZMod q))) =
        ∑ b : ZMod w, χw b * conj (ψw b) := by
    rw [sum_filter]
    refine sum_bij (fun a _ => (a : ZMod w)) ?_ ?_ ?_ ?_
    · intro a _
      exact mem_univ _
    · intro a ha b hb h
      have ht := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
        ZMod.val_natCast_of_lt (mem_range.mp hb)] using ht
    · intro b _
      exact ⟨b.val, mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
    · intro a _
      by_cases ha : Nat.Coprime a w
      · rw [ite_eq_left ha, show χw (a : ZMod w) = χ (a : ZMod q) from
          changeLevel_apply_nat hqw χ ha, show ψw (a : ZMod w) = ψ (a : ZMod q) from
          changeLevel_apply_nat hqw ψ ha]
      · rw [ite_eq_right ha, MulChar.map_nonunit χw (fun hu => ha ((ZMod.isUnit_iff_coprime _ _).mp hu)),
          zero_mul]
  rw [hsum, char_pair_orthogonal χw ψw]
  exact if_congr heq rfl rfl

lemma primitiveCharacter_mod_period {q f : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hcf : χ.conductor ∣ f) (n : ℕ) (hn : Nat.Coprime n q) :
    χ.primitiveCharacter ((n % f : ℕ) : ZMod χ.conductor) = χ (n : ZMod q) := by
  have hcast : ((n % f : ℕ) : ZMod χ.conductor) = (n : ZMod χ.conductor) := by
    calc
      _ = (((n % f) % χ.conductor : ℕ) : ZMod χ.conductor) :=
        (ZMod.natCast_mod _ _).symm
      _ = ((n % χ.conductor : ℕ) : ZMod χ.conductor) := by
        rw [Nat.mod_mod_of_dvd n hcf]
      _ = _ := ZMod.natCast_mod _ _
  rw [hcast]
  have h := changeLevel_apply_nat χ.conductor_dvd_level χ.primitiveCharacter hn
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  exact h.symm

 
theorem norm_bump_char_pair_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q w L M : ℕ) [NeZero q] [NeZero w], q ∣ w → 1 ≤ M →
        ∀ χ ψ : DirichletCharacter ℂ q,
          χ.conductor ≤ L → ψ.conductor ≤ L →
          ‖(∑ m ∈ (Icc 1 (3 * M)).filter (fun m => Nat.Coprime m w),
              bumpC ((m : ℝ) / M) * (χ (m : ZMod q) * conj (ψ (m : ZMod q)))) -
            ((M : ℂ) / w) * bumpHat 0 * (if χ = ψ then (w.totient : ℂ) else 0)‖ ≤
            C * (L : ℝ) ^ 2 * w.divisors.card := by
  obtain ⟨C, hC, hs⟩ := norm_bump_coprime_periodic_mean
  refine ⟨C, hC, ?_⟩
  intro q w L M _ _ hqw hM χ ψ hχ hψ
  let f := Nat.lcm χ.conductor ψ.conductor
  have hf : 0 < f := Nat.lcm_pos (Nat.pos_of_ne_zero χ.conductor_ne_zero)
    (Nat.pos_of_ne_zero ψ.conductor_ne_zero)
  have hfq : f ∣ q := Nat.lcm_dvd χ.conductor_dvd_level ψ.conductor_dvd_level
  have hfw := hfq.trans hqw
  have hfL : f ≤ L ^ 2 := (Nat.lcm_le_mul (Nat.pos_of_ne_zero χ.conductor_ne_zero)
    (Nat.pos_of_ne_zero ψ.conductor_ne_zero)).trans (by rw [pow_two]; exact Nat.mul_le_mul hχ hψ)
  let A (n : ℕ) := χ.primitiveCharacter (n : ZMod χ.conductor) *
    conj (ψ.primitiveCharacter (n : ZMod ψ.conductor))
  have hA : ∀ n < f, ‖A n‖ ≤ 1 := by
    intro n _
    unfold A
    rw [norm_mul, Complex.norm_conj]
    calc _ ≤ 1 * ‖ψ.primitiveCharacter (n : ZMod ψ.conductor)‖ :=
          mul_le_mul_of_nonneg_right (χ.primitiveCharacter.norm_le_one _) (norm_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using ψ.primitiveCharacter.norm_le_one (n : ZMod ψ.conductor)
  have hEval (m : ℕ) (hm : Nat.Coprime m w) :
      A (m % f) = χ (m : ZMod q) * conj (ψ (m : ZMod q)) := by
    have hmq := hm.of_dvd_right hqw
    unfold A
    rw [primitiveCharacter_mod_period χ (Nat.dvd_lcm_left _ _) m hmq,
        primitiveCharacter_mod_period ψ (Nat.dvd_lcm_right _ _) m hmq]
  have hm : coprimePeriodicMean w f A =
      (w : ℂ)⁻¹ * (if χ = ψ then (w.totient : ℂ) else 0) := by
    rw [coprimePeriodicMean_eq_units w f (NeZero.pos w) hf hfw]
    congr 1
    calc
      _ = ∑ m ∈ (range w).filter (fun m => Nat.Coprime m w),
          χ (m : ZMod q) * conj (ψ (m : ZMod q)) :=
        sum_congr rfl fun m hm => hEval m (mem_filter.mp hm).2
      _ = _ := sum_char_pair_on_units hqw χ ψ
  have hsum : (∑ m ∈ (Icc 1 (3*M)).filter (fun m => Nat.Coprime m w),
      bumpC ((m : ℝ) / M) * A (m % f)) =
      ∑ m ∈ (Icc 1 (3*M)).filter (fun m => Nat.Coprime m w),
        bumpC ((m : ℝ) / M) * (χ (m : ZMod q) * conj (ψ (m : ZMod q))) := by
    apply sum_congr rfl
    intro m hm
    rw [hEval m (mem_filter.mp hm).2]
  have ht := hs w f (3*M) M 0 1 A (NeZero.pos w) hf hM le_rfl
    (by push_cast; ring_nf; exact le_rfl) zero_le_one hA
  simp only [sub_zero, mul_one] at ht
  rw [hm, hsum] at ht
  have he : (M : ℂ) * bumpHat 0 * ((w : ℂ)⁻¹ * (if χ = ψ then (w.totient : ℂ) else 0)) =
      ((M : ℂ) / w) * bumpHat 0 * (if χ = ψ then (w.totient : ℂ) else 0) := by
    rw [div_eq_mul_inv]
    ring
  rw [he] at ht
  exact ht.trans (by gcongr; exact_mod_cast hfL)

end

end TwinSwitch.RChenDisp

end PartDispS1Characters

section PartDispS1Polynomial

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

def shortCharacterPoly {q : ℕ} (D : Finset (DirichletCharacter ℂ q))
    (a : DirichletCharacter ℂ q → ℂ) (m : ℕ) : ℂ :=
  ∑ χ ∈ D, a χ * χ (m : ZMod q)

theorem norm_weighted_shortCharacterPoly_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q w L M : ℕ) [NeZero q] [NeZero w],
        q ∣ w → 1 ≤ M →
        ∀ (D : Finset (DirichletCharacter ℂ q)) (a : DirichletCharacter ℂ q → ℂ),
          (∀ χ ∈ D, χ.conductor ≤ L) →
          ‖(∑ m ∈ (Icc 1 (3 * M)).filter (fun m => Nat.Coprime m w),
              bumpC ((m : ℝ) / M) * (shortCharacterPoly D a m * conj (shortCharacterPoly D a m))) -
            ((M : ℂ) / w) * bumpHat 0 * w.totient * (∑ χ ∈ D, a χ * conj (a χ))‖ ≤
            C * (L : ℝ) ^ 2 * w.divisors.card * (∑ χ ∈ D, ‖a χ‖) ^ 2 := by
  obtain ⟨C, hC, hPair⟩ := norm_bump_char_pair_mean
  refine ⟨C, hC, ?_⟩
  intro q w L M _ _ hqw hM D a hD
  let S := (Icc 1 (3 * M)).filter (fun m => Nat.Coprime m w)
  let K (χ ψ : DirichletCharacter ℂ q) := a χ * conj (a ψ)
  let P (χ ψ : DirichletCharacter ℂ q) :=
    ∑ m ∈ S, bumpC ((m : ℝ) / M) * (χ (m : ZMod q) * conj (ψ (m : ZMod q)))
  let H := ((M : ℂ) / w) * bumpHat 0
  let Z (χ ψ : DirichletCharacter ℂ q) := H * (if χ = ψ then (w.totient : ℂ) else 0)
  have hAt (m : ℕ) :
      bumpC ((m : ℝ) / M) * (shortCharacterPoly D a m * conj (shortCharacterPoly D a m)) =
        ∑ χ ∈ D, ∑ ψ ∈ D, K χ ψ * (bumpC ((m : ℝ) / M) *
          (χ (m : ZMod q) * conj (ψ (m : ZMod q)))) := by
    unfold shortCharacterPoly
    simp only [map_sum, map_mul, sum_mul, mul_sum]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro χ _
    apply sum_congr rfl
    intro ψ _
    unfold K
    ring
  have hMain : (∑ m ∈ S, bumpC ((m : ℝ) / M) *
      (shortCharacterPoly D a m * conj (shortCharacterPoly D a m))) =
        ∑ χ ∈ D, ∑ ψ ∈ D, K χ ψ * P χ ψ := by
    rw [sum_congr rfl (fun m _ => hAt m), sum_comm]
    apply sum_congr rfl
    intro χ _
    rw [sum_comm]
    simp only [P, mul_sum]
  have hZero : H * w.totient * (∑ χ ∈ D, a χ * conj (a χ)) =
      ∑ χ ∈ D, ∑ ψ ∈ D, K χ ψ * Z χ ψ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro χ hχ
    rw [sum_eq_single_of_mem χ hχ]
    · simp [Z, K]
      ring
    · intro ψ _ hne
      simp [Z, Ne.symm hne]
  change ‖(∑ m ∈ S, _) - H * w.totient * _‖ ≤ _
  rw [hMain, hZero, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ χ ∈ D, ∑ ψ ∈ D, (‖a χ‖ * ‖a ψ‖) *
        (C * (L : ℝ) ^ 2 * w.divisors.card) := by
      apply sum_le_sum
      intro χ hχ
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun ψ hψ => ?_)
      rw [← mul_sub, norm_mul]
      dsimp only [K]
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hPair q w L M hqw hM χ ψ (hD χ hχ) (hD ψ hψ)) (by positivity)
    _ = _ := by
      have hinner (χ : DirichletCharacter ℂ q) :
          (∑ ψ ∈ D, (‖a χ‖ * ‖a ψ‖) * (C * (L : ℝ) ^ 2 * w.divisors.card)) =
          ‖a χ‖ * ((∑ ψ ∈ D, ‖a ψ‖) * (C * (L : ℝ) ^ 2 * w.divisors.card)) := by
        rw [sum_mul, mul_sum]
        apply sum_congr rfl
        intro ψ _
        ring
      rw [sum_congr rfl (fun χ _ => hinner χ), ← sum_mul]
      ring

lemma card_low_characters_le (q L : ℕ) [NeZero q] :
    ((univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ≤ L)).card ≤ L ^ 2 := by
  rw [Finset.card_eq_sum_ones, sum_by_conductor (d := q) (· ≤ L) (fun _ => (1 : ℕ))]
  calc
    _ ≤ ∑ f ∈ q.divisors.filter (fun f => f ≤ L), f := by
      apply sum_le_sum
      intro f hf
      have hf0 : f ≠ 0 := by
        by_contra h
        subst f
        exact NeZero.ne q (by simpa using Nat.dvd_of_mem_divisors (mem_filter.mp hf).1)
      let : NeZero f := ⟨hf0⟩
      simp only [sum_const, nsmul_eq_mul, mul_one]
      refine (card_filter_le _ _).trans ?_
      rw [card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact Nat.totient_le _
    _ ≤ ∑ f ∈ Icc 1 L, f := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
      intro f hf
      have hdiv := Nat.dvd_of_mem_divisors (mem_filter.mp hf).1
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv (NeZero.pos q), (mem_filter.mp hf).2⟩
    _ ≤ ∑ _f ∈ Icc 1 L, L := sum_le_sum fun f hf => (mem_Icc.mp hf).2
    _ = _ := by simp [Nat.card_Icc, pow_two]

end

end TwinSwitch.RChenDisp

end PartDispS1Polynomial

section PartDispS1

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

def s1Characters (q L : ℕ) : Finset (DirichletCharacter ℂ q) :=
  (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ≤ L)

def s1Coeff (I : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  χ ((2 : ZMod q)⁻¹) * ∑ n ∈ I, χ (n : ZMod q)

def s1Energy (I : Finset ℕ) (L q : ℕ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ b : ZMod q, classPartial I (· ≤ L) b * conj (classPartial I (· ≤ L) b)

lemma s1Energy_eq (I : Finset ℕ) (L q : ℕ) [NeZero q] :
    s1Energy I L q = ∑ b : ZMod q, classPartial I (· ≤ L) b * conj (classPartial I (· ≤ L) b) :=
  dite_eq_right (NeZero.ne q)

def s1Pair (I : Finset ℕ) (L q r s M : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 (3 * M), bumpC ((m : ℝ) / M) *
    (dispLow I L (q*r) m * conj (dispLow I L (q*s) m))

def s1PairMean (I : Finset ℕ) (L q r s M : ℕ) : ℂ :=
  let w := Nat.lcm (q*r) (q*s)
  (M : ℂ) * bumpHat 0 *
    ((q.totient : ℂ) * w.totient / ((w : ℂ) * ((q*r).totient : ℂ) * ((q*s).totient : ℂ))) *
    s1Energy I L q

lemma dispLow_eq_s1Poly (I : Finset ℕ) (L q r m : ℕ) [NeZero q] [NeZero (q*r)]
    (hodd : Odd (q*r)) (hR : ∀ f ≤ L, f ∣ q*r → f ∣ q)
    (hI : ∀ n ∈ I, Nat.Coprime n (q*r)) (hm : Nat.Coprime m (q*r)) :
    dispLow I L (q*r) m =
      (((q*r).totient : ℂ)⁻¹) * shortCharacterPoly (s1Characters q L) (s1Coeff I) m := by
  rw [dispLow_eq, lowRow_changeLevel I (dvd_mul_right q r) hR hodd hI hm]
  unfold lowRow charRow
  calc
    _ = (q.totient : ℂ) / ((q * r).totient : ℂ) *
        ((1 : ℂ) / (q.totient : ℂ) * shortCharacterPoly (s1Characters q L) (s1Coeff I) m) := by
      congr 1
      congr 1
      unfold shortCharacterPoly
      refine sum_congr ?_ ?_
      · ext χ; simp [s1Characters]
      · intro χ _
        unfold s1Coeff
        ring
    _ = _ := by
      have hφq : (q.totient : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
      field_simp [hφq]

lemma sum_s1Coeff_sq (I : Finset ℕ) (L q : ℕ) [NeZero q] (hq : Odd q) :
    (∑ χ ∈ s1Characters q L, s1Coeff I χ * conj (s1Coeff I χ)) =
      (q.totient : ℂ) * s1Energy I L q := by
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have h2 : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hq)
  rw [s1Energy_eq, classPartial_pair]
  unfold s1Characters
  rw [sum_filter]
  simp only [mul_sum]
  apply sum_congr rfl
  intro χ _
  by_cases hχ : χ.conductor ≤ L
  · have hnorm : ‖χ ((2 : ZMod q)⁻¹)‖ = 1 := by
      rw [char_of_inv_unit χ h2, norm_inv]
      obtain ⟨u, hu⟩ := h2
      rw [← hu, χ.unit_norm_eq_one, inv_one]
    have hU : χ ((2 : ZMod q)⁻¹) * conj (χ ((2 : ZMod q)⁻¹)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    simp only [hχ, ite_true, s1Coeff, map_mul, div_eq_mul_inv, map_inv₀, map_natCast]
    rw [mul_mul_mul_comm, hU, one_mul]
    field_simp
  · simp [hχ]

lemma sum_norm_s1Coeff_le (I : Finset ℕ) (L q : ℕ) [NeZero q] :
    ∑ χ ∈ s1Characters q L, ‖s1Coeff I χ‖ ≤ (L : ℝ) ^ 2 * I.card := by
  calc
    _ ≤ ∑ _χ ∈ s1Characters q L, (I.card : ℝ) := by
      apply sum_le_sum
      intro χ _
      unfold s1Coeff
      rw [norm_mul]
      have h : ‖∑ n ∈ I, χ (n : ZMod q)‖ ≤ I.card := by
        calc
          _ ≤ ∑ n ∈ I, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ I, (1 : ℝ) := sum_le_sum (fun n _ => χ.norm_le_one (n : ZMod q))
          _ = (I.card : ℝ) := by simp
      exact (mul_le_mul (χ.norm_le_one _) h (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast card_low_characters_le q L

theorem norm_s1Pair_sub_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I : Finset ℕ) (L q r s M : ℕ) [NeZero q] [NeZero (q*r)] [NeZero (q*s)],
        Odd q → Odd (q*r) → Odd (q*s) → 1 ≤ M →
        (∀ f ≤ L, f ∣ q*r → f ∣ q) → (∀ f ≤ L, f ∣ q*s → f ∣ q) →
        (∀ n ∈ I, Nat.Coprime n (q*r)) → (∀ n ∈ I, Nat.Coprime n (q*s)) →
        ‖s1Pair I L q r s M - s1PairMean I L q r s M‖ ≤
          let w := Nat.lcm (q*r) (q*s)
          C * (L : ℝ) ^ 2 * w.divisors.card * ((L : ℝ) ^ 2 * I.card) ^ 2 /
            (((q*r).totient : ℝ) * ((q*s).totient : ℝ)) := by
  obtain ⟨C, hC, hPoly⟩ := norm_weighted_shortCharacterPoly_mean
  refine ⟨C, hC, ?_⟩
  intro I L q r s M _ _ _ hq hqr hqs hM hR hS hIr hIs
  let w := Nat.lcm (q*r) (q*s)
  have hw : 0 < w := Nat.lcm_pos (NeZero.pos (q*r)) (NeZero.pos (q*s))
  let : NeZero w := ⟨hw.ne'⟩
  have hqw : q ∣ w := (dvd_mul_right q r).trans (Nat.dvd_lcm_left (q*r) (q*s))
  let P := shortCharacterPoly (s1Characters q L) (s1Coeff I)
  let U := (Icc 1 (3*M)).filter (fun m => Nat.Coprime m w)
  let a : ℂ := ((q*r).totient : ℂ)⁻¹ * ((q*s).totient : ℂ)⁻¹
  have ha : (s1Pair I L q r s M) = a *
      ∑ m ∈ U, bumpC ((m : ℝ)/M) * (P m * conj (P m)) := by
    unfold s1Pair
    rw [mul_sum]
    unfold U
    rw [sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases hm : Nat.Coprime m w
    · have hmR := hm.of_dvd_right (Nat.dvd_lcm_left (q*r) (q*s))
      have hmS := hm.of_dvd_right (Nat.dvd_lcm_right (q*r) (q*s))
      rw [ite_eq_left hm, dispLow_eq_s1Poly I L q r m hqr hR hIr hmR,
        dispLow_eq_s1Poly I L q s m hqs hS hIs hmS]
      simp only [map_mul, map_inv₀, map_natCast]
      unfold a P
      ring
    · have hfalse : ¬ (Nat.Coprime m (q*r) ∧ Nat.Coprime m (q*s)) := fun h =>
        hm ((h.1.mul_right h.2).of_dvd_right (Nat.lcm_dvd_mul _ _))
      rw [ite_eq_right hm]
      by_cases hmr : Nat.Coprime m (q*r)
      · have hms : ¬ Nat.Coprime m (q*s) := fun hh => hfalse ⟨hmr, hh⟩
        rw [dispLow_eq I L (q*s) m, lowRow_eq_zero_of_not_coprime I L m hms, map_zero, mul_zero, mul_zero]
      · rw [dispLow_eq I L (q*r) m, lowRow_eq_zero_of_not_coprime I L m hmr, zero_mul, mul_zero]
  have hm : s1PairMean I L q r s M =
      a * (((M : ℂ)/w) * bumpHat 0 * w.totient *
        ∑ χ ∈ s1Characters q L, s1Coeff I χ * conj (s1Coeff I χ)) := by
    rw [sum_s1Coeff_sq I L q hq]
    unfold s1PairMean a
    change (M : ℂ) * bumpHat 0 * ((q.totient : ℂ) * w.totient /
      ((w : ℂ) * ((q*r).totient : ℂ) * ((q*s).totient : ℂ))) * s1Energy I L q = _
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [ha, hm, ← mul_sub, norm_mul]
  have ht := hPoly q w L M hqw hM (s1Characters q L) (s1Coeff I)
    (fun χ hχ => (mem_filter.mp hχ).2)
  apply (mul_le_mul_of_nonneg_left ht (norm_nonneg a)).trans
  have hnorm : ‖a‖ = (((q*r).totient : ℝ) * ((q*s).totient : ℝ))⁻¹ := by
    unfold a
    rw [norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast, mul_inv_rev]
    ring
  have hnon : 0 ≤ ∑ χ ∈ s1Characters q L, ‖s1Coeff I χ‖ :=
    sum_nonneg fun _ _ => norm_nonneg _
  rw [hnorm, div_eq_inv_mul]
  gcongr
  exact sum_norm_s1Coeff_le I L q

end

end TwinSwitch.RChenDisp

end PartDispS1

section PartDispS1Sum

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

def firstOne (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m : ℝ) / M) *
      ((∑ r ∈ T, β r * dispLow I L (q*r) m) *
        conj (∑ s ∈ T, β s * dispLow I L (q*s) m))

def zeroOneFull (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
    ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) * s1PairMean I L q r s M

def fixedZero1 (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
    ∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then
      β r * conj (β s) * ((M : ℂ) / (q*r*s) * bumpHat 0 * s1Energy I L q)
      else 0

lemma firstOne_eq_pairs (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) :
    firstOne I T β Q M L =
      ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
        ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) * s1Pair I L q r s M := by
  unfold firstOne
  apply sum_congr rfl
  intro q _
  congr 1
  have hm (m : ℕ) : bumpC ((m : ℝ) / M) *
      ((∑ r ∈ T, β r * dispLow I L (q*r) m) *
        conj (∑ s ∈ T, β s * dispLow I L (q*s) m)) =
      ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) * (bumpC ((m : ℝ) / M) *
        (dispLow I L (q*r) m * conj (dispLow I L (q*s) m))) := by
    simp only [map_sum, map_mul, sum_mul, mul_sum]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    ring
  rw [sum_congr rfl (fun m _ => hm m), sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  simp only [s1Pair, mul_sum]

lemma lcm_scaled_eq_mul_of_coprime {q r s : ℕ} (hq : 0 < q) (hrs : Nat.Coprime r s) :
    (q*r).lcm (q*s) = q*r*s := by
  apply Nat.eq_of_mul_eq_mul_left hq
  have h := Nat.gcd_mul_lcm (q*r) (q*s)
  rw [Nat.gcd_mul_left, hrs.gcd_eq_one, mul_one] at h
  exact h.trans (by ring)

lemma s1PairMean_of_coprime (I : Finset ℕ) (L q r s M : ℕ)
    (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hrs : Nat.Coprime r s) :
    s1PairMean I L q r s M = (M : ℂ) / (q*r*s) * bumpHat 0 * s1Energy I L q := by
  unfold s1PairMean
  rw [lcm_scaled_eq_mul_of_coprime hq hrs]
  dsimp only
  have hφ : (q.totient : ℂ) * (q*r*s).totient = ((q*r).totient : ℂ) * (q*s).totient := by
    exact_mod_cast totient_shared_factor hq hrs
  rw [mul_assoc (↑(q*r*s) : ℂ), ← hφ]
  have hφq : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hφw : ((q*r*s).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos (Nat.mul_pos hq hr) hs)).ne'
  push_cast
  field_simp [hφq, hφw]

theorem norm_firstOne_sub_zeroOneFull :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ),
        1 ≤ M → (∀ t ∈ T, 0 < t ∧ Odd t) →
        (∀ q ∈ RChenETwo.qWindow Q, ∀ t ∈ T, ∀ f ≤ L, f ∣ q*t → f ∣ q) →
        (∀ q ∈ RChenETwo.qWindow Q, ∀ t ∈ T, ∀ n ∈ I, Nat.Coprime n (q*t)) →
        ‖firstOne I T β Q M L - zeroOneFull I T β Q M L‖ ≤
          ∑ q ∈ RChenETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ‖β r‖ * ‖β s‖ *
            (C * (L : ℝ) ^ 2 * ((q*r).lcm (q*s)).divisors.card *
              ((L : ℝ) ^ 2 * I.card) ^ 2 /
              (((q*r).totient : ℝ) * ((q*s).totient : ℝ))) := by
  obtain ⟨C, hC, hPair⟩ := norm_s1Pair_sub_mean
  refine ⟨C, hC, ?_⟩
  intro I T β Q M L hM hT hperiod hI
  have heq : firstOne I T β Q M L - zeroOneFull I T β Q M L =
      ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
        ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) * (s1Pair I L q r s M - s1PairMean I L q r s M) := by
    rw [firstOne_eq_pairs, zeroOneFull, ← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro r _
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [heq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  obtain ⟨hqb, _, hqo⟩ := mem_filter.mp hq
  have hq0 := (mem_Icc.mp hqb).1
  let : NeZero q := ⟨Nat.ne_of_gt hq0⟩
  rw [norm_mul]
  have hc : ‖bumpC ((q : ℝ) / Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  apply (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
  rw [one_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  let : NeZero (q*r) := ⟨(Nat.mul_pos hq0 (hT r hr).1).ne'⟩
  let : NeZero (q*s) := ⟨(Nat.mul_pos hq0 (hT s hs).1).ne'⟩
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (hPair I L q r s M hqo
    (hqo.mul (hT r hr).2) (hqo.mul (hT s hs).2) hM
    (hperiod q hq r hr) (hperiod q hq s hs) (hI q hq r hr) (hI q hq s hs)) (by positivity)

 
lemma zeroOneFull_sub_fixedZero1 (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ)
    (hT : ∀ t ∈ T, 0 < t) :
    zeroOneFull I T β Q M L - fixedZero1 I T β Q M L =
      ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
        ∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then 0 else
          β r * conj (β s) * s1PairMean I L q r s M := by
  unfold zeroOneFull fixedZero1
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  have hq0 := (mem_Icc.mp (mem_filter.mp hq).1).1
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  by_cases hrs : Nat.Coprime r s
  · simp only [ite_eq_left hrs, s1PairMean_of_coprime I L q r s M hq0 (hT r hr) (hT s hs) hrs, sub_self]
  · simp only [ite_eq_right hrs, sub_zero]

end

end TwinSwitch.RChenDisp

end PartDispS1Sum

end ReboundDispS1Sum

section ReboundDispS1Bad

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Bad
open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

def s1LocalDensity (q r s : ℕ) : ℝ :=
  let w := Nat.lcm (q*r) (q*s)
  (q.totient : ℝ) * w.totient / ((w : ℝ) * ((q*r).totient : ℝ) * ((q*s).totient : ℝ))

 
theorem s1LocalDensity_le (q r s : ℕ) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    s1LocalDensity q r s ≤ (2 * Real.log (Nat.gcd r s : ℝ) + 1) / (q*r*s : ℕ) := by
  let a := q*r
  let b := q*s
  let w := Nat.lcm a b
  let g := Nat.gcd r s
  have ha : 0 < a := Nat.mul_pos hq hr
  have hb : 0 < b := Nat.mul_pos hq hs
  have hw : 0 < w := Nat.lcm_pos ha hb
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hr
  have hgd : a.gcd b ∣ w := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)
  have hprod : a.gcd b * w = a*b := Nat.gcd_mul_lcm a b
  have hφ0 := Nat.totient_gcd_mul_totient_mul a b
  rw [← hprod, Nat.totient_mul_of_dvd hgd] at hφ0
  have hG : a.gcd b = q*g := Nat.gcd_mul_left _ _ _
  have hφN : (q*g).totient * w.totient = a.totient*b.totient := by
    have hGpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
    rw [← hG]
    apply Nat.eq_of_mul_eq_mul_left hGpos
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hφ0
  have hφ : ((q*g).totient : ℝ) * w.totient = (a.totient : ℝ) * b.totient := by exact_mod_cast hφN
  have hwg : w*g = q*r*s := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [hG] at hprod
    exact (show q * (w*g) = q*g*w by ring).trans (hprod.trans (by unfold a b; ring))
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφg : (0 : ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.mpr hg
  have hφqg : (0 : ℝ) < (q*g).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq hg)
  have hφw : (0 : ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr hw
  have hφge : (q.totient : ℝ) * g.totient ≤ (q*g).totient := by
    exact_mod_cast Nat.totient_super_multiplicative q g
  calc
    _ = (q.totient : ℝ) / ((w : ℝ) * (q*g).totient) := by
      change ((q.totient : ℝ) * w.totient) / ((w : ℝ) * a.totient * b.totient) = _
      rw [mul_assoc (w : ℝ), ← hφ]
      field_simp
    _ ≤ (q.totient : ℝ) / ((w : ℝ) * ((q.totient : ℝ) * g.totient)) := by
      apply div_le_div_of_nonneg_left hφq.le (mul_pos hwR (mul_pos hφq hφg))
      gcongr
    _ = ((g : ℝ) / g.totient) / (q*r*s : ℕ) := by
      rw [← hwg]
      push_cast
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (div_totient_le_two_log_add_one g hg) (Nat.cast_nonneg _)

lemma card_multiples_Icc (B p : ℕ) (hp : 0 < p) :
    ((Icc 1 B).filter (fun n => p ∣ n)).card = B / p := by
  let j : ℕ ↪ ℕ := ⟨fun n => p*n, fun a b h => Nat.eq_of_mul_eq_mul_left hp h⟩
  have hEq : (Icc 1 B).filter (fun n => p ∣ n) = (Icc 1 (B/p)).map j := by
    ext n
    simp only [mem_filter, mem_Icc, mem_map]
    constructor
    · rintro ⟨⟨hn0, hnB⟩, ⟨t, rfl⟩⟩
      have ht : 1 ≤ t := by
        by_contra h
        have hz : t = 0 := by omega
        simp [hz] at hn0
      exact ⟨t, ⟨ht, (Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using hnB)⟩, rfl⟩
    · rintro ⟨t, ⟨ht, htB⟩, rfl⟩
      change (1 ≤ p*t ∧ p*t ≤ B) ∧ p ∣ p*t
      exact ⟨⟨Nat.mul_pos hp ht, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp htB⟩,
        dvd_mul_right p t⟩
  rw [hEq, card_map]
  simp [Nat.card_Icc]

 
lemma card_rough_bad_pairs_le (S : Finset ℕ) (W T : ℕ) (hW : 2 ≤ W)
    (hS : S ⊆ Icc 1 T) (hRough : ∀ n ∈ S, ∀ p, p.Prime → p ∣ n → W ≤ p) :
    (((S ×ˢ S).filter fun z => ¬ Nat.Coprime z.1 z.2).card : ℝ) ≤
      (T : ℝ) ^ 2 / ((W - 1 : ℕ) : ℝ) := by
  let D := (S ×ˢ S).filter fun z => ¬ Nat.Coprime z.1 z.2
  let U (p : ℕ) := S.filter (fun n => p ∣ n)
  let P := Icc W T
  have hCover : D ⊆ P.biUnion (fun p => U p ×ˢ U p) := by
    intro z hz
    obtain ⟨hzS, hzC⟩ := mem_filter.mp hz
    obtain ⟨hz1, hz2⟩ := mem_product.mp hzS
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show z.1.gcd z.2 ≠ 1 from hzC)
    have hd1 := hpd.trans (Nat.gcd_dvd_left _ _)
    have hd2 := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpW := hRough z.1 hz1 p hp hd1
    have hpT := (Nat.le_of_dvd (mem_Icc.mp (hS hz1)).1 hd1).trans (mem_Icc.mp (hS hz1)).2
    exact mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hpW, hpT⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hz1, hd1⟩, mem_filter.mpr ⟨hz2, hd2⟩⟩⟩
  have hcardM (p : ℕ) (hp : p ∈ P) : (U p).card ≤ T / p := by
    rw [← card_multiples_Icc T p (by have := (mem_Icc.mp hp).1; omega)]
    exact card_le_card (fun n hn => mem_filter.mpr ⟨hS (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩)
  have hcoverN : D.card ≤ ∑ p ∈ P, (U p).card * (U p).card := by
    refine (card_le_card hCover).trans ?_
    simpa only [card_product] using (Finset.card_biUnion_le (s := P) (t := fun p => U p ×ˢ U p))
  have hcoverR : (D.card : ℝ) ≤ ∑ p ∈ P, ((U p).card : ℝ) * (U p).card := by
    exact_mod_cast hcoverN
  have hPQ : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((W - 1 : ℕ) : ℝ) := by
    by_cases hWT : W ≤ T
    · have hIt : P = Ico W (T+1) := by ext p; simp [P]
      rw [hIt]
      let F (p : ℕ) : ℝ := (1 : ℝ) / ((p - 1 : ℕ) : ℝ)
      calc
        _ ≤ ∑ p ∈ Ico W (T+1), (F p - F (p+1)) := by
          apply sum_le_sum
          intro p hp
          have hp2 : 2 ≤ p := hW.trans (mem_Ico.mp hp).1
          have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
          have hp0 : (0 : ℝ) < p := by linarith
          unfold F
          rw [Nat.add_sub_cancel, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          calc
            _ = ((1 : ℝ) / p) / p := by rw [pow_two, div_div]
            _ ≤ ((1 : ℝ) / ((p : ℝ) - 1)) / p := by
              exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (sub_pos.mpr hpR) (by linarith)) hp0.le
            _ = _ := by
              field_simp [hp0.ne', (sub_pos.mpr hpR).ne']; ring
        _ = F W - F (T+1) := by
          simpa only [neg_sub_neg] using sum_Ico_sub (fun p => -F p) (show W ≤ T+1 by omega)
        _ ≤ _ := sub_le_self _ (by unfold F; positivity)
    · have hEmpty : P = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hWT ((mem_Icc.mp hp).1.trans (mem_Icc.mp hp).2)
      rw [hEmpty, sum_empty]
      positivity
  change (D.card : ℝ) ≤ _
  calc
    _ ≤ ∑ p ∈ P, ((U p).card : ℝ) * (U p).card := hcoverR
    _ ≤ ∑ p ∈ P, (T : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      apply sum_le_sum
      intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := (mem_Icc.mp hp).1; omega)
      have hc : ((U p).card : ℝ) ≤ (T : ℝ) / p := by
        rw [le_div_iff₀ hp0]
        exact_mod_cast (Nat.le_div_iff_mul_le (by exact_mod_cast hp0)).mp (hcardM p hp)
      calc
        _ ≤ ((T : ℝ) / p) * ((T : ℝ) / p) := mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [div_mul_div_comm, ← pow_two, pow_two]; ring
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hPQ (sq_nonneg _)

lemma norm_s1PairMean_eq (I : Finset ℕ) (L q r s M : ℕ) :
    ‖s1PairMean I L q r s M‖ =
      (M : ℝ) * ‖bumpHat 0‖ * s1LocalDensity q r s * ‖s1Energy I L q‖ := by
  let w := Nat.lcm (q*r) (q*s)
  have hloc : ((q.totient : ℂ) * w.totient /
      ((w : ℂ) * ((q*r).totient : ℂ) * ((q*s).totient : ℂ))) =
      (s1LocalDensity q r s : ℂ) := by
    unfold s1LocalDensity
    push_cast
    rfl
  have hp : 0 ≤ s1LocalDensity q r s := by unfold s1LocalDensity; positivity
  have hlo : ‖((q.totient : ℂ) * w.totient /
      ((w : ℂ) * ((q*r).totient : ℂ) * ((q*s).totient : ℂ)))‖ =
      s1LocalDensity q r s := by rw [hloc, Complex.norm_real, Real.norm_of_nonneg hp]
  dsimp only [w] at hlo
  unfold s1PairMean
  dsimp only
  simp only [norm_mul, Complex.norm_natCast, hlo]

 
theorem norm_zeroOneFull_sub_fixedZero1_le (I T : Finset ℕ) (β : ℕ → ℂ)
    (Q M L R W : ℕ) (E : ℕ → ℝ) (B : ℝ)
    (hR : 1 ≤ R) (hW : 2 ≤ W) (hB : 0 ≤ B)
    (hT : T ⊆ Icc R (4*R)) (hβ : ∀ t ∈ T, ‖β t‖ ≤ B)
    (hRough : ∀ n ∈ T, ∀ p, p.Prime → p ∣ n → W ≤ p)
    (hE : ∀ q ∈ RChenETwo.qWindow Q, ‖s1Energy I L q‖ ≤ E q) :
    ‖zeroOneFull I T β Q M L - fixedZero1 I T β Q M L‖ ≤
      (16 * (M : ℝ) * ‖bumpHat 0‖ * B^2 * (2*Real.log ((4*R : ℕ) : ℝ)+1) /
        ((W-1 : ℕ) : ℝ)) * ∑ q ∈ RChenETwo.qWindow Q, E q / (q : ℝ) := by
  have hT0 (t : ℕ) (ht : t ∈ T) : 0 < t := hR.trans (mem_Icc.mp (hT ht)).1
  have hT' : T ⊆ Icc 1 (4*R) := fun t ht =>
    mem_Icc.mpr ⟨hT0 t ht, (mem_Icc.mp (hT ht)).2⟩
  let Bad := (T ×ˢ T).filter fun p => ¬ Nat.Coprime p.1 p.2
  have hBad : (Bad.card : ℝ) ≤ ((4*R : ℕ) : ℝ)^2 / ((W-1 : ℕ) : ℝ) :=
    card_rough_bad_pairs_le T W (4*R) hW hT' hRough
  have hLogR : 0 ≤ Real.log ((4*R : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4*R by omega))
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [zeroOneFull_sub_fixedZero1 I T β Q M L hT0, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hEnn := (norm_nonneg _).trans (hE q hq)
  have hbump : ‖bumpC ((q : ℝ)/Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  let f (p : ℕ × ℕ) := β p.1 * conj (β p.2) * s1PairMean I L q p.1 p.2 M
  let A := (M : ℝ) * ‖bumpHat 0‖ * B^2 * (2*Real.log ((4*R : ℕ) : ℝ)+1) /
    ((q : ℝ) * (R : ℝ)^2) * E q
  have hAnn : 0 ≤ A := by unfold A; positivity
  have hfEq : (∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then 0 else f (r,s)) =
      ∑ p ∈ Bad, f p := by
    unfold Bad
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    by_cases h : Nat.Coprime r s <;> simp [h]
  have hf (p : ℕ × ℕ) (hp : p ∈ Bad) : ‖f p‖ ≤ A := by
    obtain ⟨hpT, _⟩ := mem_filter.mp hp
    obtain ⟨hr, hs⟩ := mem_product.mp hpT
    have hr0 := hT0 p.1 hr
    have hs0 := hT0 p.2 hs
    have hg := Nat.gcd_pos_of_pos_left p.2 hr0
    have hgT := (Nat.le_of_dvd hr0 (Nat.gcd_dvd_left p.1 p.2)).trans (mem_Icc.mp (hT hr)).2
    have hlog := Real.log_le_log (by exact_mod_cast hg : (0 : ℝ) < p.1.gcd p.2)
      (by exact_mod_cast hgT : (p.1.gcd p.2 : ℝ) ≤ ((4*R : ℕ) : ℝ))
    have hrd : (R : ℝ) ≤ p.1 := by exact_mod_cast (mem_Icc.mp (hT hr)).1
    have hsd : (R : ℝ) ≤ p.2 := by exact_mod_cast (mem_Icc.mp (hT hs)).1
    have hD : (q : ℝ) * (R : ℝ)^2 ≤ ((q*p.1*p.2 : ℕ) : ℝ) := by
      push_cast
      rw [pow_two, mul_assoc]
      gcongr
    have hloc : s1LocalDensity q p.1 p.2 ≤
        (2*Real.log ((4*R : ℕ) : ℝ)+1)/((q : ℝ)*(R : ℝ)^2) := by
      apply (s1LocalDensity_le q p.1 p.2 hq0 hr0 hs0).trans
      have hlog' : 2*Real.log (p.1.gcd p.2 : ℝ)+1 ≤ 2*Real.log ((4*R : ℕ) : ℝ)+1 := by linarith
      apply (div_le_div_of_nonneg_right hlog' (Nat.cast_nonneg _)).trans
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    have hloc0 : 0 ≤ s1LocalDensity q p.1 p.2 := by unfold s1LocalDensity; positivity
    have hf1 : ‖β p.1‖ * ‖β p.2‖ ≤ B^2 := by
      rw [pow_two]
      exact mul_le_mul (hβ _ hr) (hβ _ hs) (norm_nonneg _) hB
    unfold f
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_s1PairMean_eq]
    calc
      _ ≤ B^2 * ((M : ℝ) * ‖bumpHat 0‖ *
          ((2*Real.log ((4*R : ℕ) : ℝ)+1)/((q : ℝ)*(R : ℝ)^2)) * E q) := by
        gcongr
        exact hE q hq
      _ = _ := by unfold A; ring
  change ‖bumpC ((q : ℝ) / Q) * (∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then 0 else f (r,s))‖ ≤ _
  rw [hfEq, norm_mul]
  apply (mul_le_mul_of_nonneg_right hbump (norm_nonneg _)).trans
  rw [one_mul]
  calc
    _ ≤ ∑ _p ∈ Bad, A := (norm_sum_le _ _).trans (sum_le_sum hf)
    _ = (Bad.card : ℝ) * A := by simp
    _ ≤ (((4*R : ℕ) : ℝ)^2 / ((W-1 : ℕ) : ℝ)) * A := mul_le_mul_of_nonneg_right hBad hAnn
    _ = _ := by
      unfold A
      push_cast
      have hrne : (R : ℝ) ≠ 0 := hR0.ne'
      field_simp [hrne]; ring

end

end TwinSwitch.RChenDisp

end ReboundDispS1Bad

section ReboundDispS1Energy

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Energy
open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

lemma s1_card_short {I : Finset ℕ} {N : ℕ} (hI : I ⊆ Ioc N (2*N)) :
    (I.card : ℝ) ≤ N := by
  exact_mod_cast (card_le_card hI).trans
    (show (Ioc N (2*N)).card ≤ N by rw [Nat.card_Ioc]; omega)

private lemma card_residue_slice {I : Finset ℕ} {U q : ℕ}
    (hI : ∀ n ∈ I, n ≤ U) (i : ℕ) :
    (I.filter (fun j => i ≡ j [MOD q])).card ≤ U/q+1 := by
  rw [← card_range (U/q+1)]
  refine card_le_card_of_injOn (fun j => j/q) ?_ ?_
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hI j (mem_filter.mp hj).1)))
  · intro j hj k hk he
    have hd : j % q = k % q := ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2)
    have h₁ := Nat.mod_add_div j q
    have h₂ := Nat.mod_add_div k q
    change j/q = k/q at he
    rw [he, hd] at h₁
    exact h₁.symm.trans h₂

private lemma classPartial_square_le {q : ℕ} [NeZero q] (I : Finset ℕ) (L : ℕ) :
    (∑ b : ZMod q, ‖classPartial I (· ≤ L) b‖^2) ≤
      ∑ b : ZMod q, ‖classPartial I (fun _ => True) b‖^2 := by
  have hp (P : ℕ → Prop) : (∑ b : ZMod q, ‖classPartial I P b‖^2) =
      (∑ b : ZMod q, classPartial I P b * conj (classPartial I P b)).re := by
    simp only [Complex.re_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hp, hp, classPartial_pair, classPartial_pair]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro χ _
  by_cases hχ : χ.conductor ≤ L
  · simp [hχ]
  · simp only [hχ, ite_false, map_zero, zero_mul, Complex.zero_re, ite_true]
    simp only [Complex.zero_im, mul_zero, sub_zero]
    rw [← Complex.mul_re, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

 
lemma norm_s1Energy_le {I : Finset ℕ} {N q L : ℕ}
    (hI : I ⊆ Ioc N (2*N)) (hq : 0 < q) (hqN : q ≤ N)
    (hu : ∀ n ∈ I, Nat.Coprime n q) :
    ‖s1Energy I L q‖ ≤ 3*(N:ℝ)^2/q := by
  let : NeZero q := ⟨hq.ne'⟩
  have he (P : ℕ → Prop) :
      (∑ b : ZMod q, classPartial I P b * conj (classPartial I P b)) =
      ((∑ b : ZMod q, ‖classPartial I P b‖^2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hn (P : ℕ → Prop) :
      ‖∑ b : ZMod q, classPartial I P b * conj (classPartial I P b)‖ =
        ∑ b : ZMod q, ‖classPartial I P b‖^2 := by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [s1Energy_eq, hn]
  refine (classPartial_square_le I L).trans ?_
  rw [← hn]
  simp_rw [classPartial_true I hu]
  rw [classCount_pair]
  refine (norm_sum_le _ _).trans ?_
  have hc (i : ℕ) : ‖∑ j ∈ I, if i ≡ j [MOD q] then (1 : ℂ) else 0‖ ≤
      2*(N:ℝ)/q+1 := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    have h := Nat.cast_le (α := ℝ) |>.mpr
      (card_residue_slice (q := q) (fun n hn => (mem_Ioc.mp (hI hn)).2) i)
    push_cast at h
    have hnq : (((2*N)/q : ℕ):ℝ) ≤ (((2*N):ℕ):ℝ)/q := Nat.cast_div_le
    push_cast at hnq
    exact h.trans (by linarith)
  have hsum := sum_le_sum fun i (_hi : i ∈ I) => hc i
  simp only [sum_const, nsmul_eq_mul] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_right (s1_card_short hI) (by positivity)).trans ?_)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hqN' : (q:ℝ) ≤ N := by exact_mod_cast hqN
  apply (le_div_iff₀ hq0).mpr
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hqN' (Nat.cast_nonneg (α := ℝ) N)]

lemma s1_qWindow_card (Q : ℕ) : ((RChenETwo.qWindow Q).card : ℝ) ≤ 3*Q := by
  exact_mod_cast (card_filter_le _ _).trans
    (show (Icc 1 (3*Q)).card ≤ 3*Q by rw [Nat.card_Icc]; omega)

lemma s1Energy_div_sum_le (I : Finset ℕ) (N Q L : ℕ) (hQ : 0 < Q)
    (hI : I ⊆ Ioc N (2*N)) (hQN : 3*Q ≤ N)
    (hu : ∀ q ∈ RChenETwo.qWindow Q, ∀ n ∈ I, Nat.Coprime n q) :
    (∑ q ∈ RChenETwo.qWindow Q, ‖s1Energy I L q‖ / (q:ℝ)) ≤ 36*(N:ℝ)^2/Q := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  calc
    _ ≤ ∑ q ∈ RChenETwo.qWindow Q, 12*(N:ℝ)^2/(Q:ℝ)^2 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq', hmin, _⟩ := mem_filter.mp hq
      have hq0 := (mem_Icc.mp hq').1
      have hq0' : (0:ℝ) < q := by exact_mod_cast hq0
      have hmin' : (Q:ℝ) ≤ 2*q := by exact_mod_cast hmin
      have hi : (1:ℝ)/q ≤ 2/Q := by
        rw [div_le_div_iff₀ hq0' hQ', one_mul]
        exact hmin'
      calc
        _ ≤ (3*(N:ℝ)^2/q)/q := div_le_div_of_nonneg_right
          (norm_s1Energy_le hI hq0 ((mem_Icc.mp hq').2.trans hQN) (hu q hq)) hq0'.le
        _ = 3*(N:ℝ)^2*(1/q)^2 := by ring
        _ ≤ 3*(N:ℝ)^2*(2/Q)^2 := by gcongr
        _ = _ := by ring
    _ = ((RChenETwo.qWindow Q).card:ℝ) * (12*(N:ℝ)^2/(Q:ℝ)^2) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (3*(Q:ℝ)) * (12*(N:ℝ)^2/(Q:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (s1_qWindow_card Q) (by positivity)
    _ = _ := by field_simp; ring

end TwinSwitch.RChenDisp

end ReboundDispS1Energy

section ReboundDispS1Scale

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Scale
open Finset SwitchSqrt
open scoped Classical

namespace TwinSwitch.RChenDisp

private lemma s1_totient_inv_le {x : ℝ} {q t Q D : ℕ}
    (hq : 0 < q) (ht : 0 < t) (hQ : 0 < Q) (hD : 0 < D)
    (hq' : (q:ℝ) ≤ x) (ht' : (t:ℝ) ≤ x) (hqt : Q ≤ 2*q) (hdt : D ≤ t) :
    (1:ℝ)/((q*t).totient:ℝ) ≤ (8*(1+Real.log x))/((Q:ℝ)*D) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hφ : (0:ℝ) < (q*t).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq ht)
  have hlog : (q:ℝ)*t / ((q*t).totient:ℝ) ≤ 4*(1+Real.log x) := by
    rw [← Nat.cast_mul]
    refine (div_totient_le_two_log_add_one (q*t) (Nat.mul_pos hq ht)).trans ?_
    rw [Nat.cast_mul, Real.log_mul hq0.ne' ht0.ne']
    linarith [Real.log_le_log hq0 hq', Real.log_le_log ht0 ht']
  have hd : (Q:ℝ)*D ≤ 2*((q:ℝ)*t) := by
    calc
      _ ≤ (2*(q:ℝ))*t := mul_le_mul (by exact_mod_cast hqt) (by exact_mod_cast hdt)
        hD0.le (by positivity)
      _ = _ := by ring
  apply (div_le_div_iff₀ hφ (mul_pos hQ0 hD0)).mpr
  rw [one_mul]
  have hh := (div_le_iff₀ hφ).mp hlog
  linarith

 
theorem firstOne_normalized :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin Y B : ℝ} {M N Q R S L W K : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      ScaleBounds x margin Y M N Q R S → L < W → 2 ≤ W →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p) →
      (∀ n : ℕ, (n:ℝ) ≤ x^10 → n.divisors.card ≤ K) →
      0 ≤ B → (∀ t ∈ T, ‖β t‖ ≤ B) →
      ‖firstOne I T β Q M L - fixedZero1 I T β Q M L‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q * C * B^2 * (1+(L:ℝ))^6 * (1+Real.log x)^2 *
          ((K:ℝ)/M + 1/W) := by
  obtain ⟨C,hC,h⟩ := norm_firstOne_sub_zeroOneFull
  refine ⟨3072*C+4608,by positivity,?_⟩
  intro x margin Y B M N Q R S L W K I T β sc hLW hW hi hT hr hτ hB hβ
  let D := R*S
  have g : S2Good I T Q D L W := by
    refine ⟨sc.eTwo.hq,sc.eTwo.tpos,hLW,?_,?_⟩
    · intro i h
      exact ⟨(hi i h).1, sc.q_lt.trans (hi i h).2.1, sc.rs_lt.trans (hi i h).2.1⟩
    · intro s h
      obtain ⟨hs,hs'⟩ := mem_filter.mp (hT h)
      exact ⟨hs,hs',hr s h⟩
  have hI : I ⊆ Ioc N (2*N) := fun i h => mem_Ioc.mpr (hi i h).2
  have hcI := s1_card_short hI
  have hcT : (T.card:ℝ) ≤ 4*(D:ℝ) := by
    exact_mod_cast (card_le_card (fun t ht => (g.secondary t ht).1 : T ⊆ Icc D (4*D))).trans
      (show (Icc D (4*D)).card ≤ 4*D by
        have := g.hR
        rw [Nat.card_Icc]
        omega)
  have hQ : (0:ℝ) < Q := by exact_mod_cast g.hQ
  have hD : (0:ℝ) < D := by exact_mod_cast g.hR
  have hM : (0:ℝ) < M := by exact_mod_cast sc.eTwo.hm
  have hW0 : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hx : 1 ≤ x := (show 1 ≤ (N:ℝ) by exact_mod_cast sc.eTwo.hn.le).trans sc.eTwo.hnhi
  have hlog := Real.log_nonneg hx
  let U := 1+Real.log x
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have hqx (q : ℕ) (hq : q ∈ RChenETwo.qWindow Q) : (q:ℝ) ≤ x :=
    ((Nat.cast_le (α := ℝ)).mpr ((mem_Icc.mp (mem_filter.mp hq).1).2.trans sc.q_lt.le)).trans
      sc.eTwo.hnhi
  have hdx : ((4*D:ℕ):ℝ) ≤ x :=
    ((Nat.cast_le (α := ℝ)).mpr sc.rs_lt.le).trans sc.eTwo.hnhi
  have htx (t : ℕ) (ht : t ∈ T) : (t:ℝ) ≤ x :=
    ((Nat.cast_le (α := ℝ)).mpr (mem_Icc.mp (g.secondary t ht).1).2).trans hdx
  have hφ (q : ℕ) (hq : q ∈ RChenETwo.qWindow Q) (t : ℕ) (ht : t ∈ T) :
      (1:ℝ)/((q*t).totient:ℝ) ≤ (8*U)/((Q:ℝ)*D) :=
    s1_totient_inv_le (S2Good.mod_pos hq) (g.sec_pos ht) g.hQ g.hR
      (hqx q hq) (htx t ht) (mem_filter.mp hq).2.1 (mem_Icc.mp (g.secondary t ht).1).1
  have hdv (q : ℕ) (hq : q ∈ RChenETwo.qWindow Q) (r : ℕ) (hr' : r ∈ T)
      (s : ℕ) (hs' : s ∈ T) :
      ((q*r).lcm (q*s)).divisors.card ≤ K := by
    apply hτ
    have hpos := Nat.mul_pos (Nat.mul_pos (S2Good.mod_pos hq) (g.sec_pos hr'))
      (Nat.mul_pos (S2Good.mod_pos hq) (g.sec_pos hs'))
    calc
      _ ≤ (((q*r)*(q*s):ℕ):ℝ) := by
        exact_mod_cast Nat.le_of_dvd hpos (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      _ ≤ x^4 := by
        push_cast
        rw [show x^4 = (x*x)*(x*x) by ring]
        gcongr
        · exact hqx q hq
        · exact htx r hr'
        · exact hqx q hq
        · exact htx s hs'
      _ ≤ x^10 := pow_le_pow_right₀ hx (by norm_num)
  let A := B^2*C*(L:ℝ)^6*(K:ℝ)*(N:ℝ)^2*((8*U)/((Q:ℝ)*D))^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE₁ : ‖firstOne I T β Q M L - zeroOneFull I T β Q M L‖ ≤
      (N:ℝ)^2/Q * (3072*C) * B^2 * (1+(L:ℝ))^6 * U^2 * (K:ℝ) := by
    refine (h I T β Q M L sc.eTwo.hm (fun t ht => ⟨g.sec_pos ht,(g.secondary t ht).2.1⟩)
      (fun _ hq _ ht => g.conductor hq ht) (fun _ hq _ ht => g.short_both hq ht)).trans ?_
    calc
      _ ≤ ∑ _q ∈ RChenETwo.qWindow Q, ∑ _r ∈ T, ∑ _s ∈ T, A := by
        refine sum_le_sum fun q hq => sum_le_sum fun r hr' => sum_le_sum fun s hs' => ?_
        rw [show A = B*B*(C*(L:ℝ)^2*(K:ℝ)*((L:ℝ)^2*N)^2 *
          ((8*U)/((Q:ℝ)*D))*((8*U)/((Q:ℝ)*D))) by dsimp [A]; ring]
        rw [show ∀ a b c : ℝ, a / (b*c) = a * (1/b) * (1/c) by intros; ring]
        let V := (8*U)/((Q:ℝ)*D)
        let Vr := (1:ℝ)/((q*r).totient:ℝ)
        let Vs := (1:ℝ)/((q*s).totient:ℝ)
        have hVr : 0 ≤ Vr := by dsimp [Vr]; positivity
        have hVs : 0 ≤ Vs := by dsimp [Vs]; positivity
        have hV : 0 ≤ V := by dsimp [V,U]; positivity
        change ‖β r‖*‖β s‖*(C*(L:ℝ)^2*(((q*r).lcm (q*s)).divisors.card:ℝ)*
            ((L:ℝ)^2*I.card)^2*Vr*Vs) ≤
          B*B*(C*(L:ℝ)^2*(K:ℝ)*((L:ℝ)^2*N)^2*V*V)
        gcongr <;> first | exact hβ r hr' | exact hβ s hs' |
          exact_mod_cast hdv q hq r hr' s hs' | exact hφ q hq r hr' | exact hφ q hq s hs'
      _ ≤ 3*(Q:ℝ)*(4*(D:ℝ)*(4*(D:ℝ)*A)) := by
        simp only [sum_const, nsmul_eq_mul]
        gcongr
        exact s1_qWindow_card Q
      _ = (N:ℝ)^2/Q * (3072*C) * B^2 * (L:ℝ)^6 * U^2 * (K:ℝ) := by
        dsimp [A]
        field_simp
        ring
      _ ≤ _ := by gcongr; linarith
  have hE₂ : ‖zeroOneFull I T β Q M L - fixedZero1 I T β Q M L‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q * 4608 * B^2 * (1+(L:ℝ))^6 * U^2 * (1/W) := by
    refine (norm_zeroOneFull_sub_fixedZero1_le I T β Q M L D W
      (fun q => ‖s1Energy I L q‖) B g.hR hW hB (fun t ht => (g.secondary t ht).1)
      hβ hr (fun _ _ => le_rfl)).trans ?_
    have hb : ‖bumpHat 0‖ ≤ 2 := by
      obtain ⟨b,hb,hb',he⟩ := bumpHat_zero_real
      rw [he, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hb)]
      exact hb'
    have hD1n : 0 < 4*D := Nat.mul_pos (by decide) g.hR
    have hD1 : (0:ℝ) < ((4*D:ℕ):ℝ) := by exact_mod_cast hD1n
    have hDlog : 2*Real.log ((4*D:ℕ):ℝ)+1 ≤ 2*U := by
      dsimp [U]
      linarith [Real.log_le_log hD1 hdx]
    have hDlog0 : 0 ≤ 2*Real.log ((4*D:ℕ):ℝ)+1 := by
      have h' : (1:ℝ) ≤ ((4*D:ℕ):ℝ) := by exact_mod_cast hD1n
      linarith [Real.log_nonneg h']
    have hWinv : (1:ℝ)/((W-1:ℕ):ℝ) ≤ 2/W := by
      have h' : (0:ℝ) < ↑(W-1) := by exact_mod_cast (show 0 < W-1 by omega)
      have h'' : (2:ℝ) ≤ W := by exact_mod_cast hW
      rw [div_le_div_iff₀ h' hW0, one_mul, Nat.cast_sub (by omega : 1 ≤ W)]
      push_cast
      linarith
    calc
      _ = (16*(M:ℝ)*‖bumpHat 0‖*B^2*(2*Real.log ((4*D:ℕ):ℝ)+1)*
          (1/((W-1:ℕ):ℝ))) * (∑ q ∈ RChenETwo.qWindow Q, ‖s1Energy I L q‖/(q:ℝ)) := by ring
      _ ≤ (16*(M:ℝ)*2*B^2*(2*U)*(2/(W:ℝ)))*(36*(N:ℝ)^2/Q) := by
        gcongr
        exact s1Energy_div_sum_le I N Q L g.hQ hI sc.q_lt.le (fun _ hq => g.short_main hq)
      _ = (M:ℝ)*(N:ℝ)^2/Q * 4608 * B^2 * U * (1/W) := by ring
      _ ≤ _ := by
        have hU' : U ≤ U^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ U by linarith)]
        have hL' : (1:ℝ) ≤ (1+(L:ℝ))^6 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) L])
        calc
          _ = (M:ℝ)*(N:ℝ)^2/Q * 4608 * B^2 * 1 * U * (1/W) := by ring
          _ ≤ _ := by gcongr
  calc
    _ ≤ ‖firstOne I T β Q M L - zeroOneFull I T β Q M L‖ +
        ‖zeroOneFull I T β Q M L - fixedZero1 I T β Q M L‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add hE₁ hE₂
    _ ≤ (N:ℝ)^2/Q * (3072*C+4608) * B^2 * (1+(L:ℝ))^6 * U^2 * (K:ℝ) +
        (M:ℝ)*(N:ℝ)^2/Q * (3072*C+4608) * B^2 * (1+(L:ℝ))^6 * U^2 * (1/W) := by
      apply add_le_add <;> gcongr <;> linarith
    _ = _ := by dsimp [U]; field_simp

end TwinSwitch.RChenDisp

end ReboundDispS1Scale

section ReboundDispS1Final

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Final
open Finset
open scoped Classical

namespace TwinSwitch.RChenDisp

private lemma s1_scaled_M {x margin Y : ℝ} {M N Q R S : ℕ}
    (sc : ScaleBounds x margin Y M N Q R S) (hx : 1 ≤ x) :
    1/(M:ℝ) ≤ x^(-(1/20:ℝ)) := by
  have hy : 1 ≤ 768*Y := by linarith [sc.eTwo.hy]
  have hnm : (N:ℝ) ≤ M := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg N)).trans sc.eTwo.hgap
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (1/20:ℝ) ≤ 3/10 by norm_num)
  rw [Real.rpow_neg (zero_le_one.trans hx), one_div]
  exact inv_anti₀ (by positivity) (h.trans (sc.eTwo.hnlo.trans hnm))

private lemma s1_scaled_algebra {A C J K L M W U D : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hm : 0 ≤ M) (hw : 0 ≤ W)
    (hM : 1/M ≤ U) (hf : K^10*U ≤ D) (hr : K^10/W ≤ D) :
    K^2*(A*C*(K^2)^2*(1+L)^6*J^2*(K/M+1/W)) ≤ A*(128*C)*J^2*L^6*D := by
  have hL' : 1+L ≤ 2*L := by linarith
  have hfirst : K^7/M ≤ D := by
    rw [show K^7/M = K^7*(1/M) by ring]
    exact (mul_le_mul (pow_le_pow_right₀ hK (by norm_num)) hM (by positivity) (by positivity)).trans hf
  have hrough : K^6/W ≤ D :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) hw).trans hr
  calc
    _ ≤ K^2*(A*C*(K^2)^2*(2*L)^6*J^2*(K/M+1/W)) := by gcongr
    _ = A*(64*C)*J^2*L^6*(K^7/M + K^6/W) := by ring
    _ ≤ A*(64*C)*J^2*L^6*(D+D) := by gcongr
    _ = _ := by ring

 
theorem firstOne_power :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin u : ℝ} {M N Q R S L P : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      ScaleBounds x margin (dispY x margin) M N Q R S → PowerBudget x margin u P →
      1 ≤ L → L < dispW x u →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → dispW x u ≤ p) →
      (∀ n : ℕ, (n:ℝ) ≤ x^10 → n.divisors.card ≤ dispK x margin u) →
      (∀ t ∈ T, ‖β t‖ ≤ (dispK x margin u:ℝ)^2) →
      (dispK x margin u:ℝ)^2 * ‖firstOne I T β Q M L - fixedZero1 I T β Q M L‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*C*(1+Real.log x)^2*(L:ℝ)^6*x^(-dispDelta margin u) := by
  obtain ⟨C,hC,h⟩ := firstOne_normalized
  refine ⟨128*C,by positivity,?_⟩
  intro x margin u M N Q R S L P I T β sc pb hL hLW hi hT hr hτ hβ
  have hh := h sc hLW (by omega) hi hT hr hτ (by positivity) hβ
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    (s1_scaled_algebra (by positivity) hC.le (by exact_mod_cast pb.k_ge)
      (by exact_mod_cast hL) (by positivity) (by positivity)
      (s1_scaled_M sc pb.x_ge) pb.first pb.rough)

end TwinSwitch.RChenDisp

end ReboundDispS1Final

section ReboundDispS2Power

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2Power
section PartDispS2Scale

open Finset SwitchSqrt
open scoped Classical

namespace TwinSwitch.RChenDisp

private lemma s2_scaled_tail {x Y M Q D A : ℝ} {P : ℕ}
    (hQ : 0 < Q) (hQM : Q ≤ M) (hD' : 16*D^2 ≤ x)
    (hA : 0 ≤ A) (hAY : A ≤ 12/Y) :
    D * (12*Q*D/M * A^P) ≤ M/Q * (x * (12/Y)^P) := by
  have hm := hQ.trans_le hQM
  have h₁ : Q/M ≤ 1 := (div_le_one hm).mpr hQM
  have h₂ : 1 ≤ M/Q := (one_le_div hQ).mpr hQM
  have hx : 0 ≤ x := le_trans (by positivity) hD'
  calc
    _ = 12*D^2 * (Q/M) * A^P := by ring
    _ ≤ 12*D^2 * 1 * (12/Y)^P := by gcongr
    _ ≤ 1 * (x * (12/Y)^P) := by
      rw [mul_one,one_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hD',sq_nonneg D])
        (pow_nonneg (hA.trans hAY) _)
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hx (pow_nonneg (hA.trans hAY) _))

private lemma s2_uniform_totient {q s : ℕ} {x : ℝ}
    (hq : 1 ≤ q) (hs : 1 ≤ s) (hq' : (q:ℝ) ≤ x) (hs' : (s:ℝ) ≤ x) :
    (q:ℝ)*s / ((q*s).totient:ℝ) ≤ 2 * (2*(1+Real.log x)) := by
  have h₁ : (0:ℝ) < q := by exact_mod_cast hq
  have h₂ : (0:ℝ) < s := by exact_mod_cast hs
  rw [← Nat.cast_mul]
  refine (div_totient_le_two_log_add_one (q*s) (Nat.mul_pos hq hs)).trans ?_
  rw [Nat.cast_mul,Real.log_mul h₁.ne' h₂.ne']
  linarith [Real.log_le_log h₁ hq',Real.log_le_log h₂ hs']

 
theorem mixedTwo_normalized (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin Y B : ℝ} {M N Q R S L W K : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      ScaleBounds x margin Y M N Q R S → L < W → 1 ≤ K →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p) →
      (∀ n ≤ 6*M*N, n.divisors.card ≤ K) → 0 ≤ B → (∀ t ∈ T, ‖β t‖ ≤ B) →
      ‖mixedTwo I T β Q M L - (fixedZero2 I T β Q M L +
        (M:ℂ)*firstFrequency I T β Q M (truncationOne Y M Q R S) L 0)‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q * C * B^2 * (2*(1+Real.log x)) * (L:ℝ)^2 *
          ((K:ℝ)^3/W + x*(12/Y)^P) := by
  obtain ⟨C,hC,h⟩ := mixedTwo_bound P
  refine ⟨2*C,by positivity,?_⟩
  intro x margin Y B M N Q R S L W K I T β sc hW hK hi hT hr hτ hB hβ
  have g : S2Good I T Q (R*S) L W := by
    refine ⟨sc.eTwo.hq,sc.eTwo.tpos,hW,?_,?_⟩
    · intro i h
      exact ⟨(hi i h).1, sc.q_lt.trans (hi i h).2.1, sc.rs_lt.trans (hi i h).2.1⟩
    · intro s h
      obtain ⟨hs,hs'⟩ := mem_filter.mp (hT h)
      exact ⟨hs,hs',hr s h⟩
  have hNM : N ≤ M := by
    have hy : 1 ≤ 768*Y := by linarith [sc.eTwo.hy]
    exact_mod_cast (show (N:ℝ) ≤ M by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg N)).trans sc.eTwo.hgap)
  have hdiv (n : ℕ) (hn : n ≤ max (3*M*(2*N)) (12*Q*(R*S))) : n.divisors.card ≤ K := by
    apply hτ n
    refine hn.trans (max_le (by ring_nf; exact le_rfl) ?_)
    calc
      _ = 3*Q * (4*(R*S)) := by ring
      _ ≤ M*N := Nat.mul_le_mul (sc.q_lt.le.trans hNM) sc.rs_lt.le
      _ ≤ _ := Nat.mul_le_mul_right N (by omega)
  have hx : 1 ≤ x := (show 1 ≤ (N:ℝ) by exact_mod_cast sc.eTwo.hn.le).trans sc.eTwo.hnhi
  have hlog := Real.log_nonneg hx
  have hφ (q : ℕ) (hq : q ∈ RChenETwo.qWindow Q) (s : ℕ) (hs : s ∈ T) :
      (q:ℝ)*s / ((q*s).totient:ℝ) ≤ 2*(2*(1+Real.log x)) := by
    exact s2_uniform_totient (S2Good.mod_pos hq) (g.sec_pos hs)
      ((Nat.cast_le.mpr ((mem_Icc.mp (mem_filter.mp hq).1).2.trans sc.q_lt.le)).trans sc.eTwo.hnhi)
      ((Nat.cast_le.mpr ((mem_Icc.mp (g.secondary s hs).1).2.trans sc.rs_lt.le)).trans sc.eTwo.hnhi)
  have hcard : (I.card:ℝ) ≤ N := by
    have hi' : I ⊆ Ioc N (2*N) := fun i h => mem_Ioc.mpr (hi i h).2
    exact_mod_cast (card_le_card hi').trans
      (show (Ioc N (2*N)).card ≤ N by rw [Nat.card_Ioc]; omega)
  have htail : ((R*S:ℕ):ℝ) * s2Remainder P Q (R*S) M (truncationOne Y M Q R S) ≤
      (M:ℝ)/Q * (x * (12/Y)^P) := by
    exact s2_scaled_tail (by exact_mod_cast sc.eTwo.hq)
      (Nat.cast_le.mpr (sc.eTwo.hqn.trans hNM)) sc.eTwo.hthi (by positivity) sc.poissonOne
  refine (h g β M (2*N) (truncationOne Y M Q R S) K B (2*(2*(1+Real.log x)))
    sc.eTwo.hm hK hB (by positivity) (fun i h => (hi i h).2.2) hβ hdiv hφ).trans ?_
  calc
    _ ≤ C*B^2*(2*(2*(1+Real.log x)))*(N:ℝ)^2*(L:ℝ)^2*
        ((M:ℝ)/Q*(K:ℝ)^3/W + (M:ℝ)/Q*(x*(12/Y)^P)) := by
      have hn : 0 ≤ s2Remainder P Q (R*S) M (truncationOne Y M Q R S) := by
        unfold s2Remainder
        positivity
      gcongr
    _ = _ := by ring

end TwinSwitch.RChenDisp

end PartDispS2Scale

section PartDispS2Power

open Finset
open scoped Classical

namespace TwinSwitch.RChenDisp

private lemma s2_log_bound {x m Y : ℝ} {M N Q R S : ℕ} (L : ℕ)
    (hx : 1 ≤ x) (sc : ScaleBounds x m Y M N Q R S) :
    firstFrequencyLogFactor Q N (R*S) L ≤ 8*(1+Real.log x)^4*(L:ℝ)^2 := by
  have hq : (1:ℝ) ≤ ((3*Q:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 3*Q from Nat.mul_pos (by norm_num) sc.eTwo.hq)
  have ht : (1:ℝ) ≤ ((4*(R*S):ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 4*(R*S) from Nat.mul_pos (by norm_num) sc.eTwo.tpos)
  have hn : (1:ℝ) ≤ ((2*N:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 2*N from Nat.mul_pos (by norm_num) sc.eTwo.hn.le)
  have hq₁ := Real.log_nonneg hq
  have ht₁ := Real.log_nonneg ht
  have hn₁ := Real.log_nonneg hn
  have hx₁ := Real.log_nonneg hx
  have hq₂ := Real.log_le_log (zero_lt_one.trans_le hq)
    ((Nat.cast_le.mpr sc.q_lt.le).trans sc.eTwo.hnhi)
  have ht₂ := Real.log_le_log (zero_lt_one.trans_le ht) sc.eTwo.tbound
  have hn₂ : Real.log ((2*N:ℕ):ℝ) ≤ 1+Real.log x := by
    refine (Real.log_le_log (zero_lt_one.trans_le hn)
      (show ((2*N:ℕ):ℝ) ≤ 2*x by push_cast; gcongr; exact sc.eTwo.hnhi)).trans ?_
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hx).ne']
    linarith [Real.log_two_lt_d9]
  unfold firstFrequencyLogFactor totientHarmonicBound
  calc
    _ ≤ (L:ℝ)^2*(2*(1+Real.log x))*(2*(1+Real.log x)*(Real.log x+1))*(2*(1+Real.log x)) := by
      gcongr <;> linarith
    _ = _ := by ring

private lemma s2_shift_saving {x m : ℝ}
    (hx : 1 ≤ x) (hm : m ≤ 1) :
    (dispY x m)^2*x^(-(1/20):ℝ) ≤ x^(-(m/40)) := by
  have hx₀ := zero_lt_one.trans_le hx
  unfold dispY
  rw [sq,← Real.rpow_add hx₀,← Real.rpow_add hx₀]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

private lemma s2_first_power {A C K Y E Z J F G D : ℝ} (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (hE' : E ≤ 3*Z) (hY : Y^2*Z ≤ F) (hF : K^10*F ≤ D) (hG : G ≤ 8*J) :
    K^2 * (A * (C * (K^2)^2 * Y^2 * E * G)) ≤ A * (24*C) * J * D := by
  have hZ : 0 ≤ Z := by linarith only [hE,hE']
  have hY' : K^6*(Y^2*Z) ≤ D := by
    refine le_trans ?_ hF
    exact mul_le_mul (pow_le_pow_right₀ hK (by norm_num)) hY (by positivity) (by positivity)
  calc
    _ ≤ K^2 * (A * (C * (K^2)^2 * Y^2 * E * (8*J))) := by gcongr
    _ ≤ K^2 * (A * (C * (K^2)^2 * Y^2 * (3*Z) * (8*J))) := by gcongr
    _ = A * (24*C) * J * (K^6*(Y^2*Z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hY' (by positivity)

private lemma s2_residual_power {P : ℕ} {A C K x W Y J L D : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 1 ≤ K) (hx : 1 ≤ x) (hW : 0 ≤ W)
    (hY : 1 ≤ Y) (hJ : 1 ≤ J)
    (hr : K^10/W ≤ D) (hp : x^10*K^10*(48/Y)^P ≤ D) :
    K^2 * (A*C*(K^2)^2*(2*J)*L^2*(K^3/W + x*(12/Y)^P)) ≤
      A*(4*C)*(J^4*L^2)*D := by
  have hr' : K^9/W ≤ D :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) hW).trans hr
  have hp' : x*K^6*(12/Y)^P ≤ D := by
    refine le_trans ?_ hp
    have hx' : x ≤ x^10 := (pow_one x).symm.le.trans (pow_le_pow_right₀ hx (by norm_num))
    gcongr <;> norm_num
  have hj : J ≤ J^4 := (pow_one J).symm.le.trans (pow_le_pow_right₀ hJ (by norm_num))
  calc
    _ = A*(2*C)*(J*L^2)*(K^9/W + x*K^6*(12/Y)^P) := by ring
    _ ≤ A*(2*C)*(J^4*L^2)*(D+D) := by gcongr
    _ = _ := by ring

 
theorem mixedTwo_power (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin u : ℝ} {M N Q R S L : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      ScaleBounds x margin (dispY x margin) M N Q R S → PowerBudget x margin u P →
      margin ≤ 1 → x/3 ≤ (N:ℝ)*M → L < dispW x u →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → dispW x u ≤ p) →
      (∀ n ≤ 6*M*N, n.divisors.card ≤ dispK x margin u) →
      (∀ t ∈ T, ‖β t‖ ≤ (dispK x margin u:ℝ)^2) →
      (dispK x margin u:ℝ)^2 * ‖mixedTwo I T β Q M L - fixedZero2 I T β Q M L‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*C*(1+Real.log x)^4*(L:ℝ)^2*x^(-dispDelta margin u) := by
  obtain ⟨C,hC,h₂⟩ := mixedTwo_normalized P
  obtain ⟨E,hE,h₁⟩ := norm_firstFrequency_scaled_le
  refine ⟨4*C+24*E,by positivity,?_⟩
  intro x margin u M N Q R S L I T β sc pb hm hn hW hi hT hr hτ hβ
  let K := (dispK x margin u:ℝ)
  let Y := dispY x margin
  let A := (M:ℝ)*(N:ℝ)^2/Q
  let J := (1+Real.log x)^4*(L:ℝ)^2
  let D := x^(-dispDelta margin u)
  let F := (M:ℂ)*firstFrequency I T β Q M (truncationOne Y M Q R S) L 0
  have hK : 1 ≤ K := by unfold K; exact_mod_cast pb.k_ge
  have hA : 0 ≤ A := by unfold A; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hx := pb.x_ge
  have hlog := Real.log_nonneg hx
  have hL : 1 ≤ 1+Real.log x := le_add_of_nonneg_right hlog
  have hR : K^2 * ‖mixedTwo I T β Q M L - (fixedZero2 I T β Q M L + F)‖ ≤
      A*(4*C)*J*D := by
    have hh := h₂ sc hW pb.k_ge hi hT hr hτ (by positivity) hβ
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg K)).trans
      (s2_residual_power hA hC.le hK hx (Nat.cast_nonneg _) pb.y_ge hL pb.rough pb.poisson)
  have hF : K^2 * ‖F‖ ≤ A*(24*E)*J*D := by
    have hh := h₁ x margin Y (K^2) 0 M N Q R S L I T β sc pb.y_ge sc.eTwo.hm sc.eTwo.hq
      sc.eTwo.hr sc.eTwo.hs (by positivity) (by simp)
      (fun i h => mem_filter.mpr ⟨mem_Ioc.mpr (hi i h).2,(hi i h).1⟩)
      (fun _ h => (mem_filter.mp (hT h)).1) hβ
    have hs := scale_eOne_saving (zero_lt_one.trans_le hx) sc.eTwo.hn.le sc.eTwo.hm hn sc
    have hj : firstFrequencyLogFactor Q N (R*S) L ≤ 8*J := by
      unfold J
      refine (s2_log_bound L hx sc).trans (le_of_eq ?_)
      ring
    unfold F
    rw [norm_mul,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
      (sq_nonneg K)).trans ?_
    refine le_trans (le_of_eq ?_) (s2_first_power hA hE.le hK (by positivity) hJ
      hs (s2_shift_saving hx hm) pb.spectrum hj)
    unfold A Y
    ring
  have he : mixedTwo I T β Q M L - fixedZero2 I T β Q M L =
      mixedTwo I T β Q M L - (fixedZero2 I T β Q M L + F) + F := by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg K)).trans ?_
  rw [mul_add]
  refine (add_le_add hR hF).trans (le_of_eq ?_)
  unfold A J D
  ring

end TwinSwitch.RChenDisp

end PartDispS2Power

end ReboundDispS2Power

section ReboundDispBulkFinal

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkFinal
open Finset Filter TwinSwitch.RChenETwo
open scoped Classical

namespace TwinSwitch.RChenDisp

private lemma three_add {u v w z : ℂ} {A B C : ℝ}
    (ha : ‖u-v‖ ≤ A) (hb : ‖v-w‖ ≤ B) (hc : ‖z-w‖ ≤ C) :
    ‖u-z‖ ≤ A+B+C := by
  rw [show u-z = ((u-v)+(v-w))-(z-w) by ring]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)

private lemma three_combine {A D a b C : ℝ} (hA : 0 ≤ A) (h : a ≤ b) :
    A*(24*D) + A*(a+C) + A*(384*D) ≤ A*(b+C+408*D) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left h C) (408*D)) hA)
  ring

 
theorem smoothThree_le (hspec : SpectralInput) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {margin Y B : ℝ} {M N Q R S W K : ℕ} {I T : Finset ℕ} {w : ℕ → ℕ → ℂ},
      ScaleBounds x margin Y M N Q R S → 3 ≤ N → 0 < W → 1 ≤ K →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
      T ⊆ bulkT R S → (∀ t ∈ bulkT R S, t ∉ T → splitWeight R S w t = 0) →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p) →
      (∀ t ∈ bulkT R S, t.divisors.card ≤ K) →
      (∀ a ∈ Icc 1 (3*M), ∀ i ∈ I, (a*i-2).divisors.card ≤ K) →
      0 ≤ B → (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ B) →
      ‖smoothThree I (splitWeight R S w) M Q R S - zero3full I (splitWeight R S w) M Q R S‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*B^2 * (x^(-(margin/40)) +
          C*(K:ℝ)^2*(Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2*(48/Y)^P +
          408*(K:ℝ)^6 * ((Q:ℝ)/N + 1/(W:ℝ))) := by
  obtain ⟨C,hC,h⟩ := bulk3_le hspec P
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hbulk
  intro margin Y B M N Q R S W K I T w sc hn hW hK hi hT hz hrough hd hτ hB hw
  have b : BulkRange I N Q R S :=
    ⟨fun i h => mem_Icc.mpr ⟨(hi i h).2.1.le,(hi i h).2.2⟩,fun i h => (hi i h).1,
      sc.q_lt, sc.rs_lt, sc.eTwo.tpos⟩
  have hcut : Y*Q*((R*S:ℕ):ℝ)^2 < ((truncationTwo Y M Q R S + 1:ℕ):ℝ)*M := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ (by exact_mod_cast sc.eTwo.hm : (0:ℝ) < M)).mp
      (Nat.lt_floor_add_one _)
  have hd' (t : ℕ) (ht : t ∈ bulkT R S) : (t.divisors.card:ℝ) ≤ K :=
    Nat.cast_le.mpr (hd t ht)
  have hb (t : ℕ) (ht : t ∈ bulkT R S) : ‖splitWeight R S w t‖ ≤ K*B :=
    (norm_splitWeight_le w sc.eTwo.hs (b.ht0.trans (mem_Icc.mp (mem_filter.mp ht).1).1)
      hB hw).trans (mul_le_mul_of_nonneg_right (hd' _ ht) hB)
  have h₁ := three_exception_le b hn sc.eTwo.hq hW hK hT hz hrough hd hτ hB hb
  have h₂ := hbulk b sc.eTwo le_rfl hcut (Nat.cast_nonneg K) hB hd' hw
  have h₃ := three_diagonal_le (M := M) (W := W) b sc.eTwo.hn.le sc.eTwo.hq hK hB hb
  refine (three_add h₁ h₂ h₃).trans ?_
  rw [mul_assoc 24, mul_assoc 384, mul_assoc 408]
  exact three_combine (by positivity) sc.saving

end TwinSwitch.RChenDisp

end ReboundDispBulkFinal

section ReboundDispBulkPower

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkPower
open Finset Filter TwinSwitch.RChenETwo
open scoped Classical

namespace TwinSwitch.RChenDisp

private lemma three_polynomial {x margin u : ℝ} {M N Q R S : ℕ} (hx : 1 ≤ x)
    (sc : ScaleBounds x margin u M N Q R S) :
    (Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2 ≤ x^10 := by
  have hm : 1 ≤ (M:ℝ)^2 := one_le_pow₀ (by exact_mod_cast sc.eTwo.hm)
  have hq : (Q:ℝ) ≤ x := (Nat.cast_le.mpr sc.eTwo.hqn).trans sc.eTwo.hnhi
  have ht : ((R*S:ℕ):ℝ) ≤ x :=
    le_trans (Nat.cast_le.mpr (show R*S ≤ 4*(R*S) by omega)) sc.eTwo.tbound
  calc
    _ ≤ (Q:ℝ)^3*((R*S:ℕ):ℝ)^4 := div_le_self (by positivity) hm
    _ ≤ x^3*x^4 := by gcongr
    _ = x^7 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx (by norm_num)

private lemma three_power {A C K L E R V W D : ℝ} (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (hL : 0 ≤ L) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (he : K^10*E ≤ D) (hr : L*K^10*R ≤ D)
    (hv : K^10*V ≤ D) (hw : K^10/W ≤ D) :
    K^2 * (A*K^2*(E + C*K^2*L*R + 408*K^6*(V+1/W))) ≤ A*(817+C)*D := by
  have he' : K^4*E ≤ D :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num : 4 ≤ (10:ℕ))) hE).trans he
  have hr' : L*K^6*R ≤ D :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hK (by norm_num : 6 ≤ (10:ℕ))) hL) hR).trans hr
  calc
    _ = A*(K^4*E + C*(L*K^6*R) + 408*(K^10*V + K^10/W)) := by ring
    _ ≤ A*(D + C*D + 408*(D+D)) := by gcongr
    _ = _ := by ring

 
theorem smoothThree_power (hspec : SpectralInput) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {margin u q t : ℝ} {M N Q R S : ℕ} {I T : Finset ℕ} {w : ℕ → ℕ → ℂ},
      ScaleBounds x margin (dispY x margin) M N Q R S → PowerBudget x margin u P →
      q+margin ≤ t → x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q → 3 ≤ N →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
      T ⊆ bulkT R S → (∀ b ∈ bulkT R S, b ∉ T → splitWeight R S w b = 0) →
      (∀ b ∈ T, ∀ p : ℕ, p.Prime → p ∣ b → dispW x u ≤ p) →
      (∀ b ∈ bulkT R S, b.divisors.card ≤ dispK x margin u) →
      (∀ a ∈ Icc 1 (3*M), ∀ i ∈ I, (a*i-2).divisors.card ≤ dispK x margin u) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ dispK x margin u) →
      (dispK x margin u:ℝ)^2 *
        ‖smoothThree I (splitWeight R S w) M Q R S - zero3full I (splitWeight R S w) M Q R S‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*C*x^(-dispDelta margin u) := by
  obtain ⟨C,hC,h⟩ := smoothThree_le hspec P
  refine ⟨817+C,by positivity,?_⟩
  filter_upwards [h] with x hh
  intro margin u q t M N Q R S I T w sc pb hqt hn hq hN hi hT hz hrough hd hτ hw
  have hx := pb.x_ge
  have hy := pb.y_ge
  have hk : 1 ≤ (dispK x margin u:ℝ) := by exact_mod_cast pb.k_ge
  have h₃ := hh sc hN pb.w_ge pb.k_ge hi hT hz hrough hd hτ (by positivity) hw
  refine (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans ?_
  rw [show C*(dispK x margin u:ℝ)^2*(Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2 =
    C*(dispK x margin u:ℝ)^2*((Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2) by ring]
  refine three_power (by positivity) hC.le hk (by positivity) (by positivity) (by positivity)
    pb.spectrum ?_ (pb.short hqt hn hq) pb.rough
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (three_polynomial hx sc) (by positivity)) (by positivity)).trans pb.poisson

end TwinSwitch.RChenDisp

end ReboundDispBulkPower

section ReboundDispCutoffBudget

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispCutoffBudget
open Filter

namespace TwinSwitch.RChenDisp

theorem eventually_cutoff_rough (C : ℕ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ ⌊(Real.log x)^C⌋₊ ∧ ⌊(Real.log x)^C⌋₊ < dispW x u ∧
      (⌊(Real.log x)^C⌋₊:ℝ) ≤ (Real.log x)^C := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_power_log_le 2 C 0 hu] with x hx hl h
  have hx0 := zero_lt_one.trans hx
  have hc : 1 ≤ (Real.log x)^C := one_le_pow₀ hl
  have hf := Nat.floor_le (show 0 ≤ (Real.log x)^C by positivity)
  refine ⟨Nat.le_floor (by simpa only [Nat.cast_one] using hc),?_,hf⟩
  rw [Real.rpow_natCast, neg_zero, Real.rpow_zero, Real.rpow_neg hx0.le,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at h
  apply Nat.le_floor
  rw [Nat.cast_succ]
  linarith only [hc,hf,h]

 
theorem eventually_normalize_block_error (C J A : ℕ) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      K*(1+Real.log x)^J*(⌊(Real.log x)^C⌋₊:ℝ)^J*x^(-δ) ≤ 1/(Real.log x)^A := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_power_log_le (|K| *2^J) (↑(J+C*J:ℕ)) A hδ] with x hx hl h
  have h₁ : 1 + Real.log x ≤ 2*Real.log x := by linarith only [hl]
  have h₂ := Nat.floor_le (show 0 ≤ (Real.log x)^C by positivity)
  have h₃ := le_abs_self K
  rw [Real.rpow_natCast, Real.rpow_neg (by positivity : 0 ≤ Real.log x), Real.rpow_natCast] at h
  calc
    _ ≤ |K| *(2*Real.log x)^J*((Real.log x)^C)^J*x^(-δ) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) h₂ J) (by positivity) (by positivity)
      exact mul_le_mul h₃ (pow_le_pow_left₀ (by positivity) h₁ J) (by positivity) (by positivity)
    _ = |K| *2^J*(Real.log x)^(J+C*J)*x^(-δ) := by
      rw [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ _ := by simpa only [one_div] using h

lemma ScaleBounds.q_log {x margin Y : ℝ} {M N Q R S : ℕ}
    (sc : ScaleBounds x margin Y M N Q R S) (hl : 1 ≤ Real.log x) :
    1 + Real.log (2*(Q:ℝ)) ≤ 3*Real.log x := by
  have hQ := sc.eTwo.hq
  have hq : 2*(Q:ℝ) ≤ x :=
    (show 2*(Q:ℝ) ≤ N by exact_mod_cast (show 2*Q ≤ N by have := sc.q_lt; omega)).trans
      sc.eTwo.hnhi
  linarith only [hl,Real.log_le_log (by positivity) hq]

end TwinSwitch.RChenDisp

end ReboundDispCutoffBudget

section ReboundDispEnvelope

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispEnvelope
section PartDispCombine

open Finset BigOperators SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

lemma commonMain_eq_on_support (β : ℕ → ℂ) (M Q R S : ℕ) (V : ℕ → ℂ) (T : Finset ℕ)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0) :
    commonMain β M Q R S V =
      ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
        ∑ r ∈ T, ∑ s ∈ T, if r.Coprime s then
          β r * conj (β s) * (jointZero M q r s * V q) else 0 := by
  classical
  unfold commonMain mainFactor
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  simp only [Finset.sum_mul, ite_mul, zero_mul, mul_assoc]
  symm
  calc _ = ∑ r ∈ T, ∑ s ∈ bulkT R S, if r.Coprime s then
      β r * (conj (β s) * (jointZero M q r s * V q)) else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_subset hT
        intro s hs hsT
        simp [hz s hs hsT]
    _ = _ := by
        apply Finset.sum_subset hT
        intro r hr hrT
        simp [hz r hr hrT]

lemma fixedZero1_common (I T : Finset ℕ) (β : ℕ → ℂ) (M Q R S L : ℕ)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0) :
    fixedZero1 I T β Q M L = commonMain β M Q R S (s1Energy I L) := by
  rw [commonMain_eq_on_support β M Q R S (s1Energy I L) T hT hz]
  simp only [fixedZero1, jointZero]

lemma fixedZero2_common (I T : Finset ℕ) (β : ℕ → ℂ) (M Q R S L : ℕ)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0) :
    fixedZero2 I T β Q M L = commonMain β M Q R S (fun q => ∑ i ∈ I, conj (proj I L q i)) := by
  rw [commonMain_eq_on_support β M Q R S _ T hT hz]
  simp only [fixedZero2, jointZero]

lemma commonMain_cancellation (I T : Finset ℕ) (β : ℕ → ℂ) (M Q R S L : ℕ)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hI : ∀ q ∈ RChenETwo.qWindow Q, ∀ i ∈ I, i.Coprime q) :
    fixedZero1 I T β Q M L - 2 * fixedZero2 I T β Q M L + zero3full I β M Q R S =
      commonMain β M Q R S (fun q => (highVariance I L q : ℂ)) := by
  rw [fixedZero1_common I T β M Q R S L hT hz, fixedZero2_common I T β M Q R S L hT hz,
    zero3full, commonMain_linear]
  unfold commonMain
  apply Finset.sum_congr rfl
  intro q hq
  congr 2
  dsimp only
  have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
  let : NeZero q := ⟨hq0⟩
  have hg : (∑ i ∈ I, conj (proj I L q i)) =
      ∑ b : ZMod q, classCount I b * conj (classPartial I (· ≤ L) b) := by
    rw [sum_classCount_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [proj_eq]
  rw [s1Energy_eq, hg, ← classCount_pair, highVariance, dite_eq_right hq0]
  exact classMain_variance I L (hI q hq)

lemma highBlock_four_bounds (I J T : Finset ℕ) (α β : ℕ → ℂ) {Q M L R S : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hL : 1 ≤ L) (hJ : J ⊆ Icc M (2*M))
    (hTout : T ⊆ bulkT R S) (hT : ∀ t ∈ T, 0 < t ∧ Odd t)
    (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hI : ∀ q ∈ RChenETwo.qWindow Q, ∀ i ∈ I, i.Coprime q)
    (e₁ e₂ e₃ eV : ℝ)
    (h₁ : ‖firstOne I T β Q M L - fixedZero1 I T β Q M L‖ ≤ e₁)
    (h₂ : ‖mixedTwo I T β Q M L - fixedZero2 I T β Q M L‖ ≤ e₂)
    (h₃ : ‖smoothThree I β M Q R S - zero3full I β M Q R S‖ ≤ e₃)
    (hV : ‖commonMain β M Q R S (fun q => (highVariance I L q : ℂ))‖ ≤ eV) :
    ‖highBlock I J T α β Q L‖^2 ≤ (2*(M : ℝ)*(∑ q ∈ (Icc Q (2*Q)).filter Odd, ‖α q‖^2)) *
      (eV+e₁+2*e₂+e₃) := by
  classical
  let F : ℕ → ℕ → ℂ := fun q m => ∑ t ∈ T, β t * countRow I (q*t) m
  let G : ℕ → ℕ → ℂ := fun q m => ∑ t ∈ T, β t * dispLow I L (q*t) m
  have hcs := highBlock_cs I J T α β hQ hM hL hT hJ
  change ‖highBlock I J T α β Q L‖^2 ≤ _ *
    (smoothPair Q M G G - 2*smoothPair Q M F G + smoothPair Q M F F).re at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hF : F = fun q m => ∑ t ∈ bulkT R S, β t * countRow I (q*t) m := by
    funext q m
    apply Finset.sum_subset hTout
    intro t ht htT
    simp [hz t ht htT]
  have hS₁ : smoothPair Q M G G = firstOne I T β Q M L := rfl
  have hS₂ : smoothPair Q M F G = mixedTwo I T β Q M L := rfl
  have hS₃ : smoothPair Q M F F = smoothThree I β M Q R S := by
    rw [hF]; rfl
  rw [hS₁,hS₂,hS₃]
  refine (re_linear_le_errors _ _ _ (fixedZero1 I T β Q M L)
    (fixedZero2 I T β Q M L) (zero3full I β M Q R S)).trans ?_
  rw [commonMain_cancellation I T β M Q R S L hTout hz hI]
  linarith

end
end TwinSwitch.RChenDisp

end PartDispCombine

section PartDispFold

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

 
def roughModulus (W t : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p

lemma splitWeight_zero_of_not_rough {R S W t : ℕ} (w : ℕ → ℕ → ℂ)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬ roughModulus W (r*s) → w r s = 0)
    (ht : ¬ roughModulus W t) : RChenETwo.splitWeight R S w t = 0 := by
  classical
  unfold RChenETwo.splitWeight
  apply Finset.sum_eq_zero
  intro s hs
  apply Finset.sum_eq_zero
  intro r hr
  by_cases h : t = r*s
  · exact ite_eq_left h ▸ hw r hr s hs (h ▸ ht)
  · simp [h]

lemma splitWeight_fold (R S : ℕ) (w : ℕ → ℕ → ℂ) (F : ℕ → ℂ)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬ Odd (r*s) → w r s = 0) :
    (∑ t ∈ bulkT R S, RChenETwo.splitWeight R S w t * F t) =
      ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S), w r s * F (r*s) := by
  classical
  unfold RChenETwo.splitWeight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hodd : Odd (r*s)
  · rw [Finset.sum_eq_single (r*s)]
    · simp
    · intro t _ h; simp [h]
    · intro hn
      obtain ⟨hr₁,hr₂⟩ := Finset.mem_Icc.mp hr
      obtain ⟨hs₁,hs₂⟩ := Finset.mem_Icc.mp hs
      exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_le_mul hr₁ hs₁,
        (Nat.mul_le_mul hr₂ hs₂).trans_eq (by ring)⟩,hodd⟩)).elim
  · rw [hw r hr s hs hodd, zero_mul]
    apply Finset.sum_eq_zero
    intro t ht
    have hneq : t ≠ r*s := fun h => hodd (h ▸ (Finset.mem_filter.mp ht).2)
    simp [hneq]

lemma highBlock_fold (I J : Finset ℕ) (α : ℕ → ℂ) (w : ℕ → ℕ → ℂ)
    (Q R S L : ℕ) (T : Finset ℕ) (hT : T ⊆ bulkT R S)
    (hz : ∀ t ∈ bulkT R S, t ∉ T → RChenETwo.splitWeight R S w t = 0)
    (ha : ∀ q ∈ Icc Q (2*Q), ¬ Odd q → α q = 0)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬ Odd (r*s) → w r s = 0) :
    highBlock I J T α (RChenETwo.splitWeight R S w) Q L =
      ∑ q ∈ Icc Q (2*Q), ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S),
        α q * w r s * highRect I J (q*r*s) L := by
  classical
  unfold highBlock
  calc
    _ = ∑ q ∈ (Icc Q (2*Q)).filter Odd, α q *
        ∑ t ∈ bulkT R S, RChenETwo.splitWeight R S w t * highRect I J (q*t) L := by
      apply Finset.sum_congr rfl
      intro q _
      congr 1
      apply Finset.sum_subset hT
      intro t ht htT
      simp [hz t ht htT]
    _ = ∑ q ∈ (Icc Q (2*Q)).filter Odd, α q *
        ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S), w r s * highRect I J (q*(r*s)) L := by
      apply Finset.sum_congr rfl
      intro q _
      rw [splitWeight_fold R S w (fun t => highRect I J (q*t) L) hw]
    _ = _ := by
      simp only [Finset.mul_sum, ← mul_assoc]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hq'
      simp [ha q hq (fun ho => hq' (Finset.mem_filter.mpr ⟨hq,ho⟩))]

end
end TwinSwitch.RChenDisp

end PartDispFold

section PartDispEnvelope

open Finset
open scoped Classical

namespace TwinSwitch.RChenDisp

def blockErrorPower (A B : ℕ) : ℕ := 2*A + (2^(2*B)+1)

noncomputable def blockConstant (B : ℕ) : ℝ := 120*(3:ℝ)^(2^(2*B)+1)

lemma blockConstant_pos (B : ℕ) : 0 < blockConstant B := by
  unfold blockConstant
  positivity

private lemma block_sqrt_bound {X N Q M L Z F : ℝ} (A b : ℕ)
    (hx : 0 ≤ X) (hn : 0 ≤ N) (hq : 0 < Q) (hm : 0 ≤ M) (hl : 0 < L)
    (hnm : N*M ≤ 3*X) (hf : F ≤ 4*Q*(3*L)^b)
    (hz : Z^2 ≤ 2*M*F * (5*(M*N^2/Q/L^(2*A+b)))) :
    Z ≤ 120*(3:ℝ)^b*X/L^A := by
  have h₁ : 1 ≤ (3:ℝ)^b := one_le_pow₀ (by norm_num)
  have h₂ : 40*(3:ℝ)^b ≤ (40*(3:ℝ)^b)^2 := by
    have h : 1 ≤ 40*(3:ℝ)^b := by linarith
    nlinarith only [h]
  refine le_of_sq_le_sq (hz.trans ?_) (by positivity)
  calc
    _ ≤ 2*M*(4*Q*(3*L)^b) * (5*(M*N^2/Q/L^(2*A+b))) := by gcongr
    _ = 40*3^b*(N*M)^2/(L^A)^2 := by
      rw [pow_add, mul_comm 2 A, pow_mul, mul_pow]
      field_simp
      ring
    _ ≤ (40*3^b)^2*(3*X)^2/(L^A)^2 := by gcongr
    _ = _ := by ring

 
theorem highBlock_envelope (I J T : Finset ℕ) (α β : ℕ → ℂ) (A B : ℕ)
    {X N Q M L R S : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hL : 1 ≤ L) (hJ : J ⊆ Icc M (2*M))
    (hTout : T ⊆ bulkT R S) (hT : ∀ t ∈ T, 0 < t ∧ Odd t)
    (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hI : ∀ q ∈ RChenETwo.qWindow Q, ∀ i ∈ I, i.Coprime q)
    (hα : ∀ q, ‖α q‖ ≤ (q.divisors.card : ℝ)^B)
    (hlog : 0 < Real.log (X:ℝ)) (hlogQ : 1+Real.log (2*(Q:ℝ)) ≤ 3*Real.log (X:ℝ))
    (hNM : (N:ℝ)*M ≤ 3*(X:ℝ))
    (h₁ : ‖firstOne I T β Q M L - fixedZero1 I T β Q M L‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q/(Real.log X)^blockErrorPower A B)
    (h₂ : ‖mixedTwo I T β Q M L - fixedZero2 I T β Q M L‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q/(Real.log X)^blockErrorPower A B)
    (h₃ : ‖smoothThree I β M Q R S - zero3full I β M Q R S‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q/(Real.log X)^blockErrorPower A B)
    (hV : ‖commonMain β M Q R S (fun q => (highVariance I L q : ℂ))‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q/(Real.log X)^blockErrorPower A B) :
    ‖highBlock I J T α β Q L‖ ≤ blockConstant B * X / (Real.log X)^A := by
  let E := (M:ℝ)*(N:ℝ)^2/Q/(Real.log X)^blockErrorPower A B
  have h := highBlock_four_bounds I J T α β hQ hM hL hJ hTout hT hz hI E E E E h₁ h₂ h₃ hV
  rw [show E+E+2*E+E = 5*E by ring] at h
  have hq : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hq' := Real.log_nonneg (show 1 ≤ 2*(Q:ℝ) by linarith)
  refine block_sqrt_bound A (2^(2*B)+1) (by positivity) (by positivity) (by positivity)
    (by positivity) hlog hNM ?_ h
  exact (firstWeight_divisors α B hQ hα).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogQ _) (by positivity))

lemma block_remove_cap {K L i j e D : ℕ} {C V x δ : ℝ} {z : ℂ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hx : 1 ≤ x) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hi : i ≤ e) (hj : j ≤ e)
    (h : (K:ℝ)^2 * ‖z‖ ≤ V*C*(1+Real.log x)^i*(L:ℝ)^j*x^(-δ))
    (hep : C*(1+Real.log x)^e*(L:ℝ)^e*x^(-δ) ≤ 1/(Real.log x)^D) :
    ‖z‖ ≤ V/(Real.log x)^D := by
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hlog : 1 ≤ 1 + Real.log x := le_add_of_nonneg_right (Real.log_nonneg hx)
  have hK' : 1 ≤ (K:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hK)
  calc
    _ ≤ (K:ℝ)^2*‖z‖ := le_mul_of_one_le_left (norm_nonneg _) hK'
    _ ≤ _ := h
    _ ≤ V*C*(1+Real.log x)^e*(L:ℝ)^e*x^(-δ) := by gcongr
    _ = V*(C*(1+Real.log x)^e*(L:ℝ)^e*x^(-δ)) := by ring
    _ ≤ V*(1/(Real.log x)^D) := mul_le_mul_of_nonneg_left hep hV
    _ = _ := by ring

end TwinSwitch.RChenDisp

end PartDispEnvelope

end ReboundDispEnvelope

section ReboundDispDyadic

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyadic
open Finset Filter BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

private lemma on_nat {p : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, p x) :
    ∀ᶠ X : ℕ in atTop, p (X : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually h

 
theorem dyadicHighDistribution (hspec : RChenETwo.SpectralInput) : DyadicHighDistribution := by
  intro u hu A B
  let margin := Sieve.binSlack/2
  let D := blockErrorPower A B
  let Ccut := blockCutoffPower A B
  have hm : 0 < margin := by norm_num [margin, Sieve.binSlack]
  have hm₁ : margin ≤ 1 := by norm_num [margin, Sieve.binSlack]
  have hm₀ : (1/10^8 : ℝ) ≤ margin := by norm_num [margin, Sieve.binSlack]
  have hδ : 0 < dispDelta margin u := dispDelta_pos hm hu
  obtain ⟨P,hP⟩ := exists_nat_ge (2000 / margin)
  have hP' : 20 ≤ (P : ℝ)*margin/100 := by
    have hh := (div_le_iff₀ hm).mp hP
    linarith
  obtain ⟨C₂,hC₂,hTwo⟩ := mixedTwo_power P
  obtain ⟨C₃,hC₃,hThree⟩ := smoothThree_power hspec P
  have hPB := on_nat (eventually_powerBudget hm hm₁ hu hP')
  have hD₁ := on_nat (eventually_divisor_power_divK (j := 1) hm hu)
  have hDB := on_nat (eventually_divisor_power_divK (j := B) hm hu)
  have hDB' := on_nat (eventually_divisor_power_divK (j := B+1) hm hu)
  have hcut := on_nat (eventually_cutoff_rough Ccut hu)
  have hln := on_nat (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  have hn₃ := on_nat ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/20)).eventually
    (eventually_ge_atTop (6 : ℝ)))
  have hsmall₂ := on_nat (eventually_normalize_block_error Ccut 4 D C₂ hδ)
  have hsmall₃ := on_nat (eventually_normalize_block_error Ccut 0 D C₃ hδ)
  have hmain := on_nat (main_power D B Ccut (by simp [D, Ccut, blockErrorPower, blockCutoffPower]))
  obtain ⟨C₁,hC₁,hOne⟩ := firstOne_power
  have hsmall₁ := on_nat (eventually_normalize_block_error Ccut 6 D C₁ hδ)
  refine ⟨blockConstant B, blockConstant_pos B, ?_⟩
  filter_upwards [scales margin hm₀, hPB, hD₁, hDB, hDB', hcut, hln, hn₃,
    hsmall₁, hsmall₂, hsmall₃, hmain, on_nat hThree, eventually_ge_atTop (16 : ℕ)]
    with X hsc pb hτ hτB hτB' hcut' hlog hNlo hep₁ hep₂ hep₃ hv h3 hX
  intro t q r s N U V Q R S I ht₁ ht₂ hshape hN₁ hN₂ hNU₁ hNU₂ hUV hV hi hQ hQ' hR hR' hS hS' a w ha hao hw hwo hwr
  let L : ℕ := blockCutoff X A B
  let K : ℕ := dispK (X : ℝ) margin u
  let W : ℕ := dispW (X : ℝ) u
  let T := (bulkT R S).filter (roughModulus W)
  let β := RChenETwo.splitWeight R S w
  have hx : 1 ≤ (X : ℝ) := pb.x_ge
  have hN3 : 3 ≤ N := by
    have hh := Real.rpow_le_rpow_of_exponent_le hx ht₁
    have hnr : (3 : ℝ) ≤ N := by linarith [hNlo.trans hh, hN₁]
    exact_mod_cast hnr
  have hU : 1 ≤ U := by
    by_contra! h
    have hzero : U = 0 := by omega
    rw [hzero, mul_zero, mul_zero] at hNU₁
    omega
  have hNMlo : (X : ℝ)/3 ≤ (N : ℝ)*U := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    exact_mod_cast (show X ≤ (N*U)*3 by simpa only [mul_comm] using hNU₁)
  have hNMhi : (N : ℝ)*U ≤ 2*(X : ℝ) := by exact_mod_cast hNU₂
  have hY : 1 ≤ dispY (X : ℝ) margin := pb.y_ge
  have sc := hsc ht₁ ht₂ hshape hU (by omega : 1 ≤ N) hQ hR hS hN₁ hN₂ hNMlo
    (hNMhi.trans (by linarith)) hQ' hR' hS' hY (le_refl _)
  have hL : 1 ≤ L := hcut'.1
  have hLW : L < W := hcut'.2.1
  have hT : T ⊆ bulkT R S := Finset.filter_subset _ _
  have hTw (z : ℕ) (hz : z ∈ T) : roughModulus W z := (Finset.mem_filter.mp hz).2
  have hTpos : ∀ z ∈ T, 0 < z ∧ Odd z := by
    intro z hz
    obtain ⟨hI,hOdd⟩ := Finset.mem_filter.mp (hT hz)
    exact ⟨sc.eTwo.tpos.trans (Finset.mem_Icc.mp hI).1, hOdd⟩
  have hz : ∀ z ∈ bulkT R S, z ∉ T → β z = 0 := by
    intro z hz hnot
    apply splitWeight_zero_of_not_rough w _ (fun hr => hnot (Finset.mem_filter.mpr ⟨hz,hr⟩))
    intro v _ w' _ hp
    by_contra hn
    apply hp
    intro p hp' hpd
    exact_mod_cast pb.w_le.trans (hwr v w' hn p hp' hpd)
  have hX12 : (12 : ℝ)*(X : ℝ) ≤ (X : ℝ)^10 := by
    have hX16 : (16 : ℝ) ≤ X := by exact_mod_cast hX
    have hPow : (X : ℝ) ≤ (X : ℝ)^9 := by
      simpa only [pow_one] using pow_le_pow_right₀ hx (show 1 ≤ (9 : ℕ) by decide)
    have hX9 : (12 : ℝ) ≤ (X : ℝ)^9 := (by norm_num : (12 : ℝ) ≤ 16).trans (hX16.trans hPow)
    simpa only [pow_succ] using mul_le_mul_of_nonneg_right hX9 (by positivity : (0 : ℝ) ≤ X)
  have hτ6 (n : ℕ) (hn : n ≤ 6*U*N) : n.divisors.card ≤ K := by
    have hn' : (n : ℝ) ≤ 6*(U : ℝ)*N := by exact_mod_cast hn
    have hn'' : (n : ℝ) ≤ 12*(X : ℝ) := by nlinarith only [hn',hNMhi]
    simpa only [pow_one] using hτ n (hn''.trans hX12)
  have hτPair (m : ℕ) (hm' : m ∈ Icc 1 (3*U)) (i : ℕ) (hi' : i ∈ I) :
      (m*i-2).divisors.card ≤ K := by
    apply hτ6
    have hh := Nat.mul_le_mul (Finset.mem_Icc.mp hm').2 (hi i hi').2.2
    have hh' : (3*U)*(2*N) = 6*U*N := by ring
    exact (Nat.sub_le _ _).trans (hh.trans_eq hh')
  have hXt : (X : ℝ) ≤ (X : ℝ)^10 :=
    (show (X : ℝ) ≤ 12*(X : ℝ) by linarith).trans hX12
  have hprodT (v w' : ℕ) (hv' : v ∈ Icc R (2*R)) (hw' : w' ∈ Icc S (2*S)) :
      ((v*w' : ℕ) : ℝ) ≤ (X : ℝ)^10 := by
    have hh₀ := Nat.mul_le_mul (Finset.mem_Icc.mp hv').2 (Finset.mem_Icc.mp hw').2
    have hh₁ : v*w' ≤ 4*(R*S) := hh₀.trans_eq (by ring)
    exact (show ((v*w' : ℕ) : ℝ) ≤ ((4*(R*S) : ℕ) : ℝ) by exact_mod_cast hh₁).trans
      (sc.eTwo.tbound.trans hXt)
  have hτT (z : ℕ) (hz : z ∈ bulkT R S) : (z : ℝ) ≤ (X : ℝ)^10 := by
    have hh : (z : ℝ) ≤ ((4*(R*S) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).2
    exact hh.trans (sc.eTwo.tbound.trans hXt)
  have hτbulk (z : ℕ) (hz : z ∈ bulkT R S) : z.divisors.card ≤ K := by
    simpa only [pow_one] using hτ z (hτT z hz)
  have hβbound (z : ℕ) (hz : z ∈ T) : ‖β z‖ ≤ (K : ℝ)^2 := by
    have hh := splitWeight_norm_divisors (R := R) w B hS (hTpos z hz).1 hw
    have h' : ‖β z‖ ≤ (K : ℝ) := hh.trans (by exact_mod_cast hτB' z (hτT z (hT hz)))
    exact h'.trans (by have hK : (1 : ℝ) ≤ K := by exact_mod_cast pb.k_ge
                       nlinarith [mul_le_mul_of_nonneg_left hK (show (0 : ℝ) ≤ K by positivity)])
  have hwBound (v : ℕ) (hv' : v ∈ Icc R (2*R)) (w' : ℕ) (hw' : w' ∈ Icc S (2*S)) :
      ‖w v w'‖ ≤ K := (hw v w').trans (by exact_mod_cast hτB _ (hprodT v w' hv' hw'))
  have hqI (q' : ℕ) (hq' : q' ∈ RChenETwo.qWindow Q) (i : ℕ) (hi' : i ∈ I) : i.Coprime q' := by
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1
    exact (hi i hi').1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hq₁ ((hq₂.trans_lt sc.q_lt).trans (hi i hi').2.1))
  have hJ : Sieve.ordinary U V ⊆ Icc U (2*U) := by
    intro j hj
    have hh := Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_Icc.mpr ⟨hh.1.le, by omega⟩
  let E : ℝ := (U : ℝ)*N^2/Q/(Real.log (X : ℝ))^D
  have hEcoeff : 0 ≤ (U : ℝ)*N^2/Q := by positivity
  have h₁ : ‖firstOne I T β Q U L - fixedZero1 I T β Q U L‖ ≤ E := by
    have hh := hOne sc pb hL hLW hi hT hTw
      (fun n hn => by simpa only [pow_one] using hτ n hn) hβbound
    exact block_remove_cap (i := 2) (j := 6) (e := 6) pb.k_ge hL hx
      hEcoeff hC₁.le (by decide) le_rfl hh hep₁
  have h₂ : ‖mixedTwo I T β Q U L - fixedZero2 I T β Q U L‖ ≤ E := by
    have hh := hTwo sc pb hm₁ hNMlo hLW hi hT hTw hτ6 hβbound
    exact block_remove_cap (i := 4) (j := 2) (e := 4) pb.k_ge hL hx
      hEcoeff hC₂.le le_rfl (by decide) hh hep₂
  have h₃ : ‖smoothThree I β U Q R S - zero3full I β U Q R S‖ ≤ E := by
    have hh := h3 sc pb hshape.short hN₁ hQ' hN3 hi hT hz hTw hτbulk hτPair hwBound
    exact block_remove_cap (i := 0) (j := 0) (e := 0) pb.k_ge hL hx
      hEcoeff hC₃.le le_rfl le_rfl (by simpa only [pow_zero, mul_one] using hh) hep₃
  have hVmain := hv sc hm₀ hshape.short hN₁ hQ' hi hw
  rw [← highBlock_fold I (Sieve.ordinary U V) a w Q R S L T hT hz
    (fun q' _ hqo => hao q' hqo) (fun v _ w' _ h => hwo v w' h)]
  exact highBlock_envelope I (Sieve.ordinary U V) T a β A B hQ hU hL hJ hT hTpos hz hqI ha
    (zero_lt_one.trans_le hlog) (sc.q_log hlog) (hNMhi.trans (by linarith))
    h₁ h₂ h₃ hVmain

end
end TwinSwitch.RChenDisp

end ReboundDispDyadic
