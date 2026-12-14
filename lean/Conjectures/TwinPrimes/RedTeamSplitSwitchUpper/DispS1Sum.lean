import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispSmoothPeriodic
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2Defs
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispConductors
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS3

section PartDispS1Characters

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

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

/-- The two low-conductor characters in one term of the first dispersion sum
can be averaged over the units using only their primitive conductors. -/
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

end TwinSwitch.Disp

end PartDispS1Characters

section PartDispS1Polynomial

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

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

end TwinSwitch.Disp

end PartDispS1Polynomial

section PartDispS1

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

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

end TwinSwitch.Disp

end PartDispS1

section PartDispS1Sum

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def firstOne (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m : ℝ) / M) *
      ((∑ r ∈ T, β r * dispLow I L (q*r) m) *
        conj (∑ s ∈ T, β s * dispLow I L (q*s) m))

def zeroOneFull (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
    ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) * s1PairMean I L q r s M

def fixedZero1 (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
    ∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then
      β r * conj (β s) * ((M : ℂ) / (q*r*s) * bumpHat 0 * s1Energy I L q)
      else 0

lemma firstOne_eq_pairs (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) :
    firstOne I T β Q M L =
      ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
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
        (∀ q ∈ ETwo.qWindow Q, ∀ t ∈ T, ∀ f ≤ L, f ∣ q*t → f ∣ q) →
        (∀ q ∈ ETwo.qWindow Q, ∀ t ∈ T, ∀ n ∈ I, Nat.Coprime n (q*t)) →
        ‖firstOne I T β Q M L - zeroOneFull I T β Q M L‖ ≤
          ∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ‖β r‖ * ‖β s‖ *
            (C * (L : ℝ) ^ 2 * ((q*r).lcm (q*s)).divisors.card *
              ((L : ℝ) ^ 2 * I.card) ^ 2 /
              (((q*r).totient : ℝ) * ((q*s).totient : ℝ))) := by
  obtain ⟨C, hC, hPair⟩ := norm_s1Pair_sub_mean
  refine ⟨C, hC, ?_⟩
  intro I T β Q M L hM hT hperiod hI
  have heq : firstOne I T β Q M L - zeroOneFull I T β Q M L =
      ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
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

/-- The remaining zero-frequency difference is supported exactly on pairs
with a common factor. -/
lemma zeroOneFull_sub_fixedZero1 (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ)
    (hT : ∀ t ∈ T, 0 < t) :
    zeroOneFull I T β Q M L - fixedZero1 I T β Q M L =
      ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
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

end TwinSwitch.Disp

end PartDispS1Sum
