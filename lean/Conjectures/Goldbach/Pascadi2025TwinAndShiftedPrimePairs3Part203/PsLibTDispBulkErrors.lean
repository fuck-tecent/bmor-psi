import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispSmoothPeriodic
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispS2Bad
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTETwo
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorBridge

section PsLibTDispMeanSquareScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispMeanSquare
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- Energy of the short sequence in primitive characters of a fixed conductor. -/
def primEnergy (I : Finset ℕ) (f : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ f,
    if χ.IsPrimitive then ‖∑ n ∈ I, χ (n : ZMod f)‖ ^ 2 else 0

lemma primEnergy_nonneg (I : Finset ℕ) (f : ℕ) : 0 ≤ primEnergy I f := by
  unfold primEnergy
  exact Finset.sum_nonneg fun χ _ => by split_ifs <;> positivity

lemma primEnergy_largeSieve (I : Finset ℕ) {a b : ℕ} (hab : a ≤ b)
    (hI : I ⊆ Ioc a b) (F : ℕ) :
    ∑ f ∈ Icc 1 F, primEnergy I f ≤
      (Real.pi * ((b-a : ℕ) : ℝ) + (F : ℝ)^2) * I.card := by
  classical
  let c : ℕ → ℂ := fun n => if n ∈ I then 1 else 0
  have hc (f : ℕ) (χ : DirichletCharacter ℂ f) :
      (∑ n ∈ Ioc a b, c n * χ (n : ZMod f)) = ∑ n ∈ I, χ (n : ZMod f) := by
    simp only [c, ite_mul, zero_mul, one_mul, ← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hn => ⟨hI hn, hn⟩⟩
  have hcn : (∑ n ∈ Ioc a b, ‖c n‖^2) = (I.card : ℝ) := by
    simp only [c, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, norm_one, one_pow, zero_pow
      (by decide : (2 : ℕ) ≠ 0), ← Finset.sum_filter]
    have hs : (Ioc a b).filter (fun n => n ∈ I) = I := by
      ext n
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hn => ⟨hI hn, hn⟩⟩
    rw [hs]
    simp
  simpa only [primEnergy, hc, hcn] using SwitchSqrt.mult_large_sieve_Ioc F a b hab c

/-- Summing the reciprocal totient over multiples of a fixed conductor. -/
lemma sum_inv_totient_multiples {f D : ℕ} (hf : 1 ≤ f) (hD : 1 ≤ D) :
    (∑ q ∈ (Icc 1 D).filter (fun q => f ∣ q), 1 / (q.totient : ℝ)) ≤
      (1 / (f.totient : ℝ)) * ((2*Real.log (D : ℝ)+1)*(Real.log (D : ℝ)+1)) := by
  classical
  let S := (Icc 1 D).filter (fun q => f ∣ q)
  have hp (q : ℕ) (hq : q ∈ S) : q = f*(q/f) :=
    (Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2).symm
  have hmaps : ∀ q ∈ S, q/f ∈ Icc 1 D := by
    intro q hq
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hfq : f ≤ q := Nat.le_of_dvd hqI.1 (Finset.mem_filter.mp hq).2
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hfq hf, (Nat.div_le_self _ _).trans hqI.2⟩
  change (∑ q ∈ S, _) ≤ _
  calc
    _ ≤ ∑ q ∈ S, (1 / (f.totient : ℝ)) * (1 / ((q/f).totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hprod : (f.totient : ℝ) * ((q/f).totient : ℝ) ≤ (q.totient : ℝ) := by
        exact_mod_cast (show f.totient * (q/f).totient ≤ q.totient from
          (Nat.totient_super_multiplicative f (q/f)).trans_eq (congrArg Nat.totient (hp q hq).symm))
      have hp0 : (0 : ℝ) < (f.totient : ℝ) * ((q/f).totient : ℝ) := by
        have hf0 : (0 : ℝ) < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hf
        have hq0 : (0 : ℝ) < ((q/f).totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp (hmaps q hq)).1
        positivity
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le hp0 hprod
    _ ≤ (1 / (f.totient : ℝ)) * ∑ q ∈ Icc 1 D, 1 / (q.totient : ℝ) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum_of_injOn (fun q => q/f) ?_ ?_ (fun _ _ => le_rfl) ?_
      · intro p hp' q hq he
        change p/f = q/f at he
        exact (hp p hp').trans ((congrArg (fun z : ℕ => f*z) he).trans (hp q hq).symm)
      · intro q hq
        obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hq
        exact hmaps p hp'
      · intro q _ _
        positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left (SwitchSqrt.sum_inv_totient_Icc_le D hD) (by positivity)

/-- The high-conductor variance, extended by zero at modulus zero. -/
def highVariance (I : Finset ℕ) (L d : ℕ) : ℝ :=
  if h : d = 0 then 0 else
    letI : NeZero d := ⟨h⟩
    ∑ b : ZMod d, ‖classPartial I (L < ·) b‖ ^ 2

lemma highVariance_primitive (I : Finset ℕ) {d L : ℕ} (hd : 1 ≤ d)
    (hI : ∀ n ∈ I, Nat.Prime n ∧ d < n) :
    highVariance I L d = (1 / (d.totient : ℝ)) *
      ∑ f ∈ d.divisors.filter (L < ·), primEnergy I f := by
  classical
  have hd0 : d ≠ 0 := by omega
  let : NeZero d := ⟨hd0⟩
  rw [highVariance, dite_eq_right hd0, highClass_variance, sum_by_conductor]
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  have hfd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hf).1
  unfold primEnergy
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro χ _
  split_ifs with hp
  · rw [induced, dite_eq_left hfd]
    congr 2
    exact Finset.sum_congr rfl fun n hn => changeLevel_apply_nat hfd χ
      ((hI n hn).1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (hI n hn).2))
  · rfl

lemma highVariance_mean_le (I : Finset ℕ) {L D : ℕ} (hD : 1 ≤ D)
    (hI : ∀ n ∈ I, Nat.Prime n ∧ D < n) :
    (∑ d ∈ Icc 1 D, highVariance I L d) ≤
      ((2*Real.log (D : ℝ)+1)*(Real.log (D : ℝ)+1)) *
        ∑ f ∈ Ioc L D, (1 / (f.totient : ℝ)) * primEnergy I f := by
  classical
  have hg (d : ℕ) (hd : d ∈ Icc 1 D) : highVariance I L d =
      ∑ f ∈ (Ioc L D).filter (fun f => f ∣ d), (1 / (d.totient : ℝ)) * primEnergy I f := by
    obtain ⟨hd1,hdD⟩ := Finset.mem_Icc.mp hd
    rw [highVariance_primitive I hd1 (fun n hn => ⟨(hI n hn).1, hdD.trans_lt (hI n hn).2⟩), Finset.mul_sum]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext f
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hfd, _⟩, hLf⟩
      exact ⟨⟨hLf, (Nat.le_of_dvd hd1 hfd).trans hdD⟩, hfd⟩
    · rintro ⟨⟨hLf, _⟩, hfd⟩
      exact ⟨⟨hfd, by omega⟩, hLf⟩
  rw [Finset.sum_congr rfl hg]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f hf
  have hf1 : 1 ≤ f := by have := (Finset.mem_Ioc.mp hf).1; omega
  calc
    _ = (∑ d ∈ (Icc 1 D).filter (fun d => f ∣ d), (1 / (d.totient : ℝ))) * primEnergy I f := by
      rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ((1 / (f.totient : ℝ)) * ((2*Real.log (D : ℝ)+1)*(Real.log (D : ℝ)+1))) * primEnergy I f :=
      mul_le_mul_of_nonneg_right (sum_inv_totient_multiples hf1 hD) (primEnergy_nonneg I f)
    _ = _ := by ring

lemma primEnergy_tail (I : Finset ℕ) {a b L D : ℕ} (hab : a ≤ b)
    (hI : I ⊆ Ioc a b) (hL : 1 ≤ L) (hD : L ≤ D) :
    (∑ f ∈ Ioc L D, (1 / (f.totient : ℝ)) * primEnergy I f) ≤
      ((Nat.log 2 D + 1 : ℕ) : ℝ) * (2*Real.log (D : ℝ)+1) * (I.card : ℝ) *
        (Real.pi * ((b-a : ℕ) : ℝ) / L + 4*(D : ℝ)) := by
  classical
  let C : ℝ := 2*Real.log (D : ℝ)+1
  let g (f : ℕ) : ℝ := if f ≤ D then (1 / (f.totient : ℝ)) * primEnergy I f else 0
  have hg (f : ℕ) : 0 ≤ g f := by unfold g; split_ifs; exact mul_nonneg (by positivity) (primEnergy_nonneg I f); rfl
  have hD1 : 1 ≤ D := hL.trans hD
  have hC0 : 0 ≤ C := by
    have hh : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
    dsimp [C]; positivity
  have hblock (F : ℕ) (hF : L ≤ F) : (∑ f ∈ Ioc F (2*F), g f) ≤
      C * (I.card : ℝ) * (Real.pi * ((b-a : ℕ) : ℝ) / L + 4*(D : ℝ)) := by
    by_cases hFD : F ≤ D
    · have hpos : (0 : ℝ) < F := by exact_mod_cast hL.trans hF
      have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
      have hbound (f : ℕ) (hf : f ∈ Ioc F (2*F)) : g f ≤ (C / F) * primEnergy I f := by
        unfold g
        split_ifs with hfd
        · have hfp : (0 : ℝ) < f := by exact_mod_cast (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hf).1)
          have hf_nat : 1 ≤ f := by have := (Finset.mem_Ioc.mp hf).1; omega
          have hh := SwitchSqrt.div_totient_le_two_log_add_one f hf_nat
          have hlog := Real.log_le_log hfp (show (f : ℝ) ≤ D by exact_mod_cast hfd)
          have ht : (f : ℝ) / (f.totient : ℝ) ≤ C := by dsimp [C]; linarith
          apply mul_le_mul_of_nonneg_right _ (primEnergy_nonneg I f)
          calc (1 : ℝ) / (f.totient : ℝ) = ((f : ℝ) / f.totient) / (f : ℝ) := by field_simp [hfp.ne']
            _ ≤ C / (f : ℝ) := div_le_div_of_nonneg_right ht hfp.le
            _ ≤ C / (F : ℝ) := div_le_div_of_nonneg_left hC0 hpos
              (by exact_mod_cast (Finset.mem_Ioc.mp hf).1.le)
        · exact mul_nonneg (by positivity) (primEnergy_nonneg I f)
      have hsubset : Ioc F (2*F) ⊆ Icc 1 (2*F) := by
        intro n hn
        have hh := Finset.mem_Ioc.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, hh.2⟩
      calc
        _ ≤ ∑ f ∈ Ioc F (2*F), (C / F) * primEnergy I f := Finset.sum_le_sum hbound
        _ ≤ (C / F) * ∑ f ∈ Icc 1 (2*F), primEnergy I f := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun f _ _ => primEnergy_nonneg I f)) (by positivity)
        _ ≤ (C / F) * ((Real.pi * ((b-a : ℕ) : ℝ) + ((2*F : ℕ) : ℝ)^2) * I.card) :=
          mul_le_mul_of_nonneg_left (primEnergy_largeSieve I hab hI (2*F)) (by positivity)
        _ = C * (I.card : ℝ) * (Real.pi * ((b-a : ℕ) : ℝ) / F + 4*(F : ℝ)) := by
          push_cast
          field_simp [hpos.ne']
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add
          · exact div_le_div_of_nonneg_left (by positivity) hLpos (by exact_mod_cast hF)
          · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hFD) (by norm_num)
    · have hz (f : ℕ) (hf : f ∈ Ioc F (2*F)) : g f = 0 := by
        have hh := (Finset.mem_Ioc.mp hf).1
        simp [g, show ¬ f ≤ D by omega]
      rw [Finset.sum_eq_zero hz]
      positivity
  have hh (f : ℕ) (hf : f ∈ Ioc L D) : (1 / (f.totient : ℝ)) * primEnergy I f = g f := by
    simp [g, (Finset.mem_Ioc.mp hf).2]
  rw [Finset.sum_congr rfl hh]
  refine (SwitchSqrt.sum_Ioc_le_dyadic L D hL hD g hg).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 D + 1),
        C * (I.card : ℝ) * (Real.pi * ((b-a : ℕ) : ℝ) / L + 4*(D : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      apply hblock
      calc L = 1 * L := by simp
        _ ≤ 2 ^ j * L := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) _))
    _ = _ := by simp [C]; ring

/-- Elementary mean-square high-conductor bound, uniform in the marked subset. -/
lemma highVariance_mean_bound (I : Finset ℕ) {a b L D : ℕ} (hab : a ≤ b)
    (hI : I ⊆ Ioc a b) (hI' : ∀ n ∈ I, Nat.Prime n ∧ D < n)
    (hL : 1 ≤ L) (hD : L ≤ D) :
    (∑ d ∈ Icc 1 D, highVariance I L d) ≤
      ((2*Real.log (D : ℝ)+1)*(Real.log (D : ℝ)+1)) *
        (((Nat.log 2 D + 1 : ℕ) : ℝ) * (2*Real.log (D : ℝ)+1) * (I.card : ℝ) *
          (Real.pi * ((b-a : ℕ) : ℝ) / L + 4*(D : ℝ))) := by
  refine (highVariance_mean_le I (hL.trans hD) hI').trans ?_
  apply mul_le_mul_of_nonneg_left (primEnergy_tail I hab hI hL hD)
  have hD1 : 1 ≤ D := hL.trans hD
  have : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
  positivity

end
end TwinSwitch.Disp

end PsLibTDispMeanSquareScope

section PsLibTDispZeroThreeScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispZeroThree
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispMainTerm

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

lemma sum_classCount_mul {q : ℕ} [NeZero q] (I : Finset ℕ) (F : ZMod q → ℂ) :
    (∑ b : ZMod q, classCount I b * F b) = ∑ i ∈ I, F (i : ZMod q) := by
  classical
  simp only [classCount, card_eq_sum_indicators, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (i : ZMod q)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

lemma classCount_conj {q : ℕ} (I : Finset ℕ) (b : ZMod q) :
    (starRingEnd ℂ) (classCount I b) = classCount I b := by
  simp [classCount]

lemma classCount_pair {q : ℕ} [NeZero q] (I : Finset ℕ) :
    (∑ b : ZMod q, classCount I b * (starRingEnd ℂ) (classCount I b)) =
      ∑ i ∈ I, ∑ j ∈ I, if i ≡ j [MOD q] then (1 : ℂ) else 0 := by
  rw [sum_classCount_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [classCount_conj, classCount, card_eq_sum_indicators I (fun n : ℕ => (n : ZMod q) = (i : ZMod q))]
  apply Finset.sum_congr rfl
  intro j _
  exact if_congr ((ZMod.natCast_eq_natCast_iff _ _ _).trans ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩) rfl rfl

lemma classMain_variance (I : Finset ℕ) {q : ℕ} [NeZero q] (L : ℕ)
    (hI : ∀ n ∈ I, Nat.Coprime n q) :
    (∑ b : ZMod q, classPartial I (· ≤ L) b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) -
      2 * (∑ b : ZMod q, classCount I b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) +
      (∑ b : ZMod q, classCount I b * (starRingEnd ℂ) (classCount I b)) =
      ((∑ b : ZMod q, ‖classPartial I (L < ·) b‖ ^ 2 : ℝ) : ℂ) := by
  classical
  simp_rw [← classPartial_true I hI]
  have hnorm : ((∑ b : ZMod q, ‖classPartial I (L < ·) b‖ ^ 2 : ℝ) : ℂ) =
      ∑ b : ZMod q, classPartial I (L < ·) b * (starRingEnd ℂ) (classPartial I (L < ·) b) := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  have hAP : (∑ b : ZMod q,
      classPartial I (fun _ => True) b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) =
      (∑ b : ZMod q, classPartial I (· ≤ L) b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) := by
    simp only [classPartial_pair, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hc : χ.conductor ≤ L <;> simp [hc]
  have hPA : (∑ b : ZMod q,
      classPartial I (· ≤ L) b * (starRingEnd ℂ) (classPartial I (fun _ => True) b)) =
      (∑ b : ZMod q, classPartial I (· ≤ L) b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) := by
    simp only [classPartial_pair, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hc : χ.conductor ≤ L <;> simp [hc]
  simp_rw [← classPartial_split I L]
  simp only [map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [hAP, hPA]
  ring

end
end TwinSwitch.Disp

end PartDispMainTerm

section PartDispZeroThree

open Finset BigOperators SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

/-- The common coefficient of the progression variance at the first modulus. -/
def mainFactor (β : ℕ → ℂ) (M R S q : ℕ) : ℂ :=
  ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
    if t.Coprime u then β t * conj (β u) * jointZero M q t u else 0

/-- Apply the common coefficient to the local zero-frequency expression. -/
def commonMain (β : ℕ → ℂ) (M Q R S : ℕ) (V : ℕ → ℂ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) * (mainFactor β M R S q * V q)

/-- The third zero frequency with the literal short-variable diagonal restored. -/
def zero3full (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) : ℂ :=
  commonMain β M Q R S (fun q => ∑ i ∈ I, ∑ j ∈ I, if i ≡ j [MOD q] then 1 else 0)

lemma zero3bulk_eq_commonMain (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) :
    zero3bulk I β M Q R S = commonMain β M Q R S
      (fun q => ∑ i ∈ I, ∑ j ∈ I, if i ≠ j ∧ i ≡ j [MOD q] then 1 else 0) := by
  classical
  unfold zero3bulk bulkSum commonMain
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ≠ j ∧ i ≡ j [MOD q] <;> simp [h, mainFactor]

lemma sub_diagonal_count (I : Finset ℕ) (q : ℕ) :
    (∑ i ∈ I, ∑ j ∈ I, if i ≡ j [MOD q] then (1 : ℂ) else 0) -
      (∑ i ∈ I, ∑ j ∈ I, if i ≠ j ∧ i ≡ j [MOD q] then (1 : ℂ) else 0) = (I.card : ℂ) := by
  classical
  simp only [← Finset.sum_sub_distrib]
  have hconst : (I.card : ℂ) = ∑ _i ∈ I, (1 : ℂ) := by simp
  rw [hconst]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp [Nat.ModEq.refl]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp [hi]

lemma zero3_diagonal (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) :
    zero3full I β M Q R S - zero3bulk I β M Q R S =
      commonMain β M Q R S (fun _ => (I.card : ℂ)) := by
  rw [zero3full, zero3bulk_eq_commonMain]
  unfold commonMain
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← mul_sub, ← mul_sub, sub_diagonal_count]

lemma commonMain_linear (β : ℕ → ℂ) (M Q R S : ℕ) (F G H : ℕ → ℂ) :
    commonMain β M Q R S F - 2 * commonMain β M Q R S G + commonMain β M Q R S H =
      commonMain β M Q R S (fun q => F q - 2 * G q + H q) := by
  unfold commonMain
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma norm_commonMain_bump_le (x : ℝ) : ‖bumpC x‖ ≤ 1 := by
  rw [bumpC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpFun_nonneg _)]
  exact bumpFun_le_one _

lemma norm_mainFactor_le (β : ℕ → ℂ) {M Q R S q : ℕ} {B : ℝ}
    (hQ : 0 < Q) (hT : 0 < R*S) (hq : q ∈ ETwo.qWindow Q) (hB : 0 ≤ B)
    (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ B) :
    ‖mainFactor β M R S q‖ ≤ 64 * B^2 * (M : ℝ) / Q := by
  classical
  let T := R*S
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hqlo : (Q : ℝ) ≤ 2*q := by exact_mod_cast (Finset.mem_filter.mp hq).2.1
  obtain ⟨c, hc1, hc2, hc⟩ := bumpHat_zero_real
  have hnorm0 : ‖bumpHat 0‖ ≤ 2 := by rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hc2
  have hcard : ((bulkT R S).card : ℝ) ≤ 4*T := by
    have hh : (bulkT R S).card ≤ 4*T := by
      apply (Finset.card_filter_le _ _).trans
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hh
  have hterm (t : ℕ) (ht : t ∈ bulkT R S) (u : ℕ) (hu : u ∈ bulkT R S) :
      ‖if t.Coprime u then β t * conj (β u) * jointZero M q t u else 0‖ ≤
        4 * B^2 * (M : ℝ) / ((Q : ℝ)*T^2) := by
    by_cases hcop : t.Coprime u
    · have htT : (T : ℝ) ≤ t := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
      have huT : (T : ℝ) ≤ u := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
      have htpos : (0 : ℝ) < t := hTr.trans_le htT
      have hupos : (0 : ℝ) < u := hTr.trans_le huT
      simp only [ite_eq_left hcop, jointZero, norm_mul, Complex.norm_conj, norm_div, Complex.norm_natCast]
      calc _ ≤ B^2 * ((M : ℝ)/((q : ℝ)*t*u) * 2) := by
            apply mul_le_mul
            · rw [pow_two]; exact mul_le_mul (hβ t ht) (hβ u hu) (norm_nonneg _) hB
            · exact mul_le_mul_of_nonneg_left hnorm0 (by positivity)
            · positivity
            · positivity
        _ ≤ _ := by
          have hl : (Q : ℝ)*T^2 ≤ 2*((q : ℝ)*t*u) := by
            calc (Q : ℝ)*T^2 = (Q : ℝ)*(T*T) := by ring
              _ ≤ (2*(q : ℝ))*((t : ℝ)*u) := mul_le_mul hqlo
                (mul_le_mul htT huT hTr.le htpos.le) (by positivity) (by positivity)
              _ = _ := by ring
          rw [le_div_iff₀ (by positivity : 0 < (Q : ℝ)*T^2)]
          rw [show B^2 * ((M : ℝ)/((q : ℝ)*t*u) * 2) * ((Q : ℝ)*T^2) =
            (2*B^2*(M : ℝ)/((q : ℝ)*t*u))*((Q : ℝ)*T^2) by ring]
          apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq
          field_simp [hqpos.ne',htpos.ne',hupos.ne']
          ring
    · simp [hcop]
      positivity
  unfold mainFactor
  calc _ ≤ ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
        ‖if t.Coprime u then β t * conj (β u) * jointZero M q t u else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _t ∈ bulkT R S, ∑ _u ∈ bulkT R S, 4*B^2*(M : ℝ)/((Q : ℝ)*T^2) :=
      Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun u hu => hterm t ht u hu
    _ = ((bulkT R S).card : ℝ)^2 * (4*B^2*(M : ℝ)/((Q : ℝ)*T^2)) := by simp; ring
    _ ≤ (4*(T : ℝ))^2 * (4*B^2*(M : ℝ)/((Q : ℝ)*T^2)) := by gcongr
    _ = _ := by field_simp [hQr.ne',hTr.ne']; ring

lemma norm_commonMain_le (β : ℕ → ℂ) {M Q R S : ℕ} {B : ℝ} (V : ℕ → ℂ)
    (hQ : 0 < Q) (hT : 0 < R*S) (hB : 0 ≤ B)
    (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ B) :
    ‖commonMain β M Q R S V‖ ≤
      (64 * B^2 * (M : ℝ) / Q) * ∑ q ∈ ETwo.qWindow Q, ‖V q‖ := by
  unfold commonMain
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  simp only [norm_mul]
  have hleft := norm_mainFactor_le β hQ hT hq hB hβ (M := M)
  have hinner : ‖mainFactor β M R S q‖ * ‖V q‖ ≤
      (64*B^2*(M : ℝ)/Q)*‖V q‖ := mul_le_mul_of_nonneg_right hleft (norm_nonneg _)
  exact (mul_le_of_le_one_left (by positivity) (norm_commonMain_bump_le _)).trans hinner

end
end TwinSwitch.Disp

end PartDispZeroThree

end PsLibTDispZeroThreeScope

section PsLibTDispBulkBoundScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkBound
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispBulkRaw

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp
noncomputable section

lemma bulk_sum_sub (I : Finset ℕ) (β : ℕ → ℂ) (Q R S : ℕ)
    (g f k : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (c : ℂ) :
    bulkSum I β Q R S g - (bulkSum I β Q R S f + c * bulkSum I β Q R S k) =
      bulkSum I β Q R S
        (fun q t u i j => g q t u i j - (f q t u i j + c * k q t u i j)) := by
  simp only [bulkSum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j ∧ i ≡ j [MOD q]
  · simp only [ite_eq_left h, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  · simp [h]

lemma jointNZ_eq_rawInner {I : Finset ℕ} {N Q R S : ℕ} (m : BulkRange I N Q R S)
    (β : ℕ → ℂ) (M H q : ℕ) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) :
    (∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S, if t.Coprime u then
        β t * conj (β u) * jointNZ M H q t u i j else 0) =
    rawInner β M H (R*S) 0 q i j := by
  simp only [bulkT, sum_filter, rawInner]
  refine sum_congr rfl fun t ht => ?_
  by_cases ht' : Odd t
  · rw [ite_eq_left ht']
    refine sum_congr rfl fun u hu => ?_
    have hit := m.coprime_t hi ht
    have hju := m.coprime_t hj hu
    by_cases hc : t.Coprime u
    · by_cases hu' : Odd u
      · rw [ite_eq_left hu', ite_eq_left hc, ite_eq_left ⟨hc,ht',hu',hit,hju⟩]
        unfold jointNZ
        ring
      · simp [modCond, hu']
    · simp [modCond, hc]
  · simp [modCond, ht']

lemma bulk_jointNZ_eq_raw {I : Finset ℕ} {N Q R S : ℕ} (m : BulkRange I N Q R S)
    (β : ℕ → ℂ) (M H : ℕ) :
    bulkSum I β Q R S (jointNZ M H) =
      raw (shortMarker I) β M N Q R S H 0 := by
  simp only [bulkSum, raw, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  symm
  have hz (i j : ℕ) (h : i ∉ I ∨ j ∉ I) :
      (if pairCond q i j then
        (bumpFun ((q:ℝ)/Q):ℂ) * shortMarker I i * conj (shortMarker I j) *
          rawInner β M H (R*S) 0 q i j else 0) = 0 := by
    rcases h with h|h <;> simp [shortMarker, h]
  refine Eq.trans (sum_subset m.hsub (fun i _ hi => sum_eq_zero fun j _ => hz i j (Or.inl hi))).symm ?_
  refine sum_congr rfl fun i hi => ?_
  refine Eq.trans (sum_subset m.hsub (fun j _ hj => hz i j (Or.inr hj))).symm ?_
  refine sum_congr rfl fun j hj => ?_
  have hc : pairCond q i j ↔ i ≠ j ∧ i ≡ j [MOD q] :=
    ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, m.coprime_pair hi hj h.1, h.2⟩⟩
  by_cases h : i ≠ j ∧ i ≡ j [MOD q]
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h, jointNZ_eq_rawInner m β M H q hi hj]
    simp [shortMarker,hi,hj,bumpC]
  · rw [ite_eq_right (mt hc.mp h), ite_eq_right h, mul_zero]

end
end TwinSwitch.Disp

end PartDispBulkRaw

section PartDispBulkNorm

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp
noncomputable section

private lemma norm_sum_budget {I : Finset ℕ} {f : ℕ → ℂ} {B D : ℝ}
    (hD : (I.card:ℝ) ≤ D) (hB : 0 ≤ B) (hf : ∀ i ∈ I, ‖f i‖ ≤ B) :
    ‖∑ i ∈ I, f i‖ ≤ D*B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hD hB

lemma bulkSum_norm {I : Finset ℕ} {N Q R S : ℕ} {β : ℕ → ℂ} {B E : ℝ}
    {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ}
    (m : BulkRange I N Q R S) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ B)
    (hg : ∀ q ∈ qWindow Q, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → i ≡ j [MOD q] →
      ∀ t ∈ bulkT R S, ∀ u ∈ bulkT R S, t.Coprime u → ‖g q t u i j‖ ≤ E) :
    ‖bulkSum I β Q R S g‖ ≤ 192*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2*E := by
  have hi : (I.card:ℝ) ≤ 2*(N:ℝ) := by
    have hn : 0 < N := lt_of_le_of_lt (Nat.zero_le _) m.ht
    exact_mod_cast (card_le_card m.hsub).trans (show (Icc N (2*N)).card ≤ 2*N by
      rw [Nat.card_Icc]; omega)
  have ht : ((bulkT R S).card:ℝ) ≤ 4*((R*S:ℕ):ℝ) := by
    have hm := m.ht0
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc (R*S) (4*(R*S))).card ≤ 4*(R*S) by rw [Nat.card_Icc]; omega)
  have hq : ((qWindow Q).card:ℝ) ≤ 3*Q := by
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc 1 (3*Q)).card ≤ 3*Q by rw [Nat.card_Icc]; omega)
  let E₁ := 4*((R*S:ℕ):ℝ) * (4*((R*S:ℕ):ℝ) * (B*B*E))
  let E₂ := 2*(N:ℝ) * (2*N*E₁)
  have h₁ : 0 ≤ E₁ := by unfold E₁; positivity
  have h₂ : 0 ≤ E₂ := by unfold E₂; positivity
  have he : 192*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2*E = 3*Q*E₂ := by
    unfold E₂ E₁
    ring
  rw [he, bulkSum]
  refine norm_sum_budget hq h₂ fun q hq' => ?_
  rw [norm_mul]
  have hb : ‖bumpC ((q:ℝ)/Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  refine norm_sum_budget hi (by positivity : 0 ≤ 2*(N:ℝ)*E₁) fun i hi' => ?_
  refine norm_sum_budget hi h₁ fun j hj' => ?_
  split_ifs with h
  · refine norm_sum_budget ht (by positivity : 0 ≤ 4*((R*S:ℕ):ℝ) * (B*B*E)) fun t ht' => ?_
    refine norm_sum_budget ht (by positivity : 0 ≤ B*B*E) fun u hu' => ?_
    split_ifs with hc
    · rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (mul_le_mul (hβ t ht') (hβ u hu') (norm_nonneg _) hB)
        (hg q hq' i hi' j hj' h.1 h.2 t ht' u hu' hc) (norm_nonneg _) (by positivity)
    · rw [norm_zero]
      positivity
  · rwa [norm_zero]

def bulkModulus (Q R S : ℕ) : ℝ := 48*Q*((R*S:ℕ):ℝ)^2

lemma le_bulkModulus {q t u Q R S : ℕ} (hq : q ∈ qWindow Q)
    (ht : t ∈ bulkT R S) (hu : u ∈ bulkT R S) :
    ((q*t*u:ℕ):ℝ) ≤ bulkModulus Q R S := by
  have hq' := (mem_Icc.mp (mem_filter.mp hq).1).2
  have ht' := (mem_Icc.mp (mem_filter.mp ht).1).2
  have hu' := (mem_Icc.mp (mem_filter.mp hu).1).2
  unfold bulkModulus
  exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul hq' ht') hu').trans_eq
    (show 3*Q*(4*(R*S))*(4*(R*S)) = 48*Q*(R*S)^2 by ring)

end
end TwinSwitch.Disp

end PartDispBulkNorm

section PartDispBulk

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- The part of the third sum whose secondary moduli are coprime and whose
two distinct short primes agree modulo the common factor. -/
def bulk3 (I : Finset ℕ) (β : ℕ → ℂ) (K M Q R S : ℕ) : ℂ :=
  bulkSum I β Q R S (jointCount K M)

/-- Uniform truncation in the common modulus and both product moduli. -/
theorem bulk3_poisson (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Finset ℕ} {N Q R S : ℕ}, BulkRange I N Q R S →
      ∀ {K M H : ℕ} {β : ℕ → ℂ} {B : ℝ}, 1 ≤ M → 3*M ≤ K → 0 ≤ B →
      (∀ t ∈ bulkT R S, ‖β t‖ ≤ B) →
      ‖bulk3 I β K M Q R S - (zero3bulk I β M Q R S +
        (M:ℂ) * raw (shortMarker I) β M N Q R S H 0)‖ ≤
        C*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2 * (bulkModulus Q R S/M) *
          (bulkModulus Q R S / (((H+1:ℕ):ℝ)*M))^P := by
  obtain ⟨C,hC,hP⟩ := joint_poisson_bump P
  refine ⟨192*C,by positivity,?_⟩
  intro I N Q R S m K M H β B hM hK hB hβ
  rw [bulk3, zero3bulk, ← bulk_jointNZ_eq_raw m β M H, bulk_sum_sub]
  let E := C * (bulkModulus Q R S/M) * (bulkModulus Q R S / (((H+1:ℕ):ℝ)*M))^P
  have hD : 0 ≤ bulkModulus Q R S := by unfold bulkModulus; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine le_trans (bulkSum_norm m hB hE hβ ?_) (le_of_eq ?_)
  · intro q hq i hi j hj hne he t ht u hu htu
    have hq' : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have ht' : 0 < t := m.ht0.trans (mem_Icc.mp (mem_filter.mp ht).1).1
    have hu' : 0 < u := m.ht0.trans (mem_Icc.mp (mem_filter.mp hu).1).1
    have hi' := Nat.coprime_mul_iff_right.mpr ⟨m.coprime_q hi hq,
      m.coprime_t hi (mem_filter.mp ht).1⟩
    have hj' := Nat.coprime_mul_iff_right.mpr ⟨m.coprime_q hj hq,
      m.coprime_t hj (mem_filter.mp hu).1⟩
    have hi₀ : 0 < i := (m.hprime i hi).pos
    have hj₀ : 0 < j := (m.hprime j hj).pos
    have h := hP q t u i j K H 0 M hq' ht' hu' hi₀ hj₀ (m.coprime_pair hi hj hne)
      htu hi' hj' he le_rfl (by exact_mod_cast hM) (by rw [zero_add]; exact_mod_cast hK)
    rw [← joint_poisson_split]
    simp only [sub_zero] at h
    refine h.trans ?_
    have hd := le_bulkModulus hq ht hu
    unfold E
    gcongr
  · unfold E
    ring

end
end TwinSwitch.Disp

end PartDispBulk

section PartDispBulkBound

open Finset Filter TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

lemma bulk_ratio {M Q R S H : ℕ} {Y : ℝ} (hm : 1 ≤ M) (hy : 1 ≤ Y)
    (hcut : Y*Q*((R*S:ℕ):ℝ)^2 < ((H+1:ℕ):ℝ)*M) :
    bulkModulus Q R S / (((H+1:ℕ):ℝ)*M) ≤ 48/Y := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), bulkModulus]
  exact le_trans (le_of_eq (show 48*Q*((R*S:ℕ):ℝ)^2*Y = 48*(Y*Q*((R*S:ℕ):ℝ)^2) by ring))
    (mul_le_mul_of_nonneg_left hcut.le (by norm_num))

private lemma bulk_combine {M N Q T C D B Y E : ℝ} {P : ℕ} (hm : 0 < M) (hq : 0 < Q) :
    M*(1^2*B^2*N^2/Q*E) +
      C*(D*B)^2*Q*N^2*T^2*(48*Q*T^2/M)*(48/Y)^P =
    M*N^2/Q*B^2*(E + 48*C*D^2*Q^3*T^4/M^2*(48/Y)^P) := by
  field_simp

theorem bulk3_le (hspec : SpectralInput) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {I : Finset ℕ} {Y Z : ℝ} {K M N Q R S H : ℕ} {D B : ℝ} {w : ℕ → ℕ → ℂ},
      BulkRange I N Q R S → Ranges x Y Z M N Q R S H → 3*M ≤ K →
      Y*Q*((R*S:ℕ):ℝ)^2 < ((H+1:ℕ):ℝ)*M → 0 ≤ D → 0 ≤ B →
      (∀ t ∈ bulkT R S, (t.divisors.card:ℝ) ≤ D) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ B) →
      ‖bulk3 I (splitWeight R S w) K M Q R S - zero3bulk I (splitWeight R S w) M Q R S‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*B^2*(x^(1/10^10:ℝ)*Real.sqrt (Y/Z) +
          C*D^2*(Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2*(48/Y)^P) := by
  obtain ⟨C,hC,hp⟩ := bulk3_poisson P
  refine ⟨48*C,by positivity,?_⟩
  filter_upwards [raw_le hspec] with x he
  intro I Y Z K M N Q R S H D B w b m hK hcut hD hB hd hw
  have hb (t : ℕ) (ht : t ∈ bulkT R S) : ‖splitWeight R S w t‖ ≤ D*B :=
    (norm_splitWeight_le w m.hs (m.tpos.trans (mem_Icc.mp (mem_filter.mp ht).1).1) hB hw).trans
      (mul_le_mul_of_nonneg_right (hd _ ht) hB)
  have hp' := hp (H := H) b m.hm hK (mul_nonneg hD hB) hb
  have hα (n : ℕ) (_ : n ∈ Icc N (2*N)) : ‖shortMarker I n‖ ≤ 1 := by
    unfold shortMarker
    split_ifs <;> simp
  have he' := he m (M₀ := 0) (by rw [abs_zero]; positivity) hB hα hw
  have hratio := bulk_ratio m.hm m.hy hcut
  have hm : 0 < (M:ℝ) := by exact_mod_cast m.hm
  have hq : 0 < (Q:ℝ) := by exact_mod_cast m.hq
  have hmod : 0 ≤ bulkModulus Q R S := by unfold bulkModulus; positivity
  let z := (M:ℂ) * raw (shortMarker I) (splitWeight R S w) M N Q R S H 0
  let a := bulk3 I (splitWeight R S w) K M Q R S
  let c := zero3bulk I (splitWeight R S w) M Q R S
  have hz : a - c = z + (a - (c + z)) := by ring
  change ‖a-c‖ ≤ _
  rw [hz, ← bulk_combine hm hq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hp'.trans ?_))
  · unfold z
    rw [norm_mul, Complex.norm_natCast, ← mul_assoc _ _ (Real.sqrt _)]
    exact mul_le_mul_of_nonneg_left he' hm.le
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio P) (by positivity)

end TwinSwitch.Disp

end PartDispBulkBound

end PsLibTDispBulkBoundScope

section PsLibTDispWeightedMainScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispWeightedMain
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators SwitchSqrt
open scoped ComplexConjugate Classical

namespace TwinSwitch.Disp

noncomputable section

/-- The harmonic mass of a folded secondary-modulus weight. -/
def secondaryMass (β : ℕ → ℂ) (R S : ℕ) : ℝ :=
  ∑ r ∈ bulkT R S, ‖β r‖ / (r : ℝ)

lemma norm_mainFactor_harmonic (β : ℕ → ℂ) {M Q R S q : ℕ}
    (hQ : 0 < Q) (hT : 0 < R*S) (hq : q ∈ ETwo.qWindow Q) :
    ‖mainFactor β M R S q‖ ≤ 4 * (M : ℝ) / Q * (secondaryMass β R S)^2 := by
  classical
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqlo : (Q : ℝ) ≤ 2*q := by exact_mod_cast (Finset.mem_filter.mp hq).2.1
  obtain ⟨c,hc1,hc2,hc⟩ := bumpHat_zero_real
  have hc0 : 0 ≤ c := by linarith
  have hhat : ‖bumpHat 0‖ ≤ 2 := by rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc2
  have hm : 2*(M : ℝ)/q ≤ 4*(M : ℝ)/Q := by
    apply (div_le_div_iff₀ hqpos hQpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hqlo (Nat.cast_nonneg M)]
  have htpos (t : ℕ) (ht : t ∈ bulkT R S) : (0 : ℝ) < t := by
    exact_mod_cast hT.trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
  unfold mainFactor
  calc _ ≤ ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
        ‖if t.Coprime u then β t * conj (β u) * jointZero M q t u else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
        4*(M : ℝ)/Q * (‖β t‖/(t : ℝ) * (‖β u‖/(u : ℝ))) := by
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro u hu
      by_cases hh : t.Coprime u
      · simp only [ite_eq_left hh, jointZero, norm_mul, Complex.norm_conj, norm_div, Complex.norm_natCast]
        calc _ ≤ ‖β t‖ * ‖β u‖ * ((M : ℝ)/((q : ℝ)*t*u)*2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhat (by positivity)) (by positivity)
          _ = (2*(M : ℝ)/q) * (‖β t‖/(t : ℝ)*(‖β u‖/(u : ℝ))) := by
                field_simp [hqpos.ne',(htpos t ht).ne',(htpos u hu).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)
      · simp [hh]; positivity
    _ = _ := by
      unfold secondaryMass
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      simp only [Finset.mul_sum]

lemma norm_commonMain_harmonic (β : ℕ → ℂ) {M Q R S : ℕ} (V : ℕ → ℂ)
    (hQ : 0 < Q) (hT : 0 < R*S) :
    ‖commonMain β M Q R S V‖ ≤ (4*(M : ℝ)/Q * (secondaryMass β R S)^2) *
      ∑ q ∈ ETwo.qWindow Q, ‖V q‖ := by
  unfold commonMain
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  simp only [norm_mul]
  have hh := mul_le_mul_of_nonneg_right (norm_mainFactor_harmonic β hQ hT hq (M := M)) (norm_nonneg (V q))
  exact (mul_le_of_le_one_left (by positivity) (norm_commonMain_bump_le _)).trans hh

lemma highVariance_nonneg (I : Finset ℕ) (L q : ℕ) : 0 ≤ highVariance I L q := by
  unfold highVariance
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma highVariance_zero (I : Finset ℕ) {L q : ℕ} (hL : q ≤ L) : highVariance I L q = 0 := by
  classical
  unfold highVariance
  split_ifs with hq
  · rfl
  · let : NeZero q := ⟨hq⟩
    apply Finset.sum_eq_zero
    intro b _
    have hh (χ : DirichletCharacter ℂ q) : ¬ L < χ.conductor := by
      exact not_lt.mpr ((Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level).trans hL)
    simp [classPartial, hh]

end
end TwinSwitch.Disp

end PsLibTDispWeightedMainScope

section PsLibTDispBulkErrorsScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkErrors
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispBulkCompare

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def smoothThree (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) : ℂ :=
  ∑ q ∈ qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m : ℝ)/M) *
      ((∑ t ∈ bulkT R S, β t * countRow I (q*t) m) *
        conj (∑ u ∈ bulkT R S, β u * countRow I (q*u) m))

def jointHits (M q t u i j : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 (3*M),
    if (m*i) ≡ 2 [MOD q*t] ∧ (m*j) ≡ 2 [MOD q*u] then 1 else 0

def badCountThree (I Qs T : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ q ∈ Qs, ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ T, ∑ u ∈ T,
    if i = j ∨ ¬ Nat.Coprime t u then jointHits M q t u i j else 0

lemma norm_jointCount_le (M q t u i j : ℕ) :
    ‖jointCount (3*M) M q t u i j‖ ≤ jointHits M q t u i j := by
  rw [jointCount, jointHits, sum_filter]
  refine norm_sum_le_of_le _ fun m _ => ?_
  split_ifs
  · rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  · simp

lemma smoothThree_eq (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) :
    smoothThree I β M Q R S =
      ∑ q ∈ qWindow Q, bumpC ((q:ℝ)/Q) *
        ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
          β t * conj (β u) * jointCount (3*M) M q t u i j := by
  unfold smoothThree
  refine sum_congr rfl fun q _ => ?_
  rw [sum_s3_expand]
  simp_rw [mul_sum, sum_comm (s := bulkT R S) (t := I)]

lemma bulk3_eq_full (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) :
    bulk3 I β (3*M) M Q R S =
      ∑ q ∈ qWindow Q, bumpC ((q:ℝ)/Q) *
        ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
          if i = j ∨ ¬ Nat.Coprime t u then 0
          else β t * conj (β u) * jointCount (3*M) M q t u i j := by
  unfold bulk3 bulkSum
  refine sum_congr rfl fun q hq => congrArg (_ * ·) ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  by_cases he : i ≡ j [MOD q]
  · rw [ite_eq_left ⟨hij,he⟩]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    by_cases ht : t.Coprime u <;> simp [ht,hij]
  · rw [ite_eq_right (fun h => he h.2)]
    obtain ⟨hq₁,_,hodd⟩ := mem_filter.mp hq
    have hq' : 0 < q := (mem_Icc.mp hq₁).1
    simp [jointCount_eq_zero_of_ne hq' hodd he]

private lemma norm_sum_on_support {A T : Finset ℕ} {f : ℕ → ℂ} {g : ℕ → ℝ}
    (hT : T ⊆ A) (hz : ∀ t ∈ A, t ∉ T → f t = 0)
    (h : ∀ t ∈ T, ‖f t‖ ≤ g t) :
    ‖∑ t ∈ A, f t‖ ≤ ∑ t ∈ T, g t := by
  rw [← sum_subset hT hz]
  exact norm_sum_le_of_le _ h

lemma smoothThree_sub_bulk3_aux (I T : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ)
    {B : ℝ} (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ T, ‖β t‖ ≤ B) :
    ‖smoothThree I β M Q R S - bulk3 I β (3*M) M Q R S‖ ≤
      B^2 * badCountThree I (qWindow Q) T M := by
  rw [smoothThree_eq, bulk3_eq_full, ← sum_sub_distrib, badCountThree, mul_sum]
  refine norm_sum_le_of_le _ fun q _ => ?_
  rw [← mul_sub, norm_mul]
  have hb : ‖bumpC ((q:ℝ)/Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  simp only [← sum_sub_distrib, mul_sum]
  refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ =>
    norm_sum_on_support hT ?_ fun t ht => norm_sum_on_support hT ?_ fun u hu => ?_
  · intro t ht hnot
    simp [hz t ht hnot]
  · intro u hu hnot
    simp [hz u hu hnot]
  split_ifs
  · rw [sub_zero, norm_mul, norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul (mul_le_mul (hβ _ ht) (hβ _ hu) (norm_nonneg _) hB)
      (norm_jointCount_le _ _ _ _ _ _) (norm_nonneg _) (by positivity)
  · simp

private lemma badHits_eq (M q t u i j : ℕ) :
    (if i = j ∨ ¬Nat.Coprime t u then jointHits M q t u i j else 0) =
      ∑ m ∈ Icc 1 (3*M),
        if (m*i) ≡ 2 [MOD q*t] then
          if (m*j) ≡ 2 [MOD q*u] ∧ (i=j ∨ ¬ Nat.Coprime t u) then (1:ℝ) else 0
        else 0 := by
  by_cases h : i=j ∨ ¬ Nat.Coprime t u
  · rw [ite_eq_left h, jointHits]
    refine sum_congr rfl fun m _ => ?_
    simp [h, ite_and]
  · simp [h]

lemma badCountThree_eq (I Qs T : Finset ℕ) (M : ℕ) :
    badCountThree I Qs T M =
      ((∑ m ∈ Icc 1 (3*M), ∑ i ∈ I, ∑ q ∈ Qs, ∑ t ∈ T,
         if (m*i) ≡ 2 [MOD q*t] then
           ((I ×ˢ T).filter (fun z => (m*z.1) ≡ 2 [MOD q*z.2] ∧
             (i=z.1 ∨ ¬ Nat.Coprime t z.2))).card
         else 0 : ℕ) : ℝ) := by
  simp only [badCountThree, badHits_eq, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  simp_rw [sum_comm (s := T) (t := Icc 1 (3*M)),
    sum_comm (s := I) (t := Icc 1 (3*M)), sum_comm (s := Qs) (t := Icc 1 (3*M))]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : (m*i) ≡ 2 [MOD q*t]
  · simp only [ite_eq_left h]
    rw [← sum_product', sum_boole]
  · simp [h]

end
end TwinSwitch.Disp

end PartDispBulkCompare

section PartDispExceptional

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- The size of a rectangular relation, bounded using its fibers over the first coordinate. -/
lemma card_filter_product_le {α β : Type*} (I : Finset α) (T : Finset β) (P : α → β → Prop)
    [∀ i, DecidablePred (P i)] (K : ℕ) (h : ∀ i ∈ I, (T.filter (P i)).card ≤ K) :
    ((I ×ˢ T).filter (fun p => P p.1 p.2)).card ≤ I.card*K := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  calc _ ≤ ∑ _i ∈ I, K := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact h i hi
    _ = _ := by simp

lemma dvd_shift_of_mul_cong {q m i : ℕ} (hmi : 2 ≤ m*i) (h : m*i ≡ 2 [MOD q]) : q ∣ m*i - 2 :=
  (Nat.modEq_iff_dvd' hmi).mp h.symm

lemma card_secondary_coprime_or_diag (I T : Finset ℕ) {q r i m N Q₀ W K : ℕ}
    (hQ₀ : 0 < Q₀) (hQ : Q₀ ≤ q) (hQr : Odd q) (hr0 : 0 < r) (hro : Odd r)
    (hW : 0 < W) (hm : 1 ≤ m) (hi : i ∈ I) (hI : ∀ j ∈ I, 3 ≤ j ∧ j ≤ N)
    (hrough : ∀ f : ℕ, Nat.Prime f → f ∣ r → W ≤ f)
    (hτr : r.divisors.card ≤ K) (hτ : ∀ j ∈ I, (m*j-2).divisors.card ≤ K)
    (hmi : m*i ≡ 2 [MOD q*r]) :
    ((I ×ˢ T).filter (fun z =>
      (m*z.1) ≡ 2 [MOD q*z.2] ∧ (i=z.1 ∨ ¬ Nat.Coprime r z.2))).card ≤
        K + K * (N/(Q₀*W)+1) * K := by
  classical
  let valid (j s : ℕ) : Prop := (m*j) ≡ 2 [MOD q*s]
  let : ∀ j, DecidablePred (valid j) := fun _ _ => Nat.instDecidableModEq
  let Diag := (({i} : Finset ℕ) ×ˢ T).filter (fun z => valid z.1 z.2)
  let Fs := r.divisors.filter (fun f => Nat.Prime f ∧ W ≤ f)
  let fiber (f : ℕ) := (((I.filter (fun j => j ≡ i [MOD q*f])) ×ˢ T).filter (fun z => valid z.1 z.2))
  have hτpair (j : ℕ) (hj : j ∈ I) : (T.filter (valid j)).card ≤ K := by
    refine (Finset.card_le_card (t := (m*j-2).divisors) ?_).trans (hτ j hj)
    intro s hs
    have hpos : 2 < m*j := by
      have hj3 := (hI j hj).1
      calc 2 < j := by omega
        _ ≤ m*j := Nat.le_mul_of_pos_left j hm
    have hd := dvd_shift_of_mul_cong hpos.le (Finset.mem_filter.mp hs).2
    exact Nat.mem_divisors.mpr ⟨(dvd_mul_left s q).trans hd, by omega⟩
  have hDiag : Diag.card ≤ K := by
    have h := card_filter_product_le ({i} : Finset ℕ) T valid K (by simpa using hτpair i hi)
    simpa [Diag] using h
  have hFs : Fs.card ≤ K := (Finset.card_filter_le _ _).trans hτr
  have hfiber (f : ℕ) (hf : f ∈ Fs) : (fiber f).card ≤ (N/(Q₀*W)+1)*K := by
    have hWf := (Finset.mem_filter.mp hf).2.2
    have hap : (I.filter (fun j => j ≡ i [MOD q*f])).card ≤ N/(q*f)+1 := by
      refine (Finset.card_le_card (t := (Icc 1 N).filter (fun j => j % (q*f) = i % (q*f))) ?_).trans
        (WeakChen17693.card_Icc_mod_eq_le N (q*f) (i % (q*f)))
      intro j hj
      obtain ⟨hjI,hcon⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(by have := (hI j hjI).1; omega), (hI j hjI).2⟩, hcon⟩
    have hden : Q₀*W ≤ q*f := Nat.mul_le_mul hQ hWf
    have hnew : N/(q*f) ≤ N/(Q₀*W) := Nat.div_le_div_left hden (Nat.mul_pos hQ₀ hW)
    apply (card_filter_product_le _ T valid K (fun j hj => hτpair j (Finset.mem_filter.mp hj).1)).trans
    exact Nat.mul_le_mul_right K (hap.trans (Nat.add_le_add_right hnew 1))
  have hs : ((I ×ˢ T).filter (fun z => valid z.1 z.2 ∧ (i=z.1 ∨ ¬ Nat.Coprime r z.2))) ⊆
      Diag ∪ Fs.biUnion fiber := by
    intro z hz
    obtain ⟨_,hvalid,hbad⟩ := Finset.mem_filter.mp hz
    rcases hbad with he | hc
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr he.symm, (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2⟩, hvalid⟩)
    · obtain ⟨f,hf,hfg⟩ := Nat.exists_prime_and_dvd (show r.gcd z.2 ≠ 1 from hc)
      have hfr := hfg.trans (Nat.gcd_dvd_left r z.2)
      have hfs := hfg.trans (Nat.gcd_dvd_right r z.2)
      have hmif := hmi.of_dvd (Nat.mul_dvd_mul_left q hfr)
      have hmjf := hvalid.of_dvd (Nat.mul_dvd_mul_left q hfs)
      have hmco := (coprime_left_of_mul_modEq_two (Nat.mul_pos (hQ₀.trans_le hQ) hr0)
        (hQr.mul hro) hmi).of_dvd_right (Nat.mul_dvd_mul_left q hfr)
      have hjcon := Nat.ModEq.cancel_left_of_coprime hmco.symm.gcd_eq_one (hmjf.trans hmif.symm)
      have hzP := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfr,hr0.ne'⟩,
        hf,hrough f hf hfr⟩,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hzP.1,hjcon⟩,hzP.2⟩,hvalid⟩⟩
  calc
    _ ≤ (Diag ∪ Fs.biUnion fiber).card := Finset.card_le_card hs
    _ ≤ Diag.card + (Fs.biUnion fiber).card := Finset.card_union_le _ _
    _ ≤ K + ∑ f ∈ Fs, (fiber f).card := Nat.add_le_add hDiag (Finset.card_biUnion_le)
    _ ≤ K + ∑ _f ∈ Fs, (N/(Q₀*W)+1)*K := Nat.add_le_add_left (Finset.sum_le_sum hfiber) _
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      simpa [mul_assoc] using Nat.add_le_add_left (Nat.mul_le_mul_right ((N/(Q₀*W)+1)*K) hFs) K

/-- Unweighted count of the actual tuples omitted from the second Poisson sum. -/
def exceptionalCount (I Qs T : Finset ℕ) (M : ℕ) : ℕ :=
  ∑ m ∈ Icc 1 (3*M), ∑ i ∈ I, ∑ q ∈ Qs, ∑ r ∈ T,
    if (m*i) ≡ 2 [MOD q*r] then
      ((I ×ˢ T).filter (fun z => (m*z.1) ≡ 2 [MOD q*z.2] ∧
        (i=z.1 ∨ ¬ Nat.Coprime r z.2))).card
    else 0

lemma exceptionalCount_bound (I Qs T : Finset ℕ) {M N Q₀ W K : ℕ}
    (hQ₀ : 0 < Q₀) (hW : 0 < W)
    (hQs : ∀ q ∈ Qs, Q₀ ≤ q ∧ Odd q)
    (hT : ∀ r ∈ T, 0 < r ∧ Odd r ∧ r.divisors.card ≤ K ∧
      ∀ f : ℕ, Nat.Prime f → f ∣ r → W ≤ f)
    (hI : ∀ i ∈ I, 3 ≤ i ∧ i ≤ N)
    (hτ : ∀ m ∈ Icc 1 (3*M), ∀ i ∈ I, (m*i-2).divisors.card ≤ K) :
    exceptionalCount I Qs T M ≤ 3*M*I.card*K^2*(K+K*(N/(Q₀*W)+1)*K) := by
  classical
  let B := K+K*(N/(Q₀*W)+1)*K
  have hlocal (m : ℕ) (hm : m ∈ Icc 1 (3*M)) (i : ℕ) (hi : i ∈ I) :
      (∑ q ∈ Qs, ∑ r ∈ T, if (m*i) ≡ 2 [MOD q*r] then
        ((I ×ˢ T).filter (fun z => (m*z.1) ≡ 2 [MOD q*z.2] ∧
          (i=z.1 ∨ ¬ Nat.Coprime r z.2))).card else 0) ≤ K^2*B := by
    let E := m*i-2
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmi : 2 < m*i := ((show 2 < i from (hI i hi).1)).trans_le (Nat.le_mul_of_pos_left i hm1)
    have hE0 : E ≠ 0 := by dsimp [E]; omega
    have hq (q : ℕ) (hq : q ∈ Qs) :
        (∑ r ∈ T, if (m*i) ≡ 2 [MOD q*r] then
          ((I ×ˢ T).filter (fun z => (m*z.1) ≡ 2 [MOD q*z.2] ∧
            (i=z.1 ∨ ¬ Nat.Coprime r z.2))).card else 0) ≤
        ∑ r ∈ T, if q ∣ E ∧ r ∣ E then B else 0 := by
      apply Finset.sum_le_sum
      intro r hr
      by_cases hc : (m*i) ≡ 2 [MOD q*r]
      · have hdiv : q*r ∣ E := dvd_shift_of_mul_cong hmi.le hc
        have hd : q ∣ E ∧ r ∣ E := ⟨(dvd_mul_right q r).trans hdiv, (dvd_mul_left r q).trans hdiv⟩
        simp only [ite_eq_left hc, ite_eq_left hd]
        exact card_secondary_coprime_or_diag I T hQ₀ (hQs q hq).1 (hQs q hq).2
          (hT r hr).1 (hT r hr).2.1 hW hm1 hi hI (hT r hr).2.2.2 (hT r hr).2.2.1 (hτ m hm) hc
      · rw [ite_eq_right hc]
        exact Nat.zero_le _
    have hcard (U : Finset ℕ) : (U.filter (fun d => d ∣ E)).card ≤ K := by
      exact (Finset.card_le_card (t := E.divisors) (fun d hd =>
        Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,hE0⟩)).trans (hτ m hm i hi)
    calc
      _ ≤ ∑ q ∈ Qs, ∑ r ∈ T, if q ∣ E ∧ r ∣ E then B else 0 := Finset.sum_le_sum hq
      _ = ∑ q ∈ Qs, if q ∣ E then ∑ r ∈ T, if r ∣ E then B else 0 else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases hqE : q ∣ E <;> simp [hqE]
      _ = (Qs.filter (fun q => q ∣ E)).card * (T.filter (fun r => r ∣ E)).card * B := by
        rw [← Finset.sum_filter]
        simp [← Finset.sum_filter, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right B (by simpa [pow_two] using Nat.mul_le_mul (hcard Qs) (hcard T))
  unfold exceptionalCount
  calc _ ≤ ∑ _m ∈ Icc 1 (3*M), ∑ _i ∈ I, K^2*B :=
      Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun i hi => hlocal m hm i hi
    _ = _ := by simp [B, Nat.card_Icc, mul_assoc]

end
end TwinSwitch.Disp

end PartDispExceptional

section PartDispBulkException

open Finset TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

/-- Only the support of the coefficient sequence enters the exceptional count. -/
theorem smoothThree_sub_bulk3 (I T : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ)
    {B : ℝ} (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ T, ‖β t‖ ≤ B) :
    ‖smoothThree I β M Q R S - bulk3 I β (3*M) M Q R S‖ ≤
      B^2 * exceptionalCount I (qWindow Q) T M := by
  rw [exceptionalCount, ← badCountThree_eq]
  exact smoothThree_sub_bulk3_aux I T β M Q R S hT hz hB hβ

end TwinSwitch.Disp

end PartDispBulkException

section PartDispBulkErrors

open Finset TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

lemma card_I_le_two {I : Finset ℕ} {N : ℕ} (hn : 1 ≤ N) (hsub : I ⊆ Icc N (2*N)) :
    (I.card:ℝ) ≤ 2*N := by
  exact_mod_cast (card_le_card hsub).trans (show (Icc N (2*N)).card ≤ 2*N by
    rw [Nat.card_Icc]; omega)

private lemma exception_nat_ratio {N Q W : ℕ} (hq : 0 < Q) (hw : 0 < W) :
    ((2*N / (((Q+1)/2)*W) : ℕ):ℝ) ≤ 4*N/((Q:ℝ)*W) := by
  have h : Q*W ≤ 2*(((Q+1)/2)*W) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h' : (2*N / (((Q+1)/2)*W)) * (Q*W) ≤ 4*N := by
    calc
      _ ≤ (2*N / (((Q+1)/2)*W)) * (2*(((Q+1)/2)*W)) := Nat.mul_le_mul_left _ h
      _ = 2*((2*N / (((Q+1)/2)*W))*(((Q+1)/2)*W)) := by ring
      _ ≤ 2*(2*N) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h')

private lemma exception_scale {B M N Q K W A j : ℝ}
    (hm : 0 ≤ M) (hn : 0 < N) (hq : 0 < Q) (hK : 1 ≤ K) (hW : 0 < W)
    (_hA : 0 ≤ A) (ha : A ≤ 2*N) (hj : 0 ≤ j) (hj' : j ≤ 4*N/(Q*W)) :
    (K*B)^2 * (3*M*A*K^2*(K+K*(j+1)*K)) ≤
      M*N^2/Q*B^2 * (24*K^6 * (Q/N + 1/W)) := by
  have hK2 : K ≤ K^2 := by nlinarith only [hK]
  calc
    _ ≤ (K*B)^2 * (3*M*(2*N)*K^2*(K^2+K*(4*N/(Q*W)+1)*K)) := by gcongr
    _ = M*N^2/Q*B^2 * (K^6 * (12*(Q/N) + 24*(1/W))) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_assoc 24, mul_left_comm 24, mul_add 24]
      gcongr
      norm_num

theorem three_exception_le {I T : Finset ℕ} {M N Q R S W K : ℕ}
    {β : ℕ → ℂ} {B : ℝ}
    (m : BulkRange I N Q R S) (hn : 3 ≤ N) (hq : 0 < Q) (hw : 0 < W) (hK : 1 ≤ K)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hrough : ∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p)
    (hd : ∀ t ∈ bulkT R S, t.divisors.card ≤ K)
    (hτ : ∀ a ∈ Icc 1 (3*M), ∀ i ∈ I, (a*i-2).divisors.card ≤ K)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ K*B) :
    ‖smoothThree I β M Q R S - bulk3 I β (3*M) M Q R S‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q*B^2 * (24*(K:ℝ)^6 * ((Q:ℝ)/N + 1/(W:ℝ))) := by
  have hq₀ : 0 < (Q+1)/2 := by omega
  have hqs (q : ℕ) (h : q ∈ qWindow Q) : (Q+1)/2 ≤ q ∧ Odd q :=
    ⟨by have := (mem_filter.mp h).2.1; omega, (mem_filter.mp h).2.2⟩
  have hts (t : ℕ) (h : t ∈ T) : 0 < t ∧ Odd t ∧ t.divisors.card ≤ K ∧
      ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p :=
    ⟨m.ht0.trans (mem_Icc.mp (mem_filter.mp (hT h)).1).1,
      (mem_filter.mp (hT h)).2, hd _ (hT h), hrough _ h⟩
  have his (i : ℕ) (h : i ∈ I) : 3 ≤ i ∧ i ≤ 2*N :=
    ⟨hn.trans (mem_Icc.mp (m.hsub h)).1, (mem_Icc.mp (m.hsub h)).2⟩
  have hh := exceptionalCount_bound I (qWindow Q) T hq₀ hw hqs hts his hτ
  refine (smoothThree_sub_bulk3 I T β M Q R S hT hz (mul_nonneg (Nat.cast_nonneg K) hB)
    (fun t h => hβ t (hT h))).trans ?_
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (sq_nonneg _)).trans ?_
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  exact exception_scale (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hK) (by positivity) (by positivity)
    (card_I_le_two (by omega) m.hsub) (by positivity) (exception_nat_ratio hq hw)

theorem three_diagonal_le {I : Finset ℕ} {M N Q R S W K : ℕ} {β : ℕ → ℂ} {B : ℝ}
    (m : BulkRange I N Q R S) (hn : 1 ≤ N) (hq : 0 < Q) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ K*B) :
    ‖zero3full I β M Q R S - zero3bulk I β M Q R S‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q*B^2 * (384*(K:ℝ)^6 * ((Q:ℝ)/N + 1/(W:ℝ))) := by
  have hc : ((qWindow Q).card:ℝ) ≤ 3*Q := by
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc 1 (3*Q)).card ≤ 3*Q by rw [Nat.card_Icc]; omega)
  have hi := card_I_le_two hn m.hsub
  have hk : (K:ℝ)^2 ≤ (K:ℝ)^6 := pow_le_pow_right₀ (by exact_mod_cast hK) (by norm_num)
  rw [zero3_diagonal]
  refine (norm_commonMain_le β _ hq m.ht0 (mul_nonneg (Nat.cast_nonneg K) hB) hβ).trans ?_
  simp only [sum_const, nsmul_eq_mul, Complex.norm_natCast]
  calc
    _ ≤ 64*((K:ℝ)*B)^2*M/Q * (3*Q*(2*N)) := by gcongr
    _ = (M:ℝ)*(N:ℝ)^2/Q*B^2 * (384*(K:ℝ)^2 * ((Q:ℝ)/N)) := by field_simp; ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)

end TwinSwitch.Disp

end PartDispBulkErrors

end PsLibTDispBulkErrorsScope
