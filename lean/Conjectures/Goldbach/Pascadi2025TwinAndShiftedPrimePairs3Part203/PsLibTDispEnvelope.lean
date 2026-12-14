import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispSmoothPeriodic
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispS2Bad
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispBulkErrors
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispS1Final
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveBlocks
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.FinishShape
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTETwo
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

section PsLibTDispSmallScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispSmall
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispLowSW

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

def lowRect (I J : Finset ℕ) (d L : ℕ) : ℂ :=
  if hd : d = 0 then 0
  else
    letI : NeZero d := ⟨hd⟩
    ∑ m ∈ J, charRow I d m (fun f => 1 < f ∧ f ≤ L)

lemma lowRect_eq (I J : Finset ℕ) (d L : ℕ) [NeZero d] :
    lowRect I J d L = ∑ m ∈ J, charRow I d m (fun f => 1 < f ∧ f ≤ L) := by
  simp [lowRect, NeZero.ne d]

/-- Induction changes the character sum only at primes dividing the bigger modulus. -/
theorem norm_sum_induced_le {f d : ℕ} (hfd : f ∣ d) (χ : DirichletCharacter ℂ f)
    (J : Finset ℕ) (Msw : ℝ) (hJ : ((J.filter fun m => ¬ Nat.Coprime m d).card) ≤ 1)
    (hSW : ‖∑ m ∈ J, χ (m : ZMod f)‖ ≤ Msw) :
    ‖∑ m ∈ J, induced f d χ (m : ZMod d)‖ ≤ Msw + 1 := by
  have hdiff (m : ℕ) : induced f d χ (m : ZMod d) - χ (m : ZMod f) =
      if ¬ Nat.Coprime m d then -χ (m : ZMod f) else 0 := by
    unfold induced
    rw [dite_eq_left hfd]
    by_cases h : Nat.Coprime m d
    · simp [h, changeLevel_apply_nat hfd χ h]
    · rw [ite_eq_left h, MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime _ _).mp hu))]
      exact zero_sub _
  have hE : ‖(∑ m ∈ J, induced f d χ (m : ZMod d)) - (∑ m ∈ J, χ (m : ZMod f))‖ ≤ 1 := by
    rw [← sum_sub_distrib, sum_congr rfl (fun x _ => hdiff x), ← sum_filter]
    calc
      _ ≤ ∑ m ∈ J.filter (fun m => ¬ Nat.Coprime m d), ‖-χ (m : ZMod f)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ J.filter (fun m => ¬ Nat.Coprime m d), (1 : ℝ) := by
        apply sum_le_sum
        intro m _
        simpa only [norm_neg] using χ.norm_le_one (m : ZMod f)
      _ ≤ 1 := by
        simp only [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hJ
  calc
    _ = ‖(∑ m ∈ J, χ (m : ZMod f)) +
        ((∑ m ∈ J, induced f d χ (m : ZMod d)) - (∑ m ∈ J, χ (m : ZMod f)))‖ := by
      rw [add_comm, sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hSW hE)

/-- The low nonprincipal rectangle is small if its primitive character sums
on the long variable are small. -/
theorem norm_lowRect_le (I J : Finset ℕ) (d L : ℕ) [NeZero d] (Msw : ℝ)
    (hM : 0 ≤ Msw) (hJ : ((J.filter fun m => ¬ Nat.Coprime m d).card) ≤ 1)
    (hSW : ∀ f, 1 < f → f ≤ L → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ‖∑ m ∈ J, χ (m : ZMod f)‖ ≤ Msw) :
    ‖lowRect I J d L‖ ≤ ((I.card : ℝ) * (L : ℝ) ^ 2 * (Msw + 1)) / d.totient := by
  classical
  let A := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => 1 < χ.conductor ∧ χ.conductor ≤ L)
  let F (χ : DirichletCharacter ℂ d) :=
    χ ((2 : ZMod d)⁻¹) * (∑ n ∈ I, χ (n : ZMod d)) * (∑ m ∈ J, χ (m : ZMod d))
  have hex : lowRect I J d L = (1 / (d.totient : ℂ)) * ∑ χ ∈ A, F χ := by
    rw [lowRect_eq]
    unfold charRow
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr ?_ ?_
    · ext χ
      simp [A]
    · intro χ _
      unfold F
      rw [mul_sum]
      exact sum_congr rfl fun m _ => by ring
  rw [hex, norm_mul, show ‖(1 : ℂ) / d.totient‖ = 1 / (d.totient : ℝ) by simp]
  have hnorm : ∀ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ L),
      ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
        ‖F (induced f d χ)‖ ≤ (I.card : ℝ) * (Msw + 1) := by
    intro f hf χ hχ
    obtain ⟨hfd, hf1, hfL⟩ := mem_filter.mp hf
    have hchar := mem_filter.mp hχ |>.2
    have hb := norm_sum_induced_le (Nat.dvd_of_mem_divisors hfd) χ J Msw hJ (hSW f hf1 hfL χ hchar)
    have hn : ‖∑ n ∈ I, (induced f d χ) (n : ZMod d)‖ ≤ I.card := by
      calc
        _ ≤ ∑ n ∈ I, ‖(induced f d χ) (n : ZMod d)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ I, (1 : ℝ) := sum_le_sum fun n _ => (induced f d χ).norm_le_one (n : ZMod d)
        _ = (I.card : ℝ) := by simp
    unfold F
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (1 * (I.card : ℝ)) * (Msw + 1) :=
        mul_le_mul (mul_le_mul ((induced f d χ).norm_le_one _) hn (norm_nonneg _) zero_le_one)
          hb (norm_nonneg _) (by positivity)
      _ = _ := by rw [one_mul]
  have hsum : ‖∑ χ ∈ A, F χ‖ ≤ ((I.card : ℝ) * (Msw + 1)) * (L : ℝ) ^ 2 := by
    unfold A
    rw [sum_by_conductor (d := d) (fun f : ℕ => 1 < f ∧ f ≤ L) F]
    calc
      _ ≤ ∑ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ L),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖F (induced f d χ)‖ := (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ L),
          (f : ℝ) * ((I.card : ℝ) * (Msw + 1)) := by
        apply sum_le_sum
        intro f hf
        let : NeZero f := ⟨by have := (mem_filter.mp hf).2.1; omega⟩
        let S := (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive
        calc
          _ ≤ ∑ _χ ∈ S, ((I.card : ℝ) * (Msw + 1)) := sum_le_sum (hnorm f hf)
          _ = (S.card : ℝ) * ((I.card : ℝ) * (Msw + 1)) := by simp
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hcard : S.card ≤ f.totient := by
              calc
                S.card ≤ (univ : Finset (DirichletCharacter ℂ f)).card := card_filter_le _ _
                _ = f.totient := by
                  rw [card_univ, ← Nat.card_eq_fintype_card]
                  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
            exact_mod_cast hcard.trans f.totient_le
      _ ≤ ∑ f ∈ Icc 1 L, (f : ℝ) * ((I.card : ℝ) * (Msw + 1)) := by
        apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
        intro f hf
        obtain ⟨_, hf1, hfL⟩ := mem_filter.mp hf
        exact mem_Icc.mpr ⟨hf1.le, hfL⟩
      _ ≤ ∑ _f ∈ Icc 1 L, (L : ℝ) * ((I.card : ℝ) * (Msw + 1)) := by
        apply sum_le_sum
        intro f hf
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hf).2) (by positivity)
      _ = _ := by simp [Nat.card_Icc, pow_two, mul_comm, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)


theorem card_prime_nonunit_interval_le_one (a b d : ℕ) (hd : 0 < d)
    (hsize : d < (a + 1) ^ 2) :
    (((Ioc a b).filter Nat.Prime).filter (fun m => ¬ Nat.Coprime m d)).card ≤ 1 := by
  apply card_le_one.mpr
  intro m hm n hn
  obtain ⟨hmI, hmd⟩ := mem_filter.mp hm
  obtain ⟨hnI, hnd⟩ := mem_filter.mp hn
  obtain ⟨hmab, hmp⟩ := mem_filter.mp hmI
  obtain ⟨hnab, hnp⟩ := mem_filter.mp hnI
  by_contra hne
  have hmn : Nat.Coprime m n := (Nat.coprime_primes hmp hnp).mpr hne
  have hmdiv : m ∣ d := by
    by_contra h
    exact hmd (hmp.coprime_iff_not_dvd.mpr h)
  have hndiv : n ∣ d := by
    by_contra h
    exact hnd (hnp.coprime_iff_not_dvd.mpr h)
  have hprod := Nat.le_of_dvd hd (hmn.mul_dvd_of_dvd_of_dvd hmdiv hndiv)
  have hupper : (a + 1) ^ 2 ≤ m * n := by
    rw [pow_two]
    exact Nat.mul_le_mul ((mem_Ioc.mp hmab).1) ((mem_Ioc.mp hnab).1)
  exact (not_le.mpr hsize) (hupper.trans hprod)

theorem norm_lowRect_siegelWalfisz (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, ∃ Y₀ : ℕ, 0 < C ∧ 16 ≤ Y₀ ∧
      ∀ (I : Finset ℕ) (Y₁ Y₂ d L : ℕ) [NeZero d],
        Y₀ ≤ Y₁ → Y₁ ≤ Y₂ → Y₂ ≤ 2 * Y₁ →
        d < (Y₁ + 1) ^ 2 → (L : ℝ) ≤ (Real.log (Y₂ : ℝ)) ^ B →
        ‖lowRect I ((Ioc Y₁ Y₂).filter Nat.Prime) d L‖ ≤
          ((I.card : ℝ) * (L : ℝ) ^ 2 * (C * (Y₂ : ℝ) / (Real.log (Y₂ : ℝ)) ^ A + 1)) /
            d.totient := by
  obtain ⟨C, Y₀, hC, hY₀, hSW⟩ := SwitchSqrt.prime_char_sum_sw A B hA hB
  refine ⟨C, Y₀, hC, hY₀, ?_⟩
  intro I Y₁ Y₂ d L _ hy₁ hyle hy₂ hsize hL
  have hlog : 0 ≤ Real.log (Y₂ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y₂ by omega))
  apply norm_lowRect_le _ _ _ _ _ (by positivity)
    (card_prime_nonunit_interval_le_one Y₁ Y₂ d (NeZero.pos d) hsize)
  intro f hf hfL χ hχ
  let : NeZero f := ⟨by omega⟩
  exact hSW Y₁ Y₂ f χ hy₁ hyle hy₂ hf
    ((by exact_mod_cast hfL : (f : ℝ) ≤ L).trans hL) hχ

/-- Summing low-conductor corrections against uniformly bounded weights only
costs the totient harmonic bound. -/
theorem norm_lowRect_weighted_le (I J D : Finset ℕ) (w : ℕ → ℂ) (B L : ℕ)
    (W Msw : ℝ) (hB : 1 ≤ B) (hW0 : 0 ≤ W) (hM : 0 ≤ Msw)
    (hD : D ⊆ Icc 1 B) (hW : ∀ d ∈ D, ‖w d‖ ≤ W)
    (hJ : ∀ d ∈ D, ((J.filter fun m => ¬ Nat.Coprime m d).card) ≤ 1)
    (hSW : ∀ f, 1 < f → f ≤ L → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ‖∑ m ∈ J, χ (m : ZMod f)‖ ≤ Msw) :
    ‖∑ d ∈ D, w d * lowRect I J d L‖ ≤
      W * (I.card : ℝ) * (L : ℝ) ^ 2 * (Msw + 1) *
        ((2 * Real.log (B : ℝ) + 1) * (Real.log (B : ℝ) + 1)) := by
  let C := (I.card : ℝ) * (L : ℝ) ^ 2 * (Msw + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hpt (d : ℕ) (hd : d ∈ D) : ‖w d * lowRect I J d L‖ ≤ (W * C) * ((1 : ℝ) / d.totient) := by
    let : NeZero d := ⟨by have := (mem_Icc.mp (hD hd)).1; omega⟩
    rw [norm_mul]
    have hlow := norm_lowRect_le I J d L Msw hM (hJ d hd) hSW
    exact (mul_le_mul (hW d hd) hlow (norm_nonneg _) hW0).trans_eq (by unfold C; ring)
  calc
    _ ≤ ∑ d ∈ D, (W * C) * ((1 : ℝ) / d.totient) :=
      (norm_sum_le _ _).trans (sum_le_sum hpt)
    _ = W * C * (∑ d ∈ D, (1 : ℝ) / d.totient) := by rw [mul_sum]
    _ ≤ W * C * (∑ d ∈ Icc 1 B, (1 : ℝ) / d.totient) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hD (by intros; positivity))
        (mul_nonneg hW0 hC)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (SwitchSqrt.sum_inv_totient_Icc_le B hB)
      (mul_nonneg hW0 hC)).trans_eq (by unfold C; ring)

end

end TwinSwitch.Disp

end PartDispLowSW

section PartDispSmall

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

def highRect (I J : Finset ℕ) (d L : ℕ) : ℂ :=
  (discPrimeRect I J d : ℂ) - lowRect I J d L

lemma highRect_eq (I J : Finset ℕ) (d L : ℕ) [NeZero d] (hd : Odd d) (hL : 1 ≤ L) :
    highRect I J d L = ∑ m ∈ J, charRow I d m (fun f => L < f) := by
  rw [highRect, discPrimeRect_eq_char I J hd, lowRect_eq, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  unfold charRow
  rw [← mul_sub]
  congr 1
  simp only [sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro χ _
  by_cases hc : χ.conductor ≤ L
  · have hc' : ¬ L < χ.conductor := not_lt.mpr hc
    by_cases hχ : 1 < χ.conductor <;> simp [hc, hc', hχ]
  · have hc' : L < χ.conductor := lt_of_not_ge hc
    have hχ : 1 < χ.conductor := hL.trans_lt hc'
    simp [hc, hc', hχ]

def primitiveBilinear (I J : Finset ℕ) (f : ℕ) : ℝ :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
    ‖∑ n ∈ I, χ (n : ZMod f)‖ * ‖∑ m ∈ J, χ (m : ZMod f)‖

lemma primitiveBilinear_nonneg (I J : Finset ℕ) (f : ℕ) :
    0 ≤ primitiveBilinear I J f := by
  unfold primitiveBilinear
  exact sum_nonneg fun _ _ => by positivity

theorem norm_highRect_le (I J : Finset ℕ) (d L : ℕ) [NeZero d]
    (hd : Odd d) (hL : 1 ≤ L)
    (hI : ∀ n ∈ I, Nat.Coprime n d) (hJ : ∀ m ∈ J, Nat.Coprime m d) :
    ‖highRect I J d L‖ ≤ (1 / (d.totient : ℝ)) *
      ∑ f ∈ d.divisors.filter (fun f => L < f), primitiveBilinear I J f := by
  rw [highRect_eq I J d L hd hL]
  let S := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => L < χ.conductor)
  let F (χ : DirichletCharacter ℂ d) := χ ((2 : ZMod d)⁻¹) *
    (∑ n ∈ I, χ (n : ZMod d)) * (∑ m ∈ J, χ (m : ZMod d))
  have hex : (∑ m ∈ J, charRow I d m (fun f => L < f)) =
      (1 / (d.totient : ℂ)) * ∑ χ ∈ S, F χ := by
    unfold charRow
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr ?_ ?_
    · ext χ
      simp [S]
    · intro χ _
      unfold F
      rw [mul_sum]
      exact sum_congr rfl fun m _ => by ring
  rw [hex, norm_mul, show ‖(1 : ℂ) / d.totient‖ = 1 / (d.totient : ℝ) by simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold S
  rw [sum_by_conductor (d := d) (L < ·) F]
  refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
  unfold primitiveBilinear
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  let ψ := induced f d χ
  have hfd := Nat.dvd_of_mem_divisors (mem_filter.mp hf).1
  have hψ (a : ℕ) (ha : Nat.Coprime a d) : ψ (a : ZMod d) = χ (a : ZMod f) := by
    dsimp [ψ, induced]
    rw [dite_eq_left hfd]
    exact changeLevel_apply_nat hfd χ ha
  have hi : ∑ n ∈ I, ψ (n : ZMod d) = ∑ n ∈ I, χ (n : ZMod f) :=
    sum_congr rfl fun n hn => hψ n (hI n hn)
  have hj : ∑ m ∈ J, ψ (m : ZMod d) = ∑ m ∈ J, χ (m : ZMod f) :=
    sum_congr rfl fun m hm => hψ m (hJ m hm)
  change ‖ψ ((2 : ZMod d)⁻¹) * (∑ n ∈ I, ψ (n : ZMod d)) * (∑ m ∈ J, ψ (m : ZMod d))‖ ≤ _
  rw [norm_mul, norm_mul, hi, hj]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (norm_nonneg _)).trans_eq (one_mul _))
    (norm_nonneg _)

def conductorWeight (T : Finset ℕ) (w : ℕ → ℂ) (f : ℕ) : ℝ :=
  ∑ d ∈ T.filter (fun d => f ∣ d), ‖w d‖ / (d.totient : ℝ)

lemma conductorWeight_nonneg (T : Finset ℕ) (w : ℕ → ℂ) (f : ℕ) :
    0 ≤ conductorWeight T w f := by
  unfold conductorWeight
  exact sum_nonneg fun _ _ => by positivity

theorem norm_weighted_highRect_le (I J T : Finset ℕ) (w : ℕ → ℂ) (D L : ℕ) (hL : 1 ≤ L)
    (hT : T ⊆ (Icc 1 D).filter Odd)
    (hI : ∀ d ∈ T, ∀ n ∈ I, Nat.Coprime n d)
    (hJ : ∀ d ∈ T, ∀ m ∈ J, Nat.Coprime m d) :
    ‖∑ d ∈ T, w d * highRect I J d L‖ ≤
      ∑ f ∈ Ioc L D, conductorWeight T w f * primitiveBilinear I J f := by
  have hd (d : ℕ) (hdT : d ∈ T) : ‖w d * highRect I J d L‖ ≤
      (‖w d‖ / d.totient) *
        ∑ f ∈ Ioc L D, if f ∣ d then primitiveBilinear I J f else 0 := by
    obtain ⟨hdI, hodd⟩ := mem_filter.mp (hT hdT)
    obtain ⟨hd1, hdD⟩ := mem_Icc.mp hdI
    let : NeZero d := ⟨by omega⟩
    have hs : (Ioc L D).filter (fun f => f ∣ d) = d.divisors.filter (fun f => L < f) := by
      ext f
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hfL, _⟩, hfd⟩
        exact ⟨⟨hfd, by omega⟩, hfL⟩
      · rintro ⟨⟨hfd, _⟩, hfL⟩
        exact ⟨⟨hfL, (Nat.le_of_dvd hd1 hfd).trans hdD⟩, hfd⟩
    rw [← sum_filter, hs, norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_highRect_le I J d L hodd hL
      (hI d hdT) (hJ d hdT)) (norm_nonneg _)).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ((sum_le_sum hd).trans_eq ?_)
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [← sum_filter, conductorWeight, sum_mul]

/-- The character bilinear sum on two arbitrary subcollections of intervals. -/
theorem primitiveBilinear_large_sieve (I J : Finset ℕ) (a b c d F : ℕ)
    (hab : a ≤ b) (hcd : c ≤ d) (hI : I ⊆ Ioc a b) (hJ : J ⊆ Ioc c d) :
    ∑ f ∈ Icc 1 F, primitiveBilinear I J f ≤
      Real.sqrt ((Real.pi * ↑(b - a) + (F : ℝ) ^ 2) * I.card) *
        Real.sqrt ((Real.pi * ↑(d - c) + (F : ℝ) ^ 2) * J.card) := by
  let idx : Finset (Σ f : ℕ, DirichletCharacter ℂ f) :=
    (Icc 1 F).sigma (fun f => univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive))
  let u (x : Σ f : ℕ, DirichletCharacter ℂ f) :=
    ‖∑ n ∈ I, x.2 (n : ZMod x.1)‖
  let v (x : Σ f : ℕ, DirichletCharacter ℂ f) :=
    ‖∑ n ∈ J, x.2 (n : ZMod x.1)‖
  have hs : (∑ f ∈ Icc 1 F, primitiveBilinear I J f) = ∑ x ∈ idx, u x * v x := by
    rw [sum_sigma]
    rfl
  have hL (S : Finset ℕ) (x y : ℕ) (hxy : x ≤ y) (hS : S ⊆ Ioc x y) :
      (∑ j ∈ idx, ‖∑ n ∈ S, j.2 (n : ZMod j.1)‖ ^ 2) ≤
        (Real.pi * ↑(y - x) + (F : ℝ) ^ 2) * S.card := by
    let coeff (n : ℕ) : ℂ := if n ∈ S then 1 else 0
    have hin (f : ℕ) (χ : DirichletCharacter ℂ f) :
        (∑ n ∈ S, χ (n : ZMod f)) = ∑ n ∈ Ioc x y, coeff n * χ (n : ZMod f) := by
      calc
        _ = ∑ n ∈ (Ioc x y).filter (fun n => n ∈ S), χ (n : ZMod f) := by
          rw [filter_mem_eq_inter, inter_eq_right.mpr hS]
        _ = _ := by
          rw [sum_filter]
          apply sum_congr rfl
          intro n _
          by_cases hn : n ∈ S <;> simp [coeff, hn]
    have hcoeff : ∑ n ∈ Ioc x y, ‖coeff n‖ ^ 2 = (S.card : ℝ) := by
      calc
        _ = ∑ n ∈ Ioc x y, if n ∈ S then (1 : ℝ) else 0 := by
          apply sum_congr rfl
          intro n _
          by_cases hn : n ∈ S <;> simp [coeff, hn]
        _ = ∑ _n ∈ S, (1 : ℝ) := by rw [← sum_filter, Finset.filter_mem_eq_inter, inter_eq_right.mpr hS]
        _ = (S.card : ℝ) := by simp
    have h := SwitchSqrt.mult_large_sieve_Ioc F x y hxy coeff
    rw [hcoeff] at h
    rw [sum_sigma]
    simp_rw [hin, sum_filter]
    exact h
  rw [hs]
  have hCS : ∑ j ∈ idx, u j * v j ≤ Real.sqrt (∑ j ∈ idx, u j ^ 2) *
      Real.sqrt (∑ j ∈ idx, v j ^ 2) := by
    rw [← Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _))]
    exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq idx u v)
  exact hCS.trans (mul_le_mul
    (Real.sqrt_le_sqrt (hL I a b hab hI)) (Real.sqrt_le_sqrt (hL J c d hcd hJ))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))


/-- Small-modulus branch with arbitrary modulus weights, expressed through their
mass on multiples of a primitive conductor. -/
theorem norm_weighted_highRect_dyadic_le
    (I J T : Finset ℕ) (w : ℕ → ℂ) (D L a b c d : ℕ) (U : ℕ → ℝ)
    (hL : 1 ≤ L) (hLD : L ≤ D)
    (hT : T ⊆ (Icc 1 D).filter Odd)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hI : I ⊆ Ioc a b) (hJ : J ⊆ Ioc c d)
    (hIunit : ∀ e ∈ T, ∀ n ∈ I, Nat.Coprime n e)
    (hJunit : ∀ e ∈ T, ∀ m ∈ J, Nat.Coprime m e)
    (hU : ∀ j, 0 ≤ U j)
    (hbound : ∀ j ∈ range (Nat.log 2 D + 1), ∀ f ∈ Ioc (2 ^ j * L) (2 * (2 ^ j * L)),
      conductorWeight T w f ≤ U j) :
    ‖∑ e ∈ T, w e * highRect I J e L‖ ≤
      ∑ j ∈ range (Nat.log 2 D + 1), U j *
        (Real.sqrt ((Real.pi * ↑(b - a) + ((2 * (2 ^ j * L) : ℕ) : ℝ) ^ 2) * I.card) *
          Real.sqrt ((Real.pi * ↑(d - c) + ((2 * (2 ^ j * L) : ℕ) : ℝ) ^ 2) * J.card)) := by
  let g (f : ℕ) := conductorWeight T w f * primitiveBilinear I J f
  have hg (f : ℕ) : 0 ≤ g f :=
    mul_nonneg (conductorWeight_nonneg T w f) (primitiveBilinear_nonneg I J f)
  apply (norm_weighted_highRect_le I J T w D L hL hT hIunit hJunit).trans
  apply (SwitchSqrt.sum_Ioc_le_dyadic L D hL hLD g hg).trans
  apply sum_le_sum
  intro j hj
  let F := 2 * (2 ^ j * L)
  have hsub : Ioc (2 ^ j * L) F ⊆ Icc 1 F := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_Ioc.mp hf
    exact mem_Icc.mpr ⟨by omega, hf2⟩
  calc
    _ ≤ ∑ f ∈ Ioc (2 ^ j * L) F, U j * primitiveBilinear I J f :=
      sum_le_sum fun f hf => mul_le_mul_of_nonneg_right (hbound j hj f hf) (primitiveBilinear_nonneg I J f)
    _ ≤ ∑ f ∈ Icc 1 F, U j * primitiveBilinear I J f :=
      sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => mul_nonneg (hU _) (primitiveBilinear_nonneg I J f))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (primitiveBilinear_large_sieve I J a b c d F hab hcd hI hJ) (hU j)

/-- Divisor-bounded modulus weights can be estimated by a submultiplicative
envelope and its harmonic sum. -/
theorem conductorWeight_le_submultiplicative (T : Finset ℕ) (w : ℕ → ℂ)
    (D f : ℕ) (ρ : ℕ → ℝ) (hf : 0 < f)
    (hT : T ⊆ Icc 1 D) (hρ : ∀ n, 0 ≤ ρ n)
    (hsub : ∀ a b, ρ (a * b) ≤ ρ a * ρ b)
    (hw : ∀ d ∈ T, ‖w d‖ ≤ ρ d) :
    conductorWeight T w f ≤ (ρ f / (f.totient : ℝ)) * ∑ m ∈ Icc 1 D, ρ m / (m.totient : ℝ) := by
  unfold conductorWeight
  calc
    _ ≤ ∑ d ∈ T.filter (fun d => f ∣ d), ρ d / (d.totient : ℝ) := by
      apply sum_le_sum
      intro d hd
      exact div_le_div_of_nonneg_right (hw d (mem_filter.mp hd).1) (Nat.cast_nonneg _)
    _ ≤ ∑ d ∈ (Icc 1 D).filter (fun d => f ∣ d), ρ d / (d.totient : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_filter.mpr ⟨hT (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
      · intro d _ _
        exact div_nonneg (hρ _) (Nat.cast_nonneg _)
    _ = ∑ m ∈ Icc 1 (D / f), ρ (f * m) / ((f * m).totient : ℝ) := by
      symm
      refine sum_bij (fun m _ => f * m) ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hm1, hmD⟩ := mem_Icc.mp hm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hf hm1,
          by simpa [mul_comm] using (Nat.le_div_iff_mul_le hf).mp hmD⟩, dvd_mul_right f m⟩
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hf hab
      · intro d hd
        obtain ⟨hdI, ⟨m, rfl⟩⟩ := mem_filter.mp hd
        obtain ⟨hd1, hdD⟩ := mem_Icc.mp hdI
        have hm1 : 1 ≤ m := by
          by_contra hm
          have : m = 0 := by omega
          simp [this] at hd1
        have hmD : m ≤ D / f := (Nat.le_div_iff_mul_le hf).mpr (by simpa [mul_comm] using hdD)
        exact ⟨m, mem_Icc.mpr ⟨hm1, hmD⟩, rfl⟩
      · intros; rfl
    _ ≤ ∑ m ∈ Icc 1 (D / f), (ρ f / (f.totient : ℝ)) * (ρ m / (m.totient : ℝ)) := by
      apply sum_le_sum
      intro m hm
      have hm0 := (mem_Icc.mp hm).1
      have hφf : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr hf
      have hφm : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm0
      have hs : (f.totient : ℝ) * m.totient ≤ (f * m).totient := by
        exact_mod_cast Nat.totient_super_multiplicative f m
      rw [div_mul_div_comm]
      exact (div_le_div_of_nonneg_right (hsub f m) (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (hρ _) (hρ _)) (mul_pos hφf hφm) hs)
    _ ≤ ∑ m ∈ Icc 1 D, (ρ f / (f.totient : ℝ)) * (ρ m / (m.totient : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨hm1, hmD⟩ := mem_Icc.mp hm
        exact mem_Icc.mpr ⟨hm1, hmD.trans (Nat.div_le_self _ _)⟩
      · intro m _ _
        exact mul_nonneg (div_nonneg (hρ _) (Nat.cast_nonneg _)) (div_nonneg (hρ _) (Nat.cast_nonneg _))
    _ = _ := by rw [mul_sum]


/-- Uniformly bounded modulus weights give the usual inverse-conductor envelope. -/
theorem conductorWeight_le_uniform (T : Finset ℕ) (w : ℕ → ℂ) (D f : ℕ) (W : ℝ)
    (hD : 1 ≤ D) (hf : 0 < f) (hT : T ⊆ Icc 1 D)
    (hW : 0 ≤ W) (hw : ∀ d ∈ T, ‖w d‖ ≤ W) :
    conductorWeight T w f ≤
      W * ((2 * Real.log (D : ℝ) + 1) ^ 2 * (Real.log (D : ℝ) + 1)) / f := by
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  let ρ (_ : ℕ) : ℝ := 1
  let u (d : ℕ) : ℂ := (w d) / (W : ℂ)
  by_cases hWzero : W = 0
  · subst W
    have ht : ∀ d ∈ T, w d = 0 := by
      intro d hd
      exact norm_le_zero_iff.mp (hw d hd)
    unfold conductorWeight
    simp [show (∑ d ∈ T.filter (fun d => f ∣ d), ‖w d‖ / (d.totient : ℝ)) = 0 from
      sum_eq_zero fun d hd => by simp [ht d (mem_filter.mp hd).1]]
  have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hWzero)
  have huc (d : ℕ) (hd : d ∈ T) : ‖u d‖ ≤ ρ d := by
    unfold u ρ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hW, div_le_one hWpos]
    exact hw _ hd
  have hu := conductorWeight_le_submultiplicative T u D f ρ hf hT
    (fun _ => zero_le_one) (fun _ _ => by unfold ρ; norm_num) huc
  have hweight : conductorWeight T w f = W * conductorWeight T u f := by
    unfold conductorWeight
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    unfold u
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hW]
    field_simp
  rw [hweight]
  by_cases hfd : f ≤ D
  · have hφf : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr hf
    have hfR : (0 : ℝ) < f := by exact_mod_cast hf
    have hphi := SwitchSqrt.div_totient_le_two_log_add_one f hf
    have hφf' : (f : ℝ) / f.totient ≤ 2 * Real.log (D : ℝ) + 1 := by
      refine hphi.trans ?_
      linarith [Real.log_le_log hfR (by exact_mod_cast hfd : (f : ℝ) ≤ D)]
    have hinv : (1 : ℝ) / f.totient ≤ (2 * Real.log (D : ℝ) + 1) / f := by
      rw [div_le_div_iff₀ hφf hfR]
      simpa only [one_mul] using (div_le_iff₀ hφf).mp hφf'
    refine (mul_le_mul_of_nonneg_left hu hW).trans ?_
    unfold ρ
    have hh := SwitchSqrt.sum_inv_totient_Icc_le D hD
    calc
      _ ≤ W * ((2 * Real.log (D : ℝ) + 1) / f *
          ((2 * Real.log (D : ℝ) + 1) * (Real.log (D : ℝ) + 1))) := by
        gcongr
      _ = _ := by ring
  · have hEmpty : T.filter (fun d => f ∣ d) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hdT, hdiv⟩ := mem_filter.mp hd
      exact hfd ((Nat.le_of_dvd (mem_Icc.mp (hT hdT)).1 hdiv).trans (mem_Icc.mp (hT hdT)).2)
    rw [conductorWeight, hEmpty, sum_empty, mul_zero]
    positivity

end

end TwinSwitch.Disp

end PartDispSmall

end PsLibTDispSmallScope

section PsLibTDispAssemblyScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispAssembly
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

/-- Complex sesquilinear form with the two smooth majorants used in Cauchy–Schwarz. -/
def smoothPair (Q M : ℕ) (F G : ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m : ℝ)/M) * (F q m * conj (G q m))

lemma re_smoothPair (Q M : ℕ) (F G : ℕ → ℕ → ℂ) :
    (smoothPair Q M F G).re = ∑ q ∈ ETwo.qWindow Q, bumpFun ((q : ℝ)/Q) *
      ∑ m ∈ Icc 1 (3*M), bumpFun ((m : ℝ)/M) * (F q m * conj (G q m)).re := by
  simp [smoothPair, bumpC, Complex.mul_re, Complex.re_sum]

lemma re_smoothPair_swap (Q M : ℕ) (F G : ℕ → ℕ → ℂ) :
    (smoothPair Q M F G).re = (smoothPair Q M G F).re := by
  rw [re_smoothPair, re_smoothPair]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma re_smoothPair_sq (Q M : ℕ) (F : ℕ → ℕ → ℂ) :
    (smoothPair Q M F F).re = ∑ q ∈ ETwo.qWindow Q, bumpFun ((q : ℝ)/Q) *
      ∑ m ∈ Icc 1 (3*M), bumpFun ((m : ℝ)/M) * ‖F q m‖^2 := by
  simp only [re_smoothPair, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma re_smoothPair_sub_sq (Q M : ℕ) (F G : ℕ → ℕ → ℂ) :
    (∑ q ∈ ETwo.qWindow Q, bumpFun ((q : ℝ)/Q) *
      ∑ m ∈ Icc 1 (3*M), bumpFun ((m : ℝ)/M) * ‖F q m-G q m‖^2) =
      (smoothPair Q M G G - 2*smoothPair Q M F G + smoothPair Q M F F).re := by
  have hh := norm_sub_sq_sum (ETwo.qWindow Q) (Icc 1 (3*M))
    (fun q m => bumpFun ((q : ℝ)/Q) * bumpFun ((m : ℝ)/M)) F G
  have htwo (z : ℂ) : (2*z).re = 2*z.re := by simp [Complex.mul_re]
  simp only [Complex.add_re, Complex.sub_re, htwo, re_smoothPair_sq, re_smoothPair]
  simpa only [Finset.mul_sum, mul_assoc] using hh

/-- Difference from a common complex main term controls the real dispersion expression. -/
lemma re_linear_le_errors (S₁ S₂ S₃ Z₁ Z₂ Z₃ : ℂ) :
    (S₁ - 2*S₂ + S₃).re ≤ ‖Z₁ - 2*Z₂ + Z₃‖ + ‖S₁-Z₁‖ + 2*‖S₂-Z₂‖ + ‖S₃-Z₃‖ := by
  calc _ ≤ ‖S₁-2*S₂+S₃‖ := Complex.re_le_norm _
    _ = ‖(Z₁-2*Z₂+Z₃) + (S₁-Z₁) + (-(2*(S₂-Z₂))) + (S₃-Z₃)‖ := by congr 1; ring
    _ ≤ _ := by
      have h₁ := norm_add_le (Z₁-2*Z₂+Z₃) (S₁-Z₁)
      have h₂ := norm_add_le ((Z₁-2*Z₂+Z₃)+(S₁-Z₁)) (-(2*(S₂-Z₂)))
      have h₃ := norm_add_le ((Z₁-2*Z₂+Z₃)+(S₁-Z₁)+(-(2*(S₂-Z₂)))) (S₃-Z₃)
      have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
      simp only [norm_neg, norm_mul, hn] at h₂ h₃ ⊢
      linarith

/-- One odd dyadic block of the high-conductor discrepancy. -/
def highBlock (I J T : Finset ℕ) (α β : ℕ → ℂ) (Q L : ℕ) : ℂ :=
  ∑ q ∈ (Icc Q (2*Q)).filter Odd, α q * ∑ t ∈ T, β t * highRect I J (q*t) L

lemma highBlock_cs (I J T : Finset ℕ) (α β : ℕ → ℂ) {Q M L : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hL : 1 ≤ L)
    (hT : ∀ t ∈ T, 0 < t ∧ Odd t) (hJ : J ⊆ Icc M (2*M)) :
    let F := fun q m => ∑ t ∈ T, β t * countRow I (q*t) m
    let G := fun q m => ∑ t ∈ T, β t * dispLow I L (q*t) m
    ‖highBlock I J T α β Q L‖^2 ≤
      (2*(M : ℝ)*(∑ q ∈ (Icc Q (2*Q)).filter Odd, ‖α q‖^2)) *
        (smoothPair Q M G G - 2*smoothPair Q M F G + smoothPair Q M F F).re := by
  classical
  intro F G
  let Qs := (Icc Q (2*Q)).filter Odd
  have hQsub : Qs ⊆ ETwo.qWindow Q := by
    intro q hq
    obtain ⟨hqi,hqo⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp hqi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega,hqo⟩
  have hJsub : J ⊆ Icc 1 (3*M) := by
    intro m hm
    have hx := Finset.mem_Icc.mp (hJ hm)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hQone (q : ℕ) (hq : q ∈ Qs) : 1 ≤ bumpFun ((q : ℝ)/Q) := by
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have h1 : (1 : ℝ) ≤ (q : ℝ)/Q := (le_div_iff₀ (by positivity : 0 < (Q : ℝ))).mpr
      (by rw [one_mul]; exact_mod_cast hq₁)
    have h2 : (q : ℝ)/Q ≤ 2 := (div_le_iff₀ (by positivity : 0 < (Q : ℝ))).mpr (by exact_mod_cast hq₂)
    rw [bumpFun_eq_one h1 h2]
  have hJone (m : ℕ) (hm : m ∈ J) : 1 ≤ bumpFun ((m : ℝ)/M) := by
    obtain ⟨hm₁,hm₂⟩ := Finset.mem_Icc.mp (hJ hm)
    have h1 : (1 : ℝ) ≤ (m : ℝ)/M := (le_div_iff₀ (by positivity : 0 < (M : ℝ))).mpr
      (by rw [one_mul]; exact_mod_cast hm₁)
    have h2 : (m : ℝ)/M ≤ 2 := (div_le_iff₀ (by positivity : 0 < (M : ℝ))).mpr (by exact_mod_cast hm₂)
    rw [bumpFun_eq_one h1 h2]
  have hreorder : highBlock I J T α β Q L = ∑ q ∈ Qs, α q * ∑ m ∈ J, (F q m-G q m) := by
    unfold highBlock
    apply Finset.sum_congr rfl
    intro q hq
    congr 1
    have hqpos : 0 < q := hQ.trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hqOdd := (Finset.mem_filter.mp hq).2
    simp only [F, G, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← Finset.mul_sum]
    have hdt0 := Nat.mul_pos hqpos (hT t ht).1
    let : NeZero (q*t) := ⟨hdt0.ne'⟩
    rw [highRect_eq I J _ _ (hqOdd.mul (hT t ht).2) hL]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [dispLow_eq, ← highRow, highRow_eq_charRow I (hqOdd.mul (hT t ht).2)]
  rw [hreorder]
  have hh := weighted_rectangle_sq_le Qs J (ETwo.qWindow Q) (Icc 1 (3*M)) hQsub hJsub
    α (fun q m => F q m-G q m) (fun q => bumpFun ((q : ℝ)/Q)) (fun m => bumpFun ((m : ℝ)/M))
    (fun _ _ => bumpFun_nonneg _) (fun _ _ => bumpFun_nonneg _) hQone hJone
  refine hh.trans ?_
  rw [re_smoothPair_sub_sq Q M F G]
  apply mul_le_mul_of_nonneg_right
  · have hjc : (J.card : ℝ) ≤ 2*M := by
      exact_mod_cast ((Finset.card_le_card hJ).trans (by simp [Nat.card_Icc]; omega : (Icc M (2*M)).card ≤ 2*M))
    exact mul_le_mul_of_nonneg_right hjc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [← re_smoothPair_sub_sq Q M F G]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (bumpFun_nonneg _)
      (Finset.sum_nonneg fun m _ => mul_nonneg (bumpFun_nonneg _) (sq_nonneg _))

end
end TwinSwitch.Disp

end PsLibTDispAssemblyScope

section PsLibTDispLowAssembleScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispLowAssemble
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Filter Finset Dyadic2k.RI
open scoped Classical

namespace TwinSwitch.Disp

private theorem divisors_card_mono {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    m.divisors.card ≤ n.divisors.card :=
  card_le_card (Nat.divisors_subset_of_dvd hn h)

private theorem norm_three_divisor_majorant (X D₁ D₂ D₃ B : ℕ)
    (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ) (f : ℕ → ℂ) (E : ℝ)
    (hX : 1 ≤ X) (hD : D₁*D₂*D₃ ≤ X) (hE : 0 ≤ E)
    (ha : ∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B)
    (hb : ∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B)
    (hf : ∀ d ∈ Icc 1 X, ‖f d‖ ≤ E/(d.totient : ℝ)) :
    ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      a u * b v w * f (u*v*w)‖ ≤
      E * (2 * (1 + Real.log (X : ℝ))^(2^(2*B+2)+1 : ℕ)) := by
  let T := oddModuli D₁ ×ˢ (oddModuli D₂ ×ˢ oddModuli D₃)
  let prod (p : ℕ × ℕ × ℕ) := p.1*p.2.1*p.2.2
  have hmap (p : ℕ × ℕ × ℕ) (hp : p ∈ T) : prod p ∈ Icc 1 X := by
    obtain ⟨hu, hvw⟩ := mem_product.mp hp
    obtain ⟨hv, hw⟩ := mem_product.mp hvw
    have hu' := mem_Icc.mp (mem_filter.mp hu).1
    have hv' := mem_Icc.mp (mem_filter.mp hv).1
    have hw' := mem_Icc.mp (mem_filter.mp hw).1
    exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hu'.1 hv'.1) hw'.1,
      (Nat.mul_le_mul (Nat.mul_le_mul hu'.2 hv'.2) hw'.2).trans hD⟩
  have hcard (d : ℕ) (hd : d ∈ Icc 1 X) :
      (T.filter (fun p => prod p = d)).card ≤ d.divisors.card^2 := by
    have hd0 := Nat.ne_of_gt (mem_Icc.mp hd).1
    rw [pow_two, ← card_product]
    apply card_le_card_of_injOn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1))
    · intro p hp
      have h := (mem_filter.mp hp).2
      change (p.1,p.2.1) ∈ d.divisors ×ˢ d.divisors
      simp only [mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨p.2.1*p.2.2, by rw [← h]; simp [prod, mul_assoc]⟩, hd0⟩,
        ⟨⟨p.1*p.2.2, by rw [← h]; simp [prod, mul_left_comm, mul_assoc]⟩, hd0⟩⟩
    · rintro ⟨u,v,w⟩ hp ⟨u',v',w'⟩ hp' h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have he : u*v*w = u*v*w' :=
        (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      have hpos : 0 < u*v := by
        have hdp : 0 < u*v*w := (mem_Icc.mp (hmap (u,v,w) (mem_filter.mp hp).1)).1
        exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hdp)
      have hw := Nat.eq_of_mul_eq_mul_left hpos he
      rw [hw]
  have hpt (p : ℕ × ℕ × ℕ) (hp : p ∈ T) :
      ‖a p.1 * b p.2.1 p.2.2 * f (prod p)‖ ≤
        E * ((prod p).divisors.card : ℝ)^(2*B)/(prod p).totient := by
    have hd := hmap p hp
    have hd0 := Nat.ne_of_gt (mem_Icc.mp hd).1
    have hu : p.1 ∣ prod p := ⟨p.2.1*p.2.2, by simp [prod, mul_assoc]⟩
    have hvw : p.2.1*p.2.2 ∣ prod p := ⟨p.1, by dsimp [prod]; ring⟩
    have ha' : ‖a p.1‖ ≤ ((prod p).divisors.card : ℝ)^B :=
      (ha _).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast divisors_card_mono hd0 hu) _)
    have hb' : ‖b p.2.1 p.2.2‖ ≤ ((prod p).divisors.card : ℝ)^B :=
      (hb _ _).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast divisors_card_mono hd0 hvw) _)
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ((prod p).divisors.card : ℝ)^B * ((prod p).divisors.card : ℝ)^B *
          (E/(prod p).totient) := by gcongr; exact hf _ hd
      _ = _ := by rw [two_mul, pow_add]; ring
  have hprod :
      (∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
        a u * b v w * f (u*v*w)) = ∑ p ∈ T, a p.1*b p.2.1 p.2.2*f (prod p) := by
    simp only [T, prod, sum_product]
  rw [hprod]
  calc
    _ ≤ ∑ p ∈ T, E * ((prod p).divisors.card : ℝ)^(2*B)/(prod p).totient :=
      (norm_sum_le _ _).trans (sum_le_sum hpt)
    _ = ∑ d ∈ Icc 1 X, ∑ _p ∈ T.filter (fun p => prod p = d),
        E*(d.divisors.card : ℝ)^(2*B)/d.totient := by
      rw [← sum_fiberwise_of_maps_to hmap]
      exact sum_congr rfl fun d _ => sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ ∑ d ∈ Icc 1 X, E*((d.divisors.card : ℝ)^(2*B+2)/d.totient) := by
      apply sum_le_sum
      intro d hd
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((d.divisors.card : ℝ)^2) * (E*(d.divisors.card : ℝ)^(2*B)/d.totient) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard d hd) (by positivity)
        _ = _ := by rw [pow_add]; ring
    _ = E * (∑ d ∈ Icc 1 X, (d.divisors.card : ℝ)^(2*B+2)/d.totient) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ExceptionalModuli.sum_divisors_pow_div_totient_le _ _ hX) hE

private lemma long_ge_sqrt {X N U : ℕ} (hX : 1 ≤ X)
    (hh : 6 ≤ (X : ℝ)^(1/100 : ℝ))
    (hN : (N : ℝ) ≤ 2*(X : ℝ)^(49/100 : ℝ)) (hprod : X ≤ 3*(N*U)) :
    (X : ℝ)^(1/2 : ℝ) ≤ U := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 : (X : ℝ) ≤ 6*((X : ℝ)^(49/100 : ℝ))*(U : ℝ) := calc
    _ ≤ 3*((N : ℝ)*U) := by exact_mod_cast hprod
    _ = (3*(N : ℝ))*(U : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hN]) (by positivity)
  have h2 : 6*(X : ℝ)^(49/100 : ℝ)*(X : ℝ)^(1/2 : ℝ) ≤ X := calc
    _ ≤ (X : ℝ)^(1/100 : ℝ)*(X : ℝ)^(49/100 : ℝ)*(X : ℝ)^(1/2 : ℝ) := by gcongr
    _ = (X : ℝ)^(1 : ℝ) := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
    _ = _ := Real.rpow_one _
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 6*(X : ℝ)^(49/100 : ℝ))).mp (h2.trans h1)

set_option maxHeartbeats 1400000 in
theorem norm_lowRect_three (A B C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (N U V D₁ D₂ D₃ L : ℕ) (I : Finset ℕ),
        (N : ℝ) ≤ 2*(X : ℝ)^(49/100 : ℝ) →
        X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
        I ⊆ Ioc N (2*N) → D₁*D₂*D₃ ≤ X → (L : ℝ) ≤ (Real.log (X : ℝ))^C →
        ∀ (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ),
          (∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B) →
          (∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
          ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
            a u * b v w * lowRect I (Sieve.ordinary U V) (u*v*w) L‖ ≤
            K * (X : ℝ) / (Real.log (X : ℝ))^A := by
  let J : ℕ := 2^(2*B+2)+1
  let P : ℕ := A+J+2*C
  have hP : 0 < (P : ℝ) := by
    exact_mod_cast (show 0 < P by dsimp [P, J]; positivity)
  obtain ⟨K₀, U₀, hK₀, hU₀, hSW⟩ :=
    norm_lowRect_siegelWalfisz (P : ℝ) ((2*C+2 : ℕ) : ℝ) hP (by positivity)
  let K₁ : ℝ := K₀ * 2^P + 1
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  refine ⟨8*K₁*2^J, by positivity, ?_⟩
  have hxcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).comp hxcast).eventually
      (eventually_ge_atTop (6 : ℝ)),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hxcast).eventually
      (eventually_ge_atTop (U₀ : ℝ)),
    (Real.tendsto_log_atTop.comp hxcast).eventually (eventually_ge_atTop (4 : ℝ)),
    log_le_power (P : ℝ) (1/2) (by norm_num)] with X hX hpow hUbase hlogbase hlogP
  intro N U V D₁ D₂ D₃ L I hN hprodLo hprodHi hUV hUV' hI hD hL a b ha hb
  change 4 ≤ Real.log (X : ℝ) at hlogbase
  have hx0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hV2 : V ≤ 2*U := by omega
  have hsqrt := long_ge_sqrt hX hpow hN hprodLo
  have hUl : U₀ ≤ U := by exact_mod_cast hUbase.trans hsqrt
  have hVlo : (X : ℝ)^(1/2 : ℝ) ≤ V := hsqrt.trans (by exact_mod_cast hUV)
  have hlogUV : Real.log (X : ℝ) ≤ 2*Real.log (V : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hVlo
    rw [Real.log_rpow hx0] at h
    linarith only [h]
  have hlogV : 2 ≤ Real.log (V : ℝ) := by linarith only [hlogbase, hlogUV]
  have hlogX : 0 < Real.log (X : ℝ) := by linarith only [hlogbase]
  have hUsq : X ≤ U^2 := by
    have h : ((X : ℝ)^(1/2 : ℝ))^2 ≤ (U : ℝ)^2 := by gcongr
    rw [← Real.rpow_mul_natCast hx0.le] at h
    norm_num [Real.rpow_one] at h
    exact_mod_cast h
  have hDsize (d : ℕ) (hd : d ∈ Icc 1 X) : d < (U+1)^2 :=
    ((mem_Icc.mp hd).2.trans hUsq).trans_lt (by gcongr; omega)
  have hLsw : (L : ℝ) ≤ Real.log (V : ℝ) ^ ((2*C+2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    calc
      _ ≤ (Real.log (X : ℝ))^C := hL
      _ ≤ ((Real.log (V : ℝ))^2)^C := by
        gcongr
        nlinarith only [hlogUV, hlogV, mul_nonneg (sub_nonneg.mpr hlogV)
          (show 0 ≤ Real.log (V : ℝ) by linarith only [hlogV])]
      _ = (Real.log (V : ℝ))^(2*C) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [hlogV]) (by omega)
  have hratio : K₀ * (V : ℝ) / (Real.log (V : ℝ))^(P : ℝ) + 1 ≤
      K₁ * (V : ℝ)/(Real.log (X : ℝ))^P := by
    have hden : 0 < (Real.log (V : ℝ))^P := by positivity
    have hXden : 0 < (Real.log (X : ℝ))^P := pow_pos hlogX _
    have hdp : (Real.log (X : ℝ))^P ≤ 2^P*(Real.log (V : ℝ))^P :=
      (pow_le_pow_left₀ hlogX.le hlogUV _).trans_eq (mul_pow _ _ _)
    have hA : K₀*(V : ℝ)/(Real.log (V : ℝ))^P ≤
        (K₀*2^P)*(V : ℝ)/(Real.log (X : ℝ))^P := by
      rw [div_le_div_iff₀ hden hXden]
      calc
        _ ≤ (K₀*(V : ℝ))*(2^P*(Real.log (V : ℝ))^P) :=
          mul_le_mul_of_nonneg_left hdp (by positivity)
        _ = _ := by ring
    have hB' : (1 : ℝ) ≤ (V : ℝ)/(Real.log (X : ℝ))^P := by
      rw [le_div_iff₀ hXden, one_mul]
      rw [Real.rpow_natCast] at hlogP
      exact hlogP.trans hVlo
    rw [Real.rpow_natCast]
    exact (add_le_add hA hB').trans_eq (by dsimp [K₁]; ring)
  let E : ℝ := (I.card : ℝ)*(L : ℝ)^2*(K₁*(V : ℝ)/(Real.log (X : ℝ))^P)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpt (d : ℕ) (hd : d ∈ Icc 1 X) :
      ‖lowRect I (Sieve.ordinary U V) d L‖ ≤ E/(d.totient : ℝ) := by
    let : NeZero d := ⟨Nat.ne_of_gt (mem_Icc.mp hd).1⟩
    refine (hSW I U V d L hUl hUV hV2 (hDsize d hd) hLsw).trans ?_
    dsimp [E]
    gcongr
  have hIcard : I.card ≤ N := by
    have h := card_le_card hI
    rw [Nat.card_Ioc] at h
    omega
  have hIV : (I.card : ℝ)*V ≤ 4*(X : ℝ) := by
    have hNum : I.card*V ≤ 4*X := calc
      _ ≤ N*(2*U) := Nat.mul_le_mul hIcard hV2
      _ = 2*(N*U) := by ring
      _ ≤ 2*(2*X) := Nat.mul_le_mul_left _ hprodHi
      _ = _ := by ring
    exact_mod_cast hNum
  have hL2 : (L : ℝ)^2 ≤ (Real.log (X : ℝ))^(2*C) := by
    rw [Nat.mul_comm 2 C, pow_mul]
    gcongr
  have hJ : (1+Real.log (X : ℝ))^J ≤ 2^J*(Real.log (X : ℝ))^J :=
    (pow_le_pow_left₀ (by positivity) (by linarith only [hlogbase] :
      1+Real.log (X : ℝ) ≤ 2*Real.log (X : ℝ)) _).trans_eq (mul_pow _ _ _)
  refine (norm_three_divisor_majorant X D₁ D₂ D₃ B a b _ E hX hD hE ha hb hpt).trans ?_
  change E * (2*(1+Real.log (X : ℝ))^J) ≤ _
  calc
    _ = 2*K₁*((I.card : ℝ)*V)*(L : ℝ)^2*(1+Real.log (X : ℝ))^J /
        (Real.log (X : ℝ))^P := by dsimp [E]; ring
    _ ≤ 2*K₁*(4*(X : ℝ))*(Real.log (X : ℝ))^(2*C)*(2^J*(Real.log (X : ℝ))^J) /
        (Real.log (X : ℝ))^P := by gcongr
    _ = _ := by
      dsimp [P]
      rw [pow_add, pow_add]
      field_simp
      ring

theorem shape_cutoff_product {X : ℕ} {margin t q r s : ℝ}
    (hX : 1 ≤ X) (ht : t ≤ 49/100) (hmargin : 0 ≤ margin)
    (shape : Sieve.AnalyticShape margin t q r s) :
    ⌊(X : ℝ)^q⌋₊ * ⌊(X : ℝ)^r⌋₊ * ⌊(X : ℝ)^s⌋₊ ≤ X := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hrs : r+s ≤ 1/2-3*t/5 :=
    by linarith only [shape.third, shape.secondSpectral, shape.q_nonneg, hmargin]
  have hexp : q+r+s ≤ 1 := by linarith only [hrs, shape.short, ht, hmargin]
  have h : ((⌊(X : ℝ)^q⌋₊ : ℕ) : ℝ) * ((⌊(X : ℝ)^r⌋₊ : ℕ) : ℝ) *
      ((⌊(X : ℝ)^s⌋₊ : ℕ) : ℝ) ≤ X := calc
    _ ≤ (X : ℝ)^q * (X : ℝ)^r * (X : ℝ)^s := by
      gcongr <;> exact Nat.floor_le (by positivity)
    _ = (X : ℝ)^(q+r+s) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    _ ≤ (X : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hexp
    _ = _ := Real.rpow_one _
  exact_mod_cast h

theorem norm_lowRect_shape (A B C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (t q r s : ℝ) (N U V : ℕ) (I : Finset ℕ) (L : ℕ) {margin : ℝ},
        9/20 ≤ t → t ≤ 49/100 → Sieve.AnalyticShape margin t q r s → 0 ≤ margin →
        (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
        X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
        (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) → (L : ℝ) ≤ (Real.log (X : ℝ))^C →
        ∀ (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ),
          (∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B) →
          (∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
          ‖∑ u ∈ oddModuli ⌊(X : ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X : ℝ)^r⌋₊,
            ∑ w ∈ oddModuli ⌊(X : ℝ)^s⌋₊,
              a u * b v w * lowRect I (Sieve.ordinary U V) (u*v*w) L‖ ≤
            K * (X : ℝ) / (Real.log (X : ℝ))^A := by
  obtain ⟨K, hK, hbnd⟩ := norm_lowRect_three A B C
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hbnd] with X hX hbnd
  intro t q r s N U V I L margin _ htu hshape hmargin _ hN hNUlo hNUhi hUV hUV'
    hI hL a b ha hb
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hN' := hN.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx htu) (by norm_num : (0 : ℝ) ≤ 2))
  have hI' : I ⊆ Ioc N (2*N) := fun p hp => mem_Ioc.mpr (hI p hp).2
  exact hbnd N U V _ _ _ L I hN' hNUlo hNUhi hUV hUV' hI'
    (shape_cutoff_product hX htu hmargin hshape) hL a b ha hb

end TwinSwitch.Disp

end PsLibTDispLowAssembleScope

section PsLibTDispMainPowerScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispMainPower
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispMainVariance

open Finset Filter TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

private lemma main_nat_log {x : ℝ} {D : ℕ} (hl : 1 ≤ Real.log x)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ x) :
    ((Nat.log 2 D+1:ℕ):ℝ) ≤ 3 * Real.log x := by
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hb := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 D)
    (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hd) : (2:ℝ)^Nat.log 2 D ≤ (D:ℝ))
  rw [Real.log_pow] at hb
  have hdx := Real.log_le_log (by positivity : (0:ℝ)<D) hD
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [hl, hb, hdx, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 D))]

private lemma main_tail {N Q L : ℕ} {l : ℝ}
    (hl : 0 < l) (hc : l ≤ 2*L) (hq : (Q:ℝ) ≤ 4*N/l) :
    Real.pi * ((2*N-N:ℕ):ℝ) / L + 4*((3*Q:ℕ):ℝ) ≤ 56*N/l := by
  have h3 : Real.pi < 4 := Real.pi_lt_four
  rw [show 2*N-N=N by omega,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 4*(N:ℝ)/(l/2) + 4*(3*(4*N/l)) := by
      exact add_le_add (div_le_div₀ (by positivity) (by gcongr) (by positivity)
        (by linarith only [hc])) (by gcongr)
    _ = _ := by ring

lemma main_variance_le {x : ℝ} {N Q L : ℕ} {l : ℝ} {I : Finset ℕ}
    (hl : 1 ≤ Real.log x) (hl' : 0 < l) (hL : 1 ≤ L) (hcut : l ≤ 2*L)
    (hd : 3*Q < N) (hD : (N:ℝ) ≤ x) (hq : (Q:ℝ) ≤ 4*N/l)
    (hi : ∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) :
    (∑ q ∈ qWindow Q, ‖(highVariance I L q:ℂ)‖) ≤
      3024*(Real.log x)^4*(N:ℝ)^2/l := by
  have hsum : (∑ q ∈ qWindow Q, ‖(highVariance I L q:ℂ)‖) ≤
      ∑ q ∈ Icc 1 (3*Q), highVariance I L q := by
    simp only [Complex.norm_real, Real.norm_of_nonneg (highVariance_nonneg I L _)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q _ _ => highVariance_nonneg I L q)
  refine hsum.trans ?_
  by_cases h : L ≤ 3*Q
  · have hi' : I ⊆ Ioc N (2*N) := fun i h => mem_Ioc.mpr (hi i h).2
    have hc : (I.card:ℝ) ≤ N := by
      have h' := card_le_card hi'
      rw [Nat.card_Ioc] at h'
      exact_mod_cast (show I.card ≤ N by omega)
    have hk := highVariance_mean_bound I (show N ≤ 2*N by omega) hi'
      (fun i h => ⟨(hi i h).1, hd.trans (hi i h).2.1⟩) hL h
    have hd' := hL.trans h
    have hdx : ((3*Q:ℕ):ℝ) ≤ x := (Nat.cast_le.mpr hd.le).trans hD
    have hlog := Real.log_le_log (by positivity : (0:ℝ) < (3*Q:ℕ)) hdx
    have h0 := Real.log_nonneg (show (1:ℝ) ≤ (3*Q:ℕ) by exact_mod_cast hd')
    have h1 : 2 * Real.log ((3*Q:ℕ):ℝ) + 1 ≤ 3*Real.log x := by linarith only [hl,hlog]
    have h2 : Real.log ((3*Q:ℕ):ℝ) + 1 ≤ 2*Real.log x := by linarith only [hl,hlog]
    have h3 := main_nat_log hl hd' hdx
    have h4 := main_tail hl' hcut hq
    refine hk.trans ?_
    calc
      _ ≤ (3*Real.log x * (2*Real.log x)) *
          (3*Real.log x * (3*Real.log x) * N * (56*N/l)) := by gcongr
      _ = _ := by ring
  · rw [sum_eq_zero (fun q hq => highVariance_zero I
      ((mem_Icc.mp hq).2.trans (le_of_not_ge h)))]
    positivity

lemma eventual_main_cut (Lpow : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ {margin t q : ℝ} {N Q : ℕ},
      1/10^8 ≤ margin → q+margin ≤ t → x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q →
      (Q:ℝ) ≤ 4*N/(Real.log x)^Lpow := by
  have hp := eventually_power_log_le 1 0 Lpow (by norm_num : (0:ℝ) < 1/10^8)
  filter_upwards [hp,eventually_gt_atTop (1:ℝ)] with x h hx
  intro margin t q N Q hm hqt hn hq
  have hN : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hn
  have hl := Real.log_pos hx
  rw [Real.rpow_zero,one_mul,one_mul,Real.rpow_neg hl.le,Real.rpow_natCast] at h
  have hh : x^(-margin) ≤ ((Real.log x)^Lpow)⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le hx.le (neg_le_neg hm)).trans h
  have he := (disp_q_ratio hx.le hqt hn hq).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))
  calc
    _ ≤ (4*((Real.log x)^Lpow)⁻¹)*N := (div_le_iff₀ hN).mp he
    _ = _ := by ring

end TwinSwitch.Disp

end PartDispMainVariance

section PartDispWeightMoments

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

lemma splitWeight_norm_divisors {R S t : ℕ} (w : ℕ → ℕ → ℂ) (B : ℕ) (hS : 1 ≤ S)
    (ht : 0 < t) (hw : ∀ r s, ‖w r s‖ ≤ ((r*s).divisors.card : ℝ)^B) :
    ‖ETwo.splitWeight R S w t‖ ≤ (t.divisors.card : ℝ)^(B+1) := by
  classical
  let v : ℕ → ℕ → ℂ := fun r s => if t=r*s then w r s else 0
  have heq : ETwo.splitWeight R S w t = ETwo.splitWeight R S v t := by
    unfold ETwo.splitWeight
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : t=r*s <;> simp [v,h]
  have hv (r : ℕ) (_hr : r ∈ Icc R (2*R)) (s : ℕ) (_hs : s ∈ Icc S (2*S)) :
      ‖v r s‖ ≤ (t.divisors.card : ℝ)^B := by
    unfold v
    split_ifs with h
    · rw [h]; exact hw r s
    · simp
  rw [heq]
  exact (ETwo.norm_splitWeight_le v hS ht (by positivity) hv).trans_eq (by rw [pow_succ, mul_comm])

lemma secondaryMass_divisors {R S : ℕ} (w : ℕ → ℕ → ℂ) (B : ℕ) (hR : 0 < R)
    (hS : 0 < S) (hw : ∀ r s, ‖w r s‖ ≤ ((r*s).divisors.card : ℝ)^B) :
    secondaryMass (ETwo.splitWeight R S w) R S ≤
      2*(1+Real.log (4*((R*S : ℕ) : ℝ)))^(2^(B+1)+1) := by
  let T := R*S
  have hT1 : 1 ≤ T := Nat.mul_pos hR hS
  have h4T : 1 ≤ 4*T := by omega
  have hsub : bulkT R S ⊆ Icc 1 (4*T) := by
    intro r hr
    have hh := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    exact Finset.mem_Icc.mpr ⟨hT1.trans hh.1,hh.2⟩
  unfold secondaryMass
  calc _ ≤ ∑ r ∈ bulkT R S, ((r.divisors.card : ℝ)^(B+1)) / (r.totient : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        have hr1 := (Finset.mem_Icc.mp (hsub hr)).1
        have hrpos : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr1
        apply div_le_div₀ (by positivity) (splitWeight_norm_divisors w B hS hr1 hw) hrpos
        exact_mod_cast Nat.totient_le r
    _ ≤ ∑ r ∈ Icc 1 (4*T), ((r.divisors.card : ℝ)^(B+1)) / (r.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      simpa only [T, Nat.cast_mul, Nat.cast_ofNat] using
        ExceptionalModuli.sum_divisors_pow_div_totient_le (B+1) (4*T) h4T

lemma firstWeight_divisors {Q : ℕ} (α : ℕ → ℂ) (B : ℕ) (hQ : 0 < Q)
    (hα : ∀ q, ‖α q‖ ≤ (q.divisors.card : ℝ)^B) :
    (∑ q ∈ (Icc Q (2*Q)).filter Odd, ‖α q‖^2) ≤
      4*(Q : ℝ)*(1+Real.log (2*(Q : ℝ)))^(2^(2*B)+1) := by
  have hsub : (Icc Q (2*Q)).filter Odd ⊆ Icc 1 (2*Q) := by
    intro q hq
    have hh := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_Icc.mpr ⟨hQ.trans_le hh.1,hh.2⟩
  have h2Q : 1 ≤ 2*Q := by omega
  calc
    _ ≤ ∑ q ∈ (Icc Q (2*Q)).filter Odd,
        (2*(Q : ℝ))*(((q.divisors.card : ℝ)^(2*B))/(q.totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hh := Finset.mem_Icc.mp (hsub hq)
      have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hh.1
      have ht : (q.totient : ℝ) ≤ 2*(Q : ℝ) := by exact_mod_cast (Nat.totient_le q).trans hh.2
      calc _ ≤ ((q.divisors.card : ℝ)^B)^2 := pow_le_pow_left₀ (norm_nonneg _) (hα q) 2
        _ = (q.divisors.card : ℝ)^(2*B) := by rw [mul_comm 2 B, pow_mul]
        _ ≤ _ := by
          rw [← mul_div_assoc, le_div_iff₀ hφ]
          simpa [mul_comm] using mul_le_mul_of_nonneg_right ht
            (show 0 ≤ (q.divisors.card : ℝ)^(2*B) by positivity)
    _ ≤ (2*(Q : ℝ)) * ∑ q ∈ Icc 1 (2*Q), ((q.divisors.card : ℝ)^(2*B))/(q.totient : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (2*(Q : ℝ)) * (2*(1+Real.log ((2*Q : ℕ) : ℝ))^(2^(2*B)+1)) :=
      mul_le_mul_of_nonneg_left (ExceptionalModuli.sum_divisors_pow_div_totient_le (2*B) (2*Q) h2Q) (by positivity)
    _ = _ := by push_cast; ring

end
end TwinSwitch.Disp

end PartDispWeightMoments

section PartDispMainPower

open Finset Filter TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

private lemma main_absorb {l M N Q : ℝ} {A d L : ℕ}
    (hm : 0 ≤ M) (hq : 0 < Q) (hl : 1 ≤ l)
    (hc : 48384*((2:ℝ)^d)^2 ≤ l)
    (hL : A + 2*d + 8 ≤ L) :
    4*M/Q*(2*(2*l)^d)^2 * (3024*l^4*N^2/l^L) ≤ M*N^2/Q/l^A := by
  have hpoly : 48384*((2:ℝ)^d)^2 * l^(A+2*d+4) ≤ l^L := by
    calc
      _ ≤ l*l^(A+2*d+4) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = l^(A+2*d+4+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hl (by omega)
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  rw [← mul_div_assoc]
  rw [div_le_div_iff₀ (show (0:ℝ) < l^L by positivity) (show (0:ℝ)<l^A by positivity)]
  calc
    _ = (M*N^2/Q)*(48384*(2^d:ℝ)^2*l^(A+2*d+4)) := by
      rw [mul_pow 2 l d, pow_add, pow_add, Nat.mul_comm 2 d, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (by positivity)

/-- Harmonic second-modulus weights and the primitive large sieve retain
arbitrary logarithmic saving in the common variance term. -/
theorem main_power (A B Lpow : ℕ) (hL : A + 2*(2^(B+1)+1) + 8 ≤ Lpow) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {margin Y q t : ℝ} {M N Q R S : ℕ} {I : Finset ℕ} {w : ℕ → ℕ → ℂ},
      ScaleBounds x margin Y M N Q R S → 1/10^8 ≤ margin → q+margin ≤ t →
      x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
      (∀ r s, ‖w r s‖ ≤ ((r*s).divisors.card:ℝ)^B) →
      ‖commonMain (splitWeight R S w) M Q R S
          (fun b => (highVariance I ⌊(Real.log x)^Lpow⌋₊ b:ℂ))‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q/(Real.log x)^A := by
  let d := 2^(B+1)+1
  filter_upwards [eventual_main_cut Lpow,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (48384*((2:ℝ)^d)^2))]
    with x hcut hl hc
  intro margin Y q t M N Q R S I w sc hm hqt hn hq hi hw
  let l := Real.log x
  let L := ⌊l^Lpow⌋₊
  have h1 : 1 ≤ L := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ hl)
  have h2 : l^Lpow ≤ 2*L := by
    have hh : l^Lpow < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh, (show (1:ℝ) ≤ L by exact_mod_cast h1)]
  have hvar := main_variance_le hl (by positivity : 0 < (Real.log x)^Lpow) h1 h2
    sc.q_lt sc.eTwo.hnhi (hcut hm hqt hn hq) hi
  have hβ := secondaryMass_divisors w B sc.eTwo.hr sc.eTwo.hs hw
  have hT : 0 < ((R*S:ℕ):ℝ) := by exact_mod_cast sc.eTwo.tpos
  have hT1 : (1:ℝ) ≤ 4*((R*S:ℕ):ℝ) := by
    have h := sc.eTwo.tpos
    exact_mod_cast (show 1 ≤ 4*(R*S) by omega)
  have hT2 : 4*((R*S:ℕ):ℝ) ≤ x := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using sc.eTwo.tbound
  have ht := Real.log_nonneg hT1
  have hh : 1 + Real.log (4*((R*S:ℕ):ℝ)) ≤ 2*l := by
    unfold l
    linarith only [hl, Real.log_le_log (by positivity) hT2]
  have hβ' : secondaryMass (splitWeight R S w) R S ≤ 2*(2*l)^d :=
    hβ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh d) (by norm_num))
  have hβ₀ : 0 ≤ secondaryMass (splitWeight R S w) R S :=
    sum_nonneg fun _ _ => by positivity
  refine (norm_commonMain_harmonic _ _ sc.eTwo.hq sc.eTwo.tpos).trans ?_
  refine le_trans ?_ (main_absorb (Nat.cast_nonneg M) (by exact_mod_cast sc.eTwo.hq) hl hc hL)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ₀ hβ' 2) (by positivity))
    hvar (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

end TwinSwitch.Disp

end PartDispMainPower

end PsLibTDispMainPowerScope

section PsLibTDispEnvelopeScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispEnvelope
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispCombine

open Finset BigOperators SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

lemma commonMain_eq_on_support (β : ℕ → ℂ) (M Q R S : ℕ) (V : ℕ → ℂ) (T : Finset ℕ)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0) :
    commonMain β M Q R S V =
      ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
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
    (hI : ∀ q ∈ ETwo.qWindow Q, ∀ i ∈ I, i.Coprime q) :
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
    (hI : ∀ q ∈ ETwo.qWindow Q, ∀ i ∈ I, i.Coprime q)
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
end TwinSwitch.Disp

end PartDispCombine

section PartDispFold

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- All prime divisors of this secondary modulus exceed the prescribed cut. -/
def roughModulus (W t : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p

lemma splitWeight_zero_of_not_rough {R S W t : ℕ} (w : ℕ → ℕ → ℂ)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬ roughModulus W (r*s) → w r s = 0)
    (ht : ¬ roughModulus W t) : ETwo.splitWeight R S w t = 0 := by
  classical
  unfold ETwo.splitWeight
  apply Finset.sum_eq_zero
  intro s hs
  apply Finset.sum_eq_zero
  intro r hr
  by_cases h : t = r*s
  · exact ite_eq_left h ▸ hw r hr s hs (h ▸ ht)
  · simp [h]

lemma splitWeight_fold (R S : ℕ) (w : ℕ → ℕ → ℂ) (F : ℕ → ℂ)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬ Odd (r*s) → w r s = 0) :
    (∑ t ∈ bulkT R S, ETwo.splitWeight R S w t * F t) =
      ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S), w r s * F (r*s) := by
  classical
  unfold ETwo.splitWeight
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
    (hz : ∀ t ∈ bulkT R S, t ∉ T → ETwo.splitWeight R S w t = 0)
    (ha : ∀ q ∈ Icc Q (2*Q), ¬ Odd q → α q = 0)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬ Odd (r*s) → w r s = 0) :
    highBlock I J T α (ETwo.splitWeight R S w) Q L =
      ∑ q ∈ Icc Q (2*Q), ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S),
        α q * w r s * highRect I J (q*r*s) L := by
  classical
  unfold highBlock
  calc
    _ = ∑ q ∈ (Icc Q (2*Q)).filter Odd, α q *
        ∑ t ∈ bulkT R S, ETwo.splitWeight R S w t * highRect I J (q*t) L := by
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
end TwinSwitch.Disp

end PartDispFold

section PartDispEnvelope

open Finset
open scoped Classical

namespace TwinSwitch.Disp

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

/-- The four error bounds consume the same logarithmic budget, with the first
column's divisor moment included before extracting the square root. -/
theorem highBlock_envelope (I J T : Finset ℕ) (α β : ℕ → ℂ) (A B : ℕ)
    {X N Q M L R S : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hL : 1 ≤ L) (hJ : J ⊆ Icc M (2*M))
    (hTout : T ⊆ bulkT R S) (hT : ∀ t ∈ T, 0 < t ∧ Odd t)
    (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hI : ∀ q ∈ ETwo.qWindow Q, ∀ i ∈ I, i.Coprime q)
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

end TwinSwitch.Disp

end PartDispEnvelope

end PsLibTDispEnvelopeScope
