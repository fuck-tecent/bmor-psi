import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.Dyadic2kLitP3starUpperSieveGrh.Proof1
import Conjectures.Goldbach.Dyadic2kLitP3starUpperSieveGrh.Proof2
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserSource

/-! Goldbach singular series, Euler-product density comparison, coprime Selberg
normalizer bound, and weighted prime-band reciprocal integral bound. -/

namespace Conjectures.Goldbach.ExploreCentralWindowType2

open Finset Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

/-- Truncation cutoff for the singular series in the target statement. -/
def singP (N : ℕ) : ℕ :=
  max 3 (Nat.floor (Real.log ((2 * N : ℕ) : ℝ)))

/-- Truncated singular series `sing(2N)` from the frozen statement. -/
def singVal (N : ℕ) : ℝ :=
  2 * (∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
      (∏ p ∈ (Finset.Icc 3 (singP N)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)))

/-- Full odd-prime divisor factor of `2N`. -/
def fullDivisorFactor (N : ℕ) : ℝ :=
  ∏ p ∈ (2 * N).primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))

private lemma one_sub_inv_sq_pos {p : ℕ} (hp : 3 ≤ p) :
    0 < (1 : ℝ) - 1 / (((p : ℝ) - 1) ^ 2) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  have h2 : 1 / (((p : ℝ) - 1) ^ 2) ≤ (1 : ℝ) / 4 :=
    one_div_le_one_div_of_le (by norm_num) h1
  linarith

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self _ _)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hgs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hgs hfs (hfa.trans hfga)

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self _ _)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self _ _)
    have hs := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
    have hmul : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    nlinarith

private lemma telescoping_inv_mul_le (P : ℕ) :
    (∑ m ∈ Finset.Icc 4 P, (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ))) ≤ (1 : ℝ) / 3 := by
  by_cases hP : P < 4
  · have hEmpty : Finset.Icc 4 P = ∅ := Finset.Icc_eq_empty_of_lt hP
    rw [hEmpty, Finset.sum_empty]
    norm_num
  · have h4P : 4 ≤ P := Nat.le_of_not_lt hP
    have hStep : ∀ m ∈ Finset.Icc 4 P,
        (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)) = 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
      intro m hm
      have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      field_simp [(by linarith : (m : ℝ) - 1 ≠ 0), (by linarith : (m : ℝ) ≠ 0)]
      ring
    rw [Finset.sum_congr rfl hStep]
    have hTele : ∀ k : ℕ, 4 ≤ k →
        (∑ m ∈ Finset.Icc 4 k, ((1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ))) =
        (1 : ℝ) / 3 - 1 / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hIcc : Finset.Icc 4 (k + 1) = insert (k + 1) (Finset.Icc 4 k) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        push_cast
        ring
    rw [hTele P h4P]
    have hP0 : (0 : ℝ) ≤ 1 / (P : ℝ) := by positivity
    linarith

/-- Uniform lower bound `1 ≤ singVal N` for all `N`. -/
theorem singVal_ge_one (N : ℕ) : (1 : ℝ) ≤ singVal N := by
  have hP3 : 3 ≤ singP N := le_max_left 3 _
  have hDivGe1 : (1 : ℝ) ≤
      ∏ p ∈ (Finset.Icc 3 (singP N)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    calc
      (1 : ℝ) = ∏ _p ∈ (Finset.Icc 3 (singP N)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)),
          (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod_nonneg _ _ _ (fun _ _ => zero_le_one) (fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        rw [one_le_div (by linarith)]
        linarith)
  have h3mem : 3 ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hP3⟩, by decide⟩
  have hSplit := Finset.mul_prod_erase ((Finset.Icc 3 (singP N)).filter Nat.Prime)
    (fun p : ℕ => (1 : ℝ) - 1 / (((p : ℝ) - 1) ^ 2)) h3mem
  let S := ((Finset.Icc 3 (singP N)).filter Nat.Prime).erase 3
  have hSsub : S ⊆ Finset.Icc 5 (singP N) := by
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    have hpf := Finset.mem_filter.mp hp'.2
    have hpi := Finset.mem_Icc.mp hpf.1
    have hp5 : 5 ≤ p := by
      have hp4 : p ≠ 4 := fun h => by rw [h] at hpf; exact (by decide : ¬ Nat.Prime 4) hpf.2
      omega
    exact Finset.mem_Icc.mpr ⟨hp5, hpi.2⟩
  have hSge : (2 : ℝ) / 3 ≤ ∏ p ∈ S, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
    have h1 := prod_one_sub_ge_one_sub_sum S (fun p => 1 / (((p : ℝ) - 1) ^ 2))
      (fun p _ => by positivity)
      (fun p hp => by
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hSsub hp)).1
        exact (one_div_le_one_div_of_le (by norm_num) (by nlinarith : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2)).trans (by norm_num))
    have hsum : (∑ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) ≤ (1 : ℝ) / 3 := by
      calc
        (∑ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2))
            ≤ ∑ p ∈ S, (1 : ℝ) / ((((p - 1 : ℕ) : ℝ) - 1) * ((p - 1 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp5Nat : 5 ≤ p := (Finset.mem_Icc.mp (hSsub hp)).1
          have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5Nat
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        _ = ∑ m ∈ S.image (fun p : ℕ => p - 1), (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)) := by
          symm
          exact Finset.sum_image (g := fun p : ℕ => p - 1)
            (f := fun m : ℕ => (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)))
            (fun a ha b hb hab => by
              have ha5 := (Finset.mem_Icc.mp (hSsub ha)).1
              have hb5 := (Finset.mem_Icc.mp (hSsub hb)).1
              dsimp only at hab
              omega)
        _ ≤ ∑ m ∈ Finset.Icc 4 (singP N), (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
            have hpi := Finset.mem_Icc.mp (hSsub hp)
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro m hm _
            have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
            exact div_nonneg zero_le_one (by nlinarith)
        _ ≤ (1 : ℝ) / 3 := telescoping_inv_mul_le (singP N)
    linarith
  have hTwinGe : (1 : ℝ) / 2 ≤
      ∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
    rw [← hSplit]
    have h3val : (1 : ℝ) - 1 / ((((3 : ℕ) : ℝ) - 1) ^ 2) = (3 : ℝ) / 4 := by norm_num
    rw [h3val]
    change (1 : ℝ) / 2 ≤ (3 / 4) * ∏ p ∈ S, (1 - 1 / (((p : ℝ) - 1) ^ 2))
    linarith
  unfold singVal
  nlinarith

/-- Truncated twin-prime product equals the `range (P + 1)` product of `twinFactor`. -/
lemma twinProd_eq_range_twinFactor (P : ℕ) :
    (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) =
      ∏ p ∈ Finset.range (P + 1), Dyadic2k.P3star.twinFactor p := by
  have hSub : (Finset.Icc 3 P).filter Nat.Prime ⊆ Finset.range (P + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
  rw [← Finset.prod_subset hSub]
  · apply Finset.prod_congr rfl
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp2 : 2 < p := by
      have := (Finset.mem_Icc.mp hp'.1).1
      omega
    simp [Dyadic2k.P3star.twinFactor, Dyadic2k.P3star.twinDefect, hp'.2, hp2]
  · intro p hp hnot
    have hno : ¬ (p.Prime ∧ 2 < p) := by
      rintro ⟨hpr, hgt⟩
      exact hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt_succ (Finset.mem_range.mp hp)⟩, hpr⟩)
    simp [Dyadic2k.P3star.twinFactor, Dyadic2k.P3star.twinDefect, hno]

lemma twinConstant_le_twinProd (P : ℕ) :
    Dyadic2k.P3star.twinConstant ≤
      ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
  rw [twinProd_eq_range_twinFactor]
  have ht : Tendsto (fun s : Finset ℕ => ∏ n ∈ s, Dyadic2k.P3star.twinFactor n)
      atTop (nhds Dyadic2k.P3star.twinConstant) :=
    Dyadic2k.P3star.twinFactor_multipliable.hasProd
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (Finset.range (P + 1))] with s hs
  exact Finset.prod_le_prod_of_subset_of_le_one₀ hs
    (fun n _ => (Dyadic2k.P3star.twinFactor_pos n).le)
    (fun n _ _ => Dyadic2k.P3star.twinFactor_le_one n)

/-- Tail primes `p > singP N` dividing `2N` contribute a `1 + o(1)` factor uniformly in `N`. -/
theorem fullDivisorFactor_le_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      fullDivisorFactor N ≤
        (1 + ε) * ∏ p ∈ (Finset.Icc 3 (singP N)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have hTwoN : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩)
  have hLog2N : Tendsto (fun N : ℕ => Real.log ((2 * N : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hTwoN)
  have hLogLog : Tendsto (fun N : ℕ => Real.log (Real.log ((2 * N : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hLog2N
  have hExp : Tendsto (fun N : ℕ => Real.exp (2 / Real.log (Real.log ((2 * N : ℕ) : ℝ))))
      atTop (nhds 1) := by
    have h0 : Tendsto (fun N : ℕ => (2 : ℝ) / Real.log (Real.log ((2 * N : ℕ) : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hLogLog
    have h1 := Real.continuous_exp.continuousAt.tendsto.comp h0
    rw [Real.exp_zero] at h1
    exact h1.congr (fun _ => rfl)
  filter_upwards [hLog2N.eventually_ge_atTop 4, hLogLog.eventually_gt_atTop 0,
    hExp.eventually (eventually_lt_nhds (show (1 : ℝ) < 1 + ε by linarith)),
    eventually_ge_atTop 1] with N hL4 hLL0 hExpLt hN1
  have h2Npos : 0 < 2 * N := by omega
  let Sfull := (2 * N).primeFactors.filter (fun p => 2 < p)
  let Slow := (Finset.Icc 3 (singP N)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N))
  let Shigh := Sfull.filter (fun p => singP N < p)
  have hLowEq : Slow = Sfull.filter (fun p => ¬ singP N < p) := by
    ext p
    simp only [Slow, Sfull, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp3, hpP⟩, hpPr, hpDvd⟩
      exact ⟨⟨⟨hpPr, hpDvd, h2Npos.ne'⟩, by omega⟩, by omega⟩
    · rintro ⟨⟨⟨hpPr, hpDvd, _⟩, hp2⟩, hpLe⟩
      exact ⟨⟨by omega, by omega⟩, hpPr, hpDvd⟩
  have hSplit : fullDivisorFactor N =
      (∏ p ∈ Slow, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
      (∏ p ∈ Shigh, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    unfold fullDivisorFactor
    rw [hLowEq]
    exact (Finset.prod_filter_mul_prod_filter_not Sfull (fun p => singP N < p)
      (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))).symm.trans (mul_comm _ _)
  have hLowNonneg : 0 ≤ ∏ p ∈ Slow, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact div_nonneg (by linarith) (by linarith)
  have hL : Real.log ((2 * N : ℕ) : ℝ) ≥ 4 := hL4
  have hProdLe2N : (∏ p ∈ Shigh, p) ≤ 2 * N := by
    have hDvd : (∏ p ∈ Shigh, p) ∣ 2 * N := by
      have hSub : Shigh ⊆ (2 * N).primeFactors :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hSub).trans
        (Nat.prod_primeFactors_dvd (2 * N))
    exact Nat.le_of_dvd h2Npos hDvd
  have hEachGtL : ∀ p ∈ Shigh, Real.log ((2 * N : ℕ) : ℝ) < (p : ℝ) := by
    intro p hp
    have hpGt : singP N < p := (Finset.mem_filter.mp hp).2
    have hfl : Nat.floor (Real.log ((2 * N : ℕ) : ℝ)) < p :=
      lt_of_le_of_lt (le_max_right _ _) hpGt
    exact (Nat.floor_lt (by linarith)).mp hfl
  have hPowLe : (Real.log ((2 * N : ℕ) : ℝ)) ^ Shigh.card ≤ ((2 * N : ℕ) : ℝ) := by
    calc
      (Real.log ((2 * N : ℕ) : ℝ)) ^ Shigh.card
          = ∏ _p ∈ Shigh, Real.log ((2 * N : ℕ) : ℝ) := by simp
      _ ≤ ∏ p ∈ Shigh, (p : ℝ) :=
        prod_le_prod_nonneg Shigh _ _ (fun _ _ => by linarith) (fun p hp => (hEachGtL p hp).le)
      _ = ((∏ p ∈ Shigh, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
      _ ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hProdLe2N
  have hCardLe : (Shigh.card : ℝ) ≤
      Real.log ((2 * N : ℕ) : ℝ) / Real.log (Real.log ((2 * N : ℕ) : ℝ)) := by
    have hlog := Real.log_le_log (pow_pos (by linarith) _) hPowLe
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hLL0).mpr hlog
  have hHighLe : (∏ p ∈ Shigh, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≤
      Real.exp (2 / Real.log (Real.log ((2 * N : ℕ) : ℝ))) := by
    calc
      (∏ p ∈ Shigh, (((p : ℝ) - 1) / ((p : ℝ) - 2)))
          ≤ ∏ _p ∈ Shigh, Real.exp (2 / Real.log ((2 * N : ℕ) : ℝ)) := by
        apply prod_le_prod_nonneg Shigh
        · intro p hp
          have hpL := hEachGtL p hp
          exact div_nonneg (by linarith) (by linarith)
        · intro p hp
          have hpL := hEachGtL p hp
          have hStep1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
            field_simp [(by linarith : (p : ℝ) - 2 ≠ 0)]; ring
          have hStep2 : 1 / ((p : ℝ) - 2) ≤ 2 / Real.log ((2 * N : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            linarith
          rw [hStep1, add_comm]
          exact (add_le_add_left hStep2 1).trans (Real.add_one_le_exp _)
      _ = Real.exp ((Shigh.card : ℝ) * (2 / Real.log ((2 * N : ℕ) : ℝ))) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp (2 / Real.log (Real.log ((2 * N : ℕ) : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hCardLe
          (show 0 ≤ 2 / Real.log ((2 * N : ℕ) : ℝ) by positivity)
        refine hmul.trans_eq ?_
        field_simp [(by linarith : Real.log ((2 * N : ℕ) : ℝ) ≠ 0)]
  rw [hSplit, mul_comm (1 + ε)]
  exact mul_le_mul_of_nonneg_left (hHighLe.trans hExpLt.le) hLowNonneg

/-- Upper bound `2 * twinConstant * fullDivisorFactor N ≤ (1 + ε) * singVal N` eventually. -/
theorem two_mul_twinConstant_mul_fullDivisorFactor_le_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      2 * Dyadic2k.P3star.twinConstant * fullDivisorFactor N ≤ (1 + ε) * singVal N := by
  filter_upwards [fullDivisorFactor_le_eventually ε hε] with N hDiv
  have hTw := twinConstant_le_twinProd (singP N)
  have hTwPos : 0 < Dyadic2k.P3star.twinConstant := Dyadic2k.P3star.twinConstant_pos
  have hProdPos : 0 ≤ ∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime,
      (1 - 1 / (((p : ℝ) - 1) ^ 2)) := hTwPos.le.trans hTw
  have hDivNonneg : 0 ≤ fullDivisorFactor N := by
    unfold fullDivisorFactor
    apply Finset.prod_nonneg
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := (Finset.mem_filter.mp hp).2
      exact_mod_cast (show 3 ≤ p by omega)
    exact div_nonneg (by linarith) (by linarith)
  unfold singVal
  calc
    2 * Dyadic2k.P3star.twinConstant * fullDivisorFactor N
        ≤ 2 * (∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime,
            (1 - 1 / (((p : ℝ) - 1) ^ 2))) * fullDivisorFactor N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTw (by norm_num)) hDivNonneg
    _ ≤ 2 * (∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime,
            (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          ((1 + ε) * ∏ p ∈ (Finset.Icc 3 (singP N)).filter
            (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)), (((p : ℝ) - 1) / ((p : ℝ) - 2))) :=
      mul_le_mul_of_nonneg_left hDiv (mul_nonneg (by norm_num) hProdPos)
    _ = _ := by ring

/-- Mertens' third theorem gives the limit of `log z * ∏_{3 ≤ p ≤ z} (1 - 1/(p - 1))`. -/
lemma oddGoldbachProd_log_tendsto :
    Tendsto (fun z : ℕ => Real.log (z : ℝ) *
      ∏ p ∈ (Finset.Icc 3 z).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)))
      atTop (nhds (2 * Real.exp (-Real.eulerMascheroniConstant) * Dyadic2k.P3star.twinConstant)) := by
  classical
  obtain ⟨_, γ, C, hC, hγ, hMert⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have hγEq : γ = Real.eulerMascheroniConstant := by
    have h1 := Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.harmonic_tendsto
    exact tendsto_nhds_unique hγ h1
  subst hγEq
  have hAll : Tendsto (fun z : ℕ => Real.log (z : ℝ) *
      ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ)))
      atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp
      ((hlog.eventually_gt_atTop (C / ε)).and (eventually_ge_atTop (3 : ℕ)))
    refine ⟨N0, fun z hz => ?_⟩
    obtain ⟨hlogz, hz3⟩ := hN0 z hz
    change C / ε < Real.log (z : ℝ) at hlogz
    have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
    have hlogPos : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
    have hM3 : |(∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ))) -
        Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)| ≤
        C / (Real.log (z : ℝ)) ^ 2 := by
      convert (hMert z hz3).2.2
    rw [Real.dist_eq]
    have hMul : |Real.log (z : ℝ) *
        (∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ))) -
        Real.exp (-Real.eulerMascheroniConstant)| =
        Real.log (z : ℝ) * |(∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ))) -
          Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)| := by
      calc
        |Real.log (z : ℝ) *
            (∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ))) -
            Real.exp (-Real.eulerMascheroniConstant)|
            = |Real.log (z : ℝ) * ((∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ))) -
                Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ))| := by
          congr 1
          field_simp [hlogPos.ne']
        _ = Real.log (z : ℝ) * |(∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ))) -
              Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)| := by
          rw [abs_mul, abs_of_pos hlogPos]
    rw [hMul]
    calc
      Real.log (z : ℝ) * |(∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ))) -
          Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)|
          ≤ Real.log (z : ℝ) * (C / (Real.log (z : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hM3 hlogPos.le
      _ = C / Real.log (z : ℝ) := by field_simp [hlogPos.ne']
      _ < ε := (div_lt_iff₀ hlogPos).mpr (by
        have hlt := (div_lt_iff₀ hε).mp hlogz
        linarith)
  have hRange : Tendsto (fun z : ℕ => Finset.range (z + 1)) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun _ _ h => Finset.range_mono (Nat.succ_le_succ h))
      (fun p => ⟨p, Finset.mem_range.mpr (by omega)⟩)
  have hTw : Tendsto (fun z : ℕ => ∏ p ∈ Finset.range (z + 1), Dyadic2k.P3star.twinFactor p)
      atTop (nhds Dyadic2k.P3star.twinConstant) :=
    Dyadic2k.P3star.twinFactor_multipliable.hasProd.comp hRange
  have hProd := (hAll.const_mul 2).mul hTw
  refine hProd.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with z hz
  rw [← twinProd_eq_range_twinFactor z]
  have h2mem : 2 ∈ (Finset.Icc 2 z).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have hErase : ((Finset.Icc 2 z).filter Nat.Prime).erase 2 = (Finset.Icc 3 z).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hne, ⟨h2, hz'⟩, hp⟩; exact ⟨⟨by omega, hz'⟩, hp⟩
    · rintro ⟨⟨h3, hz'⟩, hp⟩; exact ⟨by omega, ⟨by omega, hz'⟩, hp⟩
  have hSplit := Finset.mul_prod_erase ((Finset.Icc 2 z).filter Nat.Prime)
    (fun p : ℕ => (1 : ℝ) - 1 / (p : ℝ)) h2mem
  rw [hErase] at hSplit
  have h2val : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [h2val] at hSplit
  have hAllEq : 2 * (Real.log (z : ℝ) *
      ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ))) =
      Real.log (z : ℝ) * ∏ p ∈ (Finset.Icc 3 z).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    rw [← hSplit]; ring
  rw [hAllEq, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
  ring

/-- Lower bound on `rosserDensityProduct` of the coprime odd primes `< N^{17/100}` in terms of `singVal N`. -/
theorem rosserDensityProduct_roughPrimes_eventually_ge (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let zB := ⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ - 1
      let P_N := (Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N))
      (1 - ε) * (Real.exp (-Real.eulerMascheroniConstant) /
        (((17 : ℝ) / 100) * Real.log (N : ℝ))) * singVal N ≤
        Dyadic2k.RI.rosserDensityProduct P_N := by
  have hzB_tend : Tendsto (fun N : ℕ => ⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ - 1) atTop atTop := by
    have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < 17 / 100 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine tendsto_atTop.mpr (fun M => ?_)
    filter_upwards [hpow.eventually_ge_atTop ((M : ℝ) + 1)] with N hN
    have h1 : (M : ℝ) + 1 ≤ (⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ : ℝ) :=
      hN.trans (Nat.le_ceil _)
    have h2 : M + 1 ≤ ⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ := by exact_mod_cast h1
    omega
  have hsingP_tend : Tendsto singP atTop atTop := by
    have hTwoN : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩)
    have hlog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hTwoN)
    refine tendsto_atTop.mpr (fun M => ?_)
    filter_upwards [hlog.eventually_ge_atTop (M : ℝ)] with N hN
    exact (Nat.le_floor hN).trans (le_max_right 3 _)
  have hTwLim : Tendsto (fun N : ℕ =>
      ∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)))
      atTop (nhds Dyadic2k.P3star.twinConstant) := by
    have hRange : Tendsto (fun N : ℕ => Finset.range (singP N + 1)) atTop atTop :=
      (tendsto_atTop_finset_of_monotone
        (fun _ _ h => Finset.range_mono (Nat.succ_le_succ h))
        (fun p => ⟨p, Finset.mem_range.mpr (by omega)⟩)).comp hsingP_tend
    refine (Dyadic2k.P3star.twinFactor_multipliable.hasProd.comp hRange).congr fun N => ?_
    exact (twinProd_eq_range_twinFactor (singP N)).symm
  have hGoldLim := oddGoldbachProd_log_tendsto.comp hzB_tend
  have hRatioLim : Tendsto (fun N : ℕ =>
      (Real.log (((⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ - 1 : ℕ) : ℝ)) *
        ∏ p ∈ (Finset.Icc 3 (⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ - 1)).filter Nat.Prime,
          (1 - 1 / ((p : ℝ) - 1))) /
      (2 * ∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))))
      atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    have hden0 : 2 * Dyadic2k.P3star.twinConstant ≠ 0 :=
      mul_ne_zero (by norm_num) Dyadic2k.P3star.twinConstant_ne_zero
    have hval : 2 * Real.exp (-Real.eulerMascheroniConstant) * Dyadic2k.P3star.twinConstant /
        (2 * Dyadic2k.P3star.twinConstant) = Real.exp (-Real.eulerMascheroniConstant) := by
      field_simp [Dyadic2k.P3star.twinConstant_ne_zero]
    have h := hGoldLim.div (hTwLim.const_mul 2) hden0
    rw [hval] at h
    exact h.congr (fun _ => rfl)
  have hLogCompare : ∀ᶠ N : ℕ in atTop, singP N ≤ ⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ - 1 := by
    have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 17 / 100 by norm_num)).bound
      (show (0 : ℝ) < 1 / 4 by norm_num)
    have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho
    have hpow := ((tendsto_rpow_atTop (show (0 : ℝ) < 17 / 100 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16
    filter_upwards [hnat, hpow, eventually_ge_atTop (16 : ℕ)] with N hlo hp16 hN16
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hlo' : Real.log (N : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ ((17 : ℝ) / 100) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hlogN,
        abs_of_nonneg (Real.rpow_nonneg hN0.le _)] using hlo
    have hlog2N : Real.log ((2 * N : ℕ) : ℝ) ≤ Real.log 2 + Real.log (N : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hN0.ne']
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hB : (16 : ℝ) ≤ (N : ℝ) ^ ((17 : ℝ) / 100) := hp16
    have hceil : (N : ℝ) ^ ((17 : ℝ) / 100) ≤ (⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hfloor : (Nat.floor (Real.log ((2 * N : ℕ) : ℝ)) : ℝ) ≤ Real.log ((2 * N : ℕ) : ℝ) :=
      Nat.floor_le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega)))
    have h1 : (Nat.floor (Real.log ((2 * N : ℕ) : ℝ)) : ℝ) + 1 ≤
        (⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ : ℝ) := by linarith
    have h2 : Nat.floor (Real.log ((2 * N : ℕ) : ℝ)) + 1 ≤ ⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ := by
      exact_mod_cast h1
    have h3 : (4 : ℝ) ≤ (⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ : ℝ) := by linarith
    have h4 : 4 ≤ ⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ := by exact_mod_cast h3
    unfold singP
    omega
  have hNear := hRatioLim.eventually
    (eventually_gt_nhds (show (1 - ε) * Real.exp (-Real.eulerMascheroniConstant) <
      Real.exp (-Real.eulerMascheroniConstant) by
      have := Real.exp_pos (-Real.eulerMascheroniConstant); nlinarith))
  filter_upwards [hNear, hLogCompare, hzB_tend.eventually_ge_atTop 3,
    eventually_ge_atTop (16 : ℕ)] with N hRat hPlezB hzB3 hN16
  dsimp only
  let zB := ⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ - 1
  let P_N := (Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N))
  let D_N := (Finset.Icc 3 zB).filter (fun p => p.Prime ∧ p ∣ (2 * N))
  let All_N := (Finset.Icc 3 zB).filter Nat.Prime
  have hSplit :
      (∏ p ∈ All_N, (1 - 1 / ((p : ℝ) - 1))) =
      Dyadic2k.RI.rosserDensityProduct P_N *
        ∏ p ∈ D_N, (1 - 1 / ((p : ℝ) - 1)) := by
    unfold Dyadic2k.RI.rosserDensityProduct
    have hPeq : P_N = All_N.filter (fun p => ¬ p ∣ (2 * N)) := by
      ext p; simp only [P_N, All_N, Finset.mem_filter]; tauto
    have hDeq : D_N = All_N.filter (fun p => p ∣ (2 * N)) := by
      ext p; simp only [D_N, All_N, Finset.mem_filter]; tauto
    rw [hPeq, hDeq, mul_comm]
    exact (Finset.prod_filter_mul_prod_filter_not All_N (fun p => p ∣ (2 * N)) _).symm
  have hDpos : ∀ p ∈ D_N, 0 < (1 : ℝ) - 1 / ((p : ℝ) - 1) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hInvEq : (∏ p ∈ D_N, (1 - 1 / ((p : ℝ) - 1)))⁻¹ =
      ∏ p ∈ D_N, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have h1 : (1 : ℝ) - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      field_simp [(by linarith : (p : ℝ) - 1 ≠ 0)]
      ring
    rw [h1, inv_div]
  have hRossEq : Dyadic2k.RI.rosserDensityProduct P_N =
      (∏ p ∈ All_N, (1 - 1 / ((p : ℝ) - 1))) *
        ∏ p ∈ D_N, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    have hDp : 0 < ∏ p ∈ D_N, (1 - 1 / ((p : ℝ) - 1)) := Finset.prod_pos hDpos
    rw [← hInvEq, hSplit, mul_assoc, mul_inv_cancel₀ hDp.ne', mul_one]
  have hSubDiv : (Finset.Icc 3 (singP N)).filter (fun p => Nat.Prime p ∧ p ∣ (2 * N)) ⊆ D_N := by
    intro p hp
    simp only [D_N, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hPlezB⟩, hp.2⟩
  have hDivMono :
      (∏ p ∈ (Finset.Icc 3 (singP N)).filter (fun p => Nat.Prime p ∧ p ∣ (2 * N)),
        (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≤
      ∏ p ∈ D_N, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    have hSplitD : (∏ p ∈ D_N, (((p : ℝ) - 1) / ((p : ℝ) - 2))) =
        (∏ p ∈ (Finset.Icc 3 (singP N)).filter (fun p => Nat.Prime p ∧ p ∣ (2 * N)),
          (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        ∏ p ∈ D_N \ (Finset.Icc 3 (singP N)).filter (fun p => Nat.Prime p ∧ p ∣ (2 * N)),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
      (Finset.prod_sdiff hSubDiv).symm.trans (mul_comm _ _)
    have hTailGe1 : (1 : ℝ) ≤
        ∏ p ∈ D_N \ (Finset.Icc 3 (singP N)).filter (fun p => Nat.Prime p ∧ p ∣ (2 * N)),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      calc
        (1 : ℝ) = ∏ _p ∈ D_N \ (Finset.Icc 3 (singP N)).filter (fun p => Nat.Prime p ∧ p ∣ (2 * N)),
            (1 : ℝ) := by simp
        _ ≤ _ := prod_le_prod_nonneg _ _ _ (fun _ _ => zero_le_one) (fun p hp => by
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1
          rw [one_le_div (by linarith)]; linarith)
    have hSubNN : 0 ≤ ∏ p ∈ (Finset.Icc 3 (singP N)).filter (fun p => Nat.Prime p ∧ p ∣ (2 * N)),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      exact div_nonneg (by linarith) (by linarith)
    rw [hSplitD]
    nlinarith
  have hAllPos : 0 ≤ ∏ p ∈ All_N, (1 - 1 / ((p : ℝ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hzB_le_B : (zB : ℝ) ≤ (N : ℝ) ^ ((17 : ℝ) / 100) := by
    have h1 : 1 ≤ ⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ := by omega
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg N) ((17 : ℝ) / 100))
    have hcast : (zB : ℝ) = (⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ : ℝ) - 1 := by
      dsimp [zB]; rw [Nat.cast_sub h1, Nat.cast_one]
    linarith
  have hlogzB_pos : 0 < Real.log (zB : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < zB by omega))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogzB_le : Real.log (zB : ℝ) ≤ ((17 : ℝ) / 100) * Real.log (N : ℝ) := by
    calc
      Real.log (zB : ℝ) ≤ Real.log ((N : ℝ) ^ ((17 : ℝ) / 100)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < zB by omega)) hzB_le_B
      _ = ((17 : ℝ) / 100) * Real.log (N : ℝ) := Real.log_rpow hNpos _
  have hTwDenPos : 0 < 2 * ∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime,
      (1 - 1 / (((p : ℝ) - 1) ^ 2)) :=
    mul_pos (by norm_num) (Dyadic2k.P3star.twinConstant_pos.trans_le (twinConstant_le_twinProd (singP N)))
  have hProdGe :
      (1 - ε) * (Real.exp (-Real.eulerMascheroniConstant) / (((17 : ℝ) / 100) * Real.log (N : ℝ))) *
        (2 * ∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) ≤
      ∏ p ∈ All_N, (1 - 1 / ((p : ℝ) - 1)) := by
    have hRat' := (lt_div_iff₀ hTwDenPos).mp hRat
    have hlogN_pos : 0 < ((17 : ℝ) / 100) * Real.log (N : ℝ) :=
      mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))
    have h1 : (1 - ε) * Real.exp (-Real.eulerMascheroniConstant) *
        (2 * ∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) ≤
        (((17 : ℝ) / 100) * Real.log (N : ℝ)) * ∏ p ∈ All_N, (1 - 1 / ((p : ℝ) - 1)) := by
      calc
        _ ≤ Real.log (zB : ℝ) * ∏ p ∈ All_N, (1 - 1 / ((p : ℝ) - 1)) := hRat'.le
        _ ≤ (((17 : ℝ) / 100) * Real.log (N : ℝ)) * ∏ p ∈ All_N, (1 - 1 / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hlogzB_le hAllPos
    rw [div_eq_mul_inv]
    calc
      (1 - ε) * (Real.exp (-Real.eulerMascheroniConstant) * (((17 : ℝ) / 100) * Real.log (N : ℝ))⁻¹) *
          (2 * ∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)))
          = ((1 - ε) * Real.exp (-Real.eulerMascheroniConstant) *
              (2 * ∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)))) /
            (((17 : ℝ) / 100) * Real.log (N : ℝ)) := by ring
      _ ≤ ∏ p ∈ All_N, (1 - 1 / ((p : ℝ) - 1)) := (div_le_iff₀ hlogN_pos).mpr (by linarith)
  have hDivNonneg : 0 ≤ ∏ p ∈ (Finset.Icc 3 (singP N)).filter (fun p => Nat.Prime p ∧ p ∣ (2 * N)),
      (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact div_nonneg (by linarith) (by linarith)
  rw [hRossEq]
  unfold singVal
  calc
    (1 - ε) * (Real.exp (-Real.eulerMascheroniConstant) / (((17 : ℝ) / 100) * Real.log (N : ℝ))) *
        (2 * (∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ (Finset.Icc 3 (singP N)).filter (fun p => Nat.Prime p ∧ p ∣ (2 * N)),
            (((p : ℝ) - 1) / ((p : ℝ) - 2))))
        = ((1 - ε) * (Real.exp (-Real.eulerMascheroniConstant) / (((17 : ℝ) / 100) * Real.log (N : ℝ))) *
            (2 * ∏ p ∈ (Finset.Icc 3 (singP N)).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)))) *
          (∏ p ∈ (Finset.Icc 3 (singP N)).filter (fun p => Nat.Prime p ∧ p ∣ (2 * N)),
            (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by ring
    _ ≤ (∏ p ∈ All_N, (1 - 1 / ((p : ℝ) - 1))) *
          (∏ p ∈ (Finset.Icc 3 (singP N)).filter (fun p => Nat.Prime p ∧ p ∣ (2 * N)),
            (((p : ℝ) - 1) / ((p : ℝ) - 2))) :=
      mul_le_mul_of_nonneg_right hProdGe hDivNonneg
    _ ≤ (∏ p ∈ All_N, (1 - 1 / ((p : ℝ) - 1))) *
          ∏ p ∈ D_N, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
      mul_le_mul_of_nonneg_left hDivMono hAllPos

/-- Product of odd primes `≤ R` not dividing `2 * N` and not equal to `p₁`. -/
def coprimeOddProd (N p₁ R : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 3 R).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N) ∧ p ≠ p₁), p

lemma coprimeOddProd_squarefree (N p₁ R : ℕ) : Squarefree (coprimeOddProd N p₁ R) := by
  unfold coprimeOddProd
  have hpr : ∀ p ∈ (Finset.Icc 3 R).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N) ∧ p ≠ p₁), p.Prime :=
    fun _ hp => (Finset.mem_filter.mp hp).2.1
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ (Finset.Icc 3 R).filter
    (fun p => p.Prime ∧ ¬ p ∣ (2 * N) ∧ p ≠ p₁), p)
  rwa [Nat.primeFactors_prod hpr] at h

lemma coprimeOddProd_not_two_dvd (N p₁ R : ℕ) : ¬ 2 ∣ coprimeOddProd N p₁ R := by
  intro h2
  have hprod0 : coprimeOddProd N p₁ R ≠ 0 := by
    unfold coprimeOddProd
    exact (Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.1.pos)).ne'
  have hpf : (coprimeOddProd N p₁ R).primeFactors =
      (Finset.Icc 3 R).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N) ∧ p ≠ p₁) :=
    Nat.primeFactors_prod (fun _ hp => (Finset.mem_filter.mp hp).2.1)
  have hmem : 2 ∈ (coprimeOddProd N p₁ R).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hprod0⟩
  rw [hpf] at hmem
  have h3 : 3 ≤ 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
  omega

lemma coprimeOddProd_prime_le (N p₁ R p : ℕ) (hp : p.Prime) (hd : p ∣ coprimeOddProd N p₁ R) :
    p ≤ R := by
  have hprod0 : coprimeOddProd N p₁ R ≠ 0 := by
    unfold coprimeOddProd
    exact (Finset.prod_pos (fun q hq => (Finset.mem_filter.mp hq).2.1.pos)).ne'
  have hpf : (coprimeOddProd N p₁ R).primeFactors =
      (Finset.Icc 3 R).filter (fun q => q.Prime ∧ ¬ q ∣ (2 * N) ∧ q ≠ p₁) :=
    Nat.primeFactors_prod (fun _ hq => (Finset.mem_filter.mp hq).2.1)
  have hmem : p ∈ (coprimeOddProd N p₁ R).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, hprod0⟩
  rw [hpf] at hmem
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2

lemma coprimeOddProd_coprime_two_mul (N p₁ R d : ℕ) (hp₁ : p₁.Prime)
    (hd : d ∣ coprimeOddProd N p₁ R) :
    d.Coprime (2 * N) ∧ d.Coprime p₁ := by
  have hprod0 : coprimeOddProd N p₁ R ≠ 0 := by
    unfold coprimeOddProd
    exact (Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.1.pos)).ne'
  have hpf : (coprimeOddProd N p₁ R).primeFactors =
      (Finset.Icc 3 R).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N) ∧ p ≠ p₁) :=
    Nat.primeFactors_prod (fun _ hp => (Finset.mem_filter.mp hp).2.1)
  constructor
  · apply Nat.coprime_of_dvd
    intro p hp hpd hp2N
    have hpmem : p ∈ (coprimeOddProd N p₁ R).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hd, hprod0⟩
    rw [hpf] at hpmem
    exact (Finset.mem_filter.mp hpmem).2.2.1 hp2N
  · apply Nat.coprime_of_dvd
    intro p hp hpd hpp1
    have hpmem : p ∈ (coprimeOddProd N p₁ R).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hd, hprod0⟩
    rw [hpf] at hpmem
    have hne := (Finset.mem_filter.mp hpmem).2.2.2
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hp₁).mp hpp1)

private lemma selberg_term_nonneg_of_odd {d : ℕ} (hodd : d.Coprime 2) :
    0 ≤ ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 2) := by
  apply Finset.prod_nonneg
  intro p hp
  have hpPr := Nat.prime_of_mem_primeFactors hp
  have hpDvd := Nat.dvd_of_mem_primeFactors hp
  have hpNe2 : p ≠ 2 := fun h => by
    rw [h] at hpDvd
    exact Nat.prime_two.not_dvd_one (hodd ▸ Nat.dvd_gcd hpDvd dvd_rfl)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have := hpPr.two_le
    exact_mod_cast (show 3 ≤ p by omega)
  exact div_nonneg zero_le_one (by linarith)

/-- Selberg normalizer lower bound when excluding odd primes dividing `2N` and `p₁`. -/
theorem selberg_coprime_normalizer_ge (A : Finset ℕ) (N p₁ R : ℕ) (hN : 1 ≤ N)
    (hp₁ : p₁.Prime) (hp₁2 : 2 < p₁) :
    Dyadic2k.P3star.selbergDenominator R ≤
      fullDivisorFactor N * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2)) *
        OAI.Problem337.SelbergOptimal.normalizer
          (Dyadic2k.P3star.shiftedPrimeSieve A (coprimeOddProd N p₁ R)
            (coprimeOddProd_squarefree N p₁ R) (coprimeOddProd_not_two_dvd N p₁ R)) R := by
  let Q := coprimeOddProd N p₁ R
  let f : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 2)
  let BadP : Finset ℕ := insert p₁ ((2 * N).primeFactors.filter (fun p => 2 < p))
  have hBadPrime : ∀ p ∈ BadP, p.Prime ∧ 2 < p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ⟨hp₁, hp₁2⟩
    · exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp').1,
        (Finset.mem_filter.mp hp').2⟩
  let BadProd : ℕ := ∏ p ∈ BadP, p
  have hBadProdPos : 0 < BadProd := Finset.prod_pos (fun p hp => (hBadPrime p hp).1.pos)
  have hBadPf : BadProd.primeFactors = BadP :=
    Nat.primeFactors_prod (fun p hp => (hBadPrime p hp).1)
  have hBadSq : Squarefree BadProd := by
    have h := Nat.squarefree_prod_primeFactors BadProd
    rwa [hBadPf] at h
  have hBadCop2 : BadProd.Coprime 2 := by
    apply Nat.coprime_of_dvd
    intro p hp hpB hp2
    have hpEq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    have hpmem : p ∈ BadP := hBadPf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpB, hBadProdPos.ne'⟩
    have := (hBadPrime p hpmem).2
    omega
  have hBadSum : (∑ d ∈ BadProd.divisors, f d) =
      ∏ p ∈ BadP, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    have h1 : (∑ d ∈ BadProd.divisors, f d) =
        ∑ s ∈ BadP.powerset, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 2) := by
      have hdiv : (∑ d ∈ BadProd.divisors, f d) =
          ∑ s ∈ BadProd.primeFactors.powerset, f (s.prod id) := by
        simpa only [Nat.divisors_filter_squarefree_of_squarefree hBadSq, Nat.factors_eq,
          List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
          (Nat.sum_divisors_filter_squarefree (f := f) hBadProdPos.ne')
      rw [hdiv, hBadPf]
      apply Finset.sum_congr rfl
      intro s hs
      have hsSub : s ⊆ BadP := Finset.mem_powerset.mp hs
      have hps : (s.prod id).primeFactors = s :=
        Nat.primeFactors_prod (fun p hp => (hBadPrime p (hsSub hp)).1)
      simp only [f, hps]
    rw [h1, ← Finset.prod_one_add]
    apply Finset.prod_congr rfl
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := (hBadPrime p hp).2
      exact_mod_cast (show 3 ≤ p by omega)
    field_simp [(by linarith : (p : ℝ) - 2 ≠ 0)]
    ring
  have hBadLe :
      (∏ p ∈ BadP, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≤
      fullDivisorFactor N * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2)) := by
    unfold fullDivisorFactor
    by_cases hmem : p₁ ∈ (2 * N).primeFactors.filter (fun p => 2 < p)
    · have hEq : BadP = (2 * N).primeFactors.filter (fun p => 2 < p) :=
        Finset.insert_eq_of_mem hmem
      rw [hEq]
      have hge1 : (1 : ℝ) ≤ ((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2) := by
        have hp3 : (3 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (show 3 ≤ p₁ by omega)
        rw [one_le_div (by linarith)]; linarith
      have hnn : 0 ≤ ∏ p ∈ (2 * N).primeFactors.filter (fun p => 2 < p),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
        apply Finset.prod_nonneg
        intro p hp
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          have := (Finset.mem_filter.mp hp).2
          exact_mod_cast (show 3 ≤ p by omega)
        exact div_nonneg (by linarith) (by linarith)
      nlinarith
    · rw [Finset.prod_insert hmem, mul_comm]
  rw [Dyadic2k.P3star.shiftedPrimeSieve_normalizer]
  let GoodD := Q.divisors.filter (fun d => d ≤ R)
  let AllD := (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ d.Coprime 2)
  have hQPos : 0 < Q := by
    unfold Q coprimeOddProd
    exact Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.1.pos)
  have hQPf : Q.primeFactors =
      (Finset.Icc 3 R).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N) ∧ p ≠ p₁) :=
    Nat.primeFactors_prod (fun _ hp => (Finset.mem_filter.mp hp).2.1)
  have hQCop2 : Q.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (coprimeOddProd_not_two_dvd N p₁ R)).symm
  have hSelEq : Dyadic2k.P3star.selbergDenominator R = ∑ d ∈ AllD, f d := by
    unfold Dyadic2k.P3star.selbergDenominator Dyadic2k.P3star.denominatorCoeff
    simp only [ArithmeticFunction.coe_mk, Finset.sum_filter, AllD, f, one_div]
  let split : ℕ → ℕ × ℕ := fun d => (d.gcd BadProd, d / d.gcd BadProd)
  have hSplitMem : ∀ d ∈ AllD, split d ∈ BadProd.divisors ×ˢ GoodD := by
    intro d hd
    obtain ⟨hdI, hdSq, hdCop2⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdR⟩ := Finset.mem_Icc.mp hdI
    let d₁ := d.gcd BadProd
    let d₂ := d / d₁
    have hd1_dvd_d : d₁ ∣ d := Nat.gcd_dvd_left d BadProd
    have hd1_dvd_B : d₁ ∣ BadProd := Nat.gcd_dvd_right d BadProd
    have hmul : d₁ * d₂ = d := Nat.mul_div_cancel' hd1_dvd_d
    have hd2_dvd_d : d₂ ∣ d := ⟨d₁, hmul.symm.trans (mul_comm d₁ d₂)⟩
    have hd2_sq : Squarefree d₂ := hdSq.squarefree_of_dvd hd2_dvd_d
    have hd2_le : d₂ ≤ R := (Nat.le_of_dvd (by omega) hd2_dvd_d).trans hdR
    have hd1_cop_d2 : d₁.Coprime d₂ := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hdSq)
    have hd2_dvd_Q : d₂ ∣ Q := by
      have hProdEq : ∏ p ∈ d₂.primeFactors, p = d₂ :=
        Nat.prod_primeFactors_of_squarefree hd2_sq
      rw [← hProdEq]
      have hSub : d₂.primeFactors ⊆ Q.primeFactors := by
        intro p hp
        have hpPr := Nat.prime_of_mem_primeFactors hp
        have hpD2 := Nat.dvd_of_mem_primeFactors hp
        have hpD := hpD2.trans hd2_dvd_d
        have hpLeR : p ≤ R := (Nat.le_of_dvd (by omega) hpD).trans hdR
        have hpNe2 : p ≠ 2 := fun h => by
          rw [h] at hpD
          exact Nat.prime_two.not_dvd_one (hdCop2 ▸ Nat.dvd_gcd hpD dvd_rfl)
        have hp3 : 3 ≤ p := by have := hpPr.two_le; omega
        have hpNotBad : ¬ p ∣ BadProd := by
          intro hpB
          have hpD1 : p ∣ d₁ := Nat.dvd_gcd hpD hpB
          exact hpPr.not_dvd_one (hd1_cop_d2 ▸ Nat.dvd_gcd hpD1 hpD2)
        have hpNot2N : ¬ p ∣ (2 * N) := by
          intro h2N
          have hpMemBad : p ∈ BadP := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hpPr, h2N, by omega⟩, by omega⟩)
          exact hpNotBad (Finset.dvd_prod_of_mem _ hpMemBad)
        have hpNeP1 : p ≠ p₁ := by
          intro hEq
          subst hEq
          exact hpNotBad (Finset.dvd_prod_of_mem _ (Finset.mem_insert_self _ _))
        rw [hQPf]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hpLeR⟩, hpPr, hpNot2N, hpNeP1⟩
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hSub).trans (Nat.prod_primeFactors_dvd Q)
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1_dvd_B, hBadProdPos.ne'⟩,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd2_dvd_Q, hQPos.ne'⟩, hd2_le⟩⟩
  have hSplitInj : Set.InjOn split AllD := by
    intro a _ b _ hab
    have h1 : a.gcd BadProd = b.gcd BadProd := congrArg Prod.fst hab
    have h2 : a / a.gcd BadProd = b / b.gcd BadProd := congrArg Prod.snd hab
    have ha := Nat.mul_div_cancel' (Nat.gcd_dvd_left a BadProd)
    have hb := Nat.mul_div_cancel' (Nat.gcd_dvd_left b BadProd)
    rw [← ha, ← hb, h2, h1]
  have hSplitMul : ∀ d ∈ AllD, f d = f (split d).1 * f (split d).2 := by
    intro d hd
    obtain ⟨hdI, hdSq, _⟩ := Finset.mem_filter.mp hd
    have hdPos : 0 < d := (Finset.mem_Icc.mp hdI).1
    let d₁ := d.gcd BadProd
    let d₂ := d / d₁
    have hmul : d₁ * d₂ = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d BadProd)
    have hd1ne : d₁ ≠ 0 := fun h => by rw [h, zero_mul] at hmul; omega
    have hd2ne : d₂ ≠ 0 := fun h => by rw [h, mul_zero] at hmul; omega
    have hcop : d₁.Coprime d₂ := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hdSq)
    have hpf : d.primeFactors = d₁.primeFactors ∪ d₂.primeFactors := by
      rw [← hmul, Nat.primeFactors_mul hd1ne hd2ne]
    have hdisj : Disjoint d₁.primeFactors d₂.primeFactors :=
      Nat.Coprime.disjoint_primeFactors hcop
    change ∏ p ∈ d.primeFactors, _ = (∏ p ∈ d₁.primeFactors, _) * (∏ p ∈ d₂.primeFactors, _)
    rw [hpf, Finset.prod_union hdisj]
  have hMain : (∑ d ∈ AllD, f d) ≤
      (∑ d₁ ∈ BadProd.divisors, f d₁) * (∑ d₂ ∈ GoodD, f d₂) := by
    calc
      (∑ d ∈ AllD, f d) = ∑ d ∈ AllD, f (split d).1 * f (split d).2 :=
        Finset.sum_congr rfl hSplitMul
      _ = ∑ x ∈ AllD.image split, f x.1 * f x.2 :=
        (Finset.sum_image (f := fun x : ℕ × ℕ => f x.1 * f x.2) hSplitInj).symm
      _ ≤ ∑ x ∈ BadProd.divisors ×ˢ GoodD, f x.1 * f x.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
          exact hSplitMem d hd
        · intro x hx _
          obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
          have h1 : x.1.Coprime 2 := hBadCop2.coprime_dvd_left (Nat.dvd_of_mem_divisors hx1)
          have h2 : x.2.Coprime 2 := hQCop2.coprime_dvd_left
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx2).1)
          exact mul_nonneg (selberg_term_nonneg_of_odd h1) (selberg_term_nonneg_of_odd h2)
      _ = (∑ d₁ ∈ BadProd.divisors, f d₁) * (∑ d₂ ∈ GoodD, f d₂) := by
        rw [Finset.sum_product, ← Finset.sum_mul_sum]
  have hGoodNN : 0 ≤ ∑ d₂ ∈ GoodD, f d₂ := by
    apply Finset.sum_nonneg
    intro d₂ hd₂
    exact selberg_term_nonneg_of_odd
      (hQCop2.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1))
  rw [hSelEq]
  refine hMain.trans ?_
  rw [hBadSum]
  exact mul_le_mul_of_nonneg_right hBadLe hGoodNN

private lemma log_1494_div_1394_lt :
    Real.log ((1494 : ℝ) / 1394) + (100 : ℝ) / 6806 < (83973 : ℝ) / 1000000 := by
  have hEq : (1494 : ℝ) / 1394 = (1 + (50 : ℝ) / 1444) / (1 - (50 : ℝ) / 1444) := by norm_num
  have h := Dyadic2k.P3star.log_le_atanh_bound ((50 : ℝ) / 1444) (by norm_num) (by norm_num)
  rw [← hEq] at h
  linarith

/-- Weighted reciprocal prime sum over `p₁ ∈ [N^{17/100}, N^{9/50})`. -/
theorem skew_prime_band_weight_sum_eventually_le :
    ∀ᶠ N : ℕ in atTop,
      ∑ p₁ ∈ (Finset.Icc 2 (2 * N)).filter
          (fun p₁ : ℕ => p₁.Prime ∧ (N : ℝ) ^ ((17 : ℝ) / 100) ≤ (p₁ : ℝ) ∧
            (p₁ : ℝ) < (N : ℝ) ^ ((9 : ℝ) / 50)),
        ((p₁ : ℝ) * (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ)) ^ 2)⁻¹ ≤
      (8401 : ℝ) / 100000 := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (Dyadic2k.P3star.primeCounting_eventually_le ((1 : ℝ) / 10000) (by norm_num))
  have hPowLo := (tendsto_rpow_atTop (show (0 : ℝ) < 17 / 100 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hPowLo.eventually_ge_atTop (max X₀ 1000000),
    hLog.eventually_ge_atTop 1000000, eventually_ge_atTop (16 : ℕ)] with N hLo hLogBig hN16
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  let ell : ℝ := Real.log (N : ℝ)
  have hell : 1000000 ≤ ell := hLogBig
  have hell0 : 0 < ell := by linarith
  let L : ℝ := (N : ℝ) ^ ((17 : ℝ) / 100)
  let U : ℝ := (N : ℝ) ^ ((9 : ℝ) / 50)
  have hLX : max X₀ 1000000 ≤ L := hLo
  have hL1 : 1 < L := by linarith [le_max_right X₀ 1000000]
  have hLU : L ≤ U := Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have hlogL : Real.log L = ((17 : ℝ) / 100) * ell := by
    dsimp [L, ell]; rw [Real.log_rpow hNpos]
  have hlogU : Real.log U = ((9 : ℝ) / 50) * ell := by
    dsimp [U, ell]; rw [Real.log_rpow hNpos]
  let V : ℝ → ℝ := fun x => 1 - Real.log x / ell
  let F : ℝ → ℝ := fun x => (x * (V x) ^ 2)⁻¹
  let D : ℝ → ℝ := fun x => (V x - 2 / ell) / (x ^ 2 * (V x) ^ 3)
  let g : ℝ → ℝ := fun x => (x * Real.log x * (V x) ^ 2)⁻¹
  have hxpos {x : ℝ} (hx : x ∈ Set.Icc L U) : 0 < x := by linarith [hx.1]
  have hlogx {x : ℝ} (hx : x ∈ Set.Icc L U) : 0 < Real.log x := Real.log_pos (hL1.trans_le hx.1)
  have hVbounds {x : ℝ} (hx : x ∈ Set.Icc L U) : (41 : ℝ) / 50 ≤ V x ∧ V x ≤ (83 : ℝ) / 100 := by
    have hl1 : Real.log L ≤ Real.log x := Real.log_le_log (by linarith) hx.1
    have hl2 : Real.log x ≤ Real.log U := Real.log_le_log (hxpos hx) hx.2
    rw [hlogL] at hl1
    rw [hlogU] at hl2
    have hd1 : (17 : ℝ) / 100 ≤ Real.log x / ell := (le_div_iff₀ hell0).mpr hl1
    have hd2 : Real.log x / ell ≤ (9 : ℝ) / 50 := (div_le_iff₀ hell0).mpr hl2
    dsimp [V]
    exact ⟨by linarith, by linarith⟩
  have hVpos {x : ℝ} (hx : x ∈ Set.Icc L U) : 0 < V x := by linarith [(hVbounds hx).1]
  have hFderiv : ∀ x ∈ Set.Icc L U, HasDerivAt F (-(D x)) x := by
    intro x hx
    have hx0 := (hxpos hx).ne'
    have hV0 := (hVpos hx).ne'
    have hdV : HasDerivAt V (-(x * ell)⁻¹) x := by
      have h1 := ((Real.hasDerivAt_log hx0).div_const ell).const_sub 1
      convert h1 using 1
      field_simp [hx0, hell0.ne']
    have hdV2 : HasDerivAt (fun t => (V t) ^ 2) (2 * V x * (-(x * ell)⁻¹)) x := by
      have h := hdV.pow 2
      convert h using 1
      ring
    have hdProd : HasDerivAt (fun t => t * (V t) ^ 2)
        (1 * (V x) ^ 2 + x * (2 * V x * (-(x * ell)⁻¹))) x :=
      (hasDerivAt_id x).mul hdV2
    have hinv := hdProd.inv (mul_ne_zero hx0 (pow_ne_zero 2 hV0))
    convert hinv using 1
    dsimp [D]
    field_simp [hx0, hV0, hell0.ne']
    ring
  have hDcont : ContinuousOn D (Set.Icc L U) := by
    have hlogC : ContinuousOn Real.log (Set.Icc L U) := fun x hx =>
      (Real.continuousAt_log (hxpos hx).ne').continuousWithinAt
    have hVC : ContinuousOn V (Set.Icc L U) := continuousOn_const.sub (hlogC.div_const ell)
    exact (hVC.sub continuousOn_const).div
      ((continuousOn_id.pow 2).mul (hVC.pow 3))
      (fun x hx => mul_ne_zero (pow_ne_zero 2 (hxpos hx).ne') (pow_ne_zero 3 (hVpos hx).ne'))
  have hD0 : ∀ x ∈ Set.Icc L U, 0 ≤ D x := by
    intro x hx
    have hVb := (hVbounds hx).1
    have h2e : 2 / ell ≤ (1 : ℝ) / 100 := by
      rw [div_le_div_iff₀ hell0 (by norm_num)]
      linarith
    have hnum : 0 ≤ V x - 2 / ell := by linarith
    have hden : 0 < x ^ 2 * (V x) ^ 3 := mul_pos (sq_pos_of_pos (hxpos hx)) (pow_pos (hVpos hx) 3)
    exact div_nonneg hnum hden.le
  have hgCont : ContinuousOn g (Set.Icc L U) := by
    have hlogC : ContinuousOn Real.log (Set.Icc L U) := fun x hx =>
      (Real.continuousAt_log (hxpos hx).ne').continuousWithinAt
    have hVC : ContinuousOn V (Set.Icc L U) := continuousOn_const.sub (hlogC.div_const ell)
    exact ((continuousOn_id.mul hlogC).mul (hVC.pow 2)).inv₀ fun x hx =>
      mul_ne_zero (mul_ne_zero (hxpos hx).ne' (hlogx hx).ne') (pow_ne_zero 2 (hVpos hx).ne')
  have hgInt : IntervalIntegrable g volume L U := hgCont.intervalIntegrable_of_Icc hLU
  have hdom : ∀ x ∈ Set.Icc L U, D x * (x / Real.log x) ≤ g x := by
    intro x hx
    have hx0 := hxpos hx
    have hl0 := hlogx hx
    have hV0 := hVpos hx
    have hDle : D x ≤ V x / (x ^ 2 * (V x) ^ 3) := by
      apply div_le_div_of_nonneg_right _ (mul_pos (sq_pos_of_pos hx0) (pow_pos hV0 3)).le
      have : 0 < 2 / ell := div_pos (by norm_num) hell0
      linarith
    calc
      D x * (x / Real.log x) ≤ (V x / (x ^ 2 * (V x) ^ 3)) * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right hDle (div_nonneg hx0.le hl0.le)
      _ = g x := by
        dsimp [g]
        field_simp [hx0.ne', hl0.ne', hV0.ne']
  have hEval : (∫ t in L..U, g t) = Real.log ((1494 : ℝ) / 1394) + (100 : ℝ) / 6806 := by
    let G : ℝ → ℝ := fun t => Real.log (Real.log t) - Real.log (ell - Real.log t) + ell / (ell - Real.log t)
    have hGderiv : ∀ t ∈ Set.uIcc L U, HasDerivAt G (g t) t := by
      intro t ht
      rw [Set.uIcc_of_le hLU] at ht
      have ht0 := (hxpos ht).ne'
      have hlt0 := (hlogx ht).ne'
      have hsubPos : 0 < ell - Real.log t := by
        have hV := (hVbounds ht).1
        have h1 : Real.log t / ell ≤ (9 : ℝ) / 50 := by dsimp [V] at hV; linarith
        have h2 : Real.log t ≤ ((9 : ℝ) / 50) * ell := (div_le_iff₀ hell0).mp h1
        linarith
      have hsub0 := hsubPos.ne'
      have h1 : HasDerivAt (fun x => Real.log (Real.log x)) (t⁻¹ / Real.log t) t :=
        (Real.hasDerivAt_log ht0).log hlt0
      have hsubD : HasDerivAt (fun x => ell - Real.log x) (-t⁻¹) t :=
        (Real.hasDerivAt_log ht0).const_sub ell
      have h2 : HasDerivAt (fun x => Real.log (ell - Real.log x)) ((-t⁻¹) / (ell - Real.log t)) t :=
        hsubD.log hsub0
      have h3 : HasDerivAt (fun x => ell / (ell - Real.log x))
          (ell * (-(-t⁻¹) / (ell - Real.log t) ^ 2)) t := by
        simpa [div_eq_mul_inv] using (hsubD.inv hsub0).const_mul ell
      have hall := (h1.sub h2).add h3
      convert hall using 1
      dsimp [g, V]
      have hVeq : 1 - Real.log t / ell = (ell - Real.log t) / ell := by
        field_simp [hell0.ne']
      rw [hVeq]
      field_simp [ht0, hlt0, hsub0, hell0.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv hgInt]
    dsimp [G]
    rw [hlogU, hlogL]
    have h1 : ell - ((9 : ℝ) / 50) * ell = ((41 : ℝ) / 50) * ell := by ring
    have h2 : ell - ((17 : ℝ) / 100) * ell = ((83 : ℝ) / 100) * ell := by ring
    rw [h1, h2]
    rw [Real.log_mul (by norm_num) hell0.ne', Real.log_mul (by norm_num) hell0.ne',
      Real.log_mul (by norm_num) hell0.ne', Real.log_mul (by norm_num) hell0.ne']
    have hdiv1 : ell / (((41 : ℝ) / 50) * ell) = (50 : ℝ) / 41 := by
      field_simp [hell0.ne']
    have hdiv2 : ell / (((83 : ℝ) / 100) * ell) = (100 : ℝ) / 83 := by
      field_simp [hell0.ne']
    rw [hdiv1, hdiv2]
    have hlogComb : Real.log ((9 : ℝ) / 50) - Real.log ((41 : ℝ) / 50) -
        (Real.log ((17 : ℝ) / 100) - Real.log ((83 : ℝ) / 100)) =
        Real.log ((1494 : ℝ) / 1394) := by
      rw [← Real.log_div (by norm_num) (by norm_num),
        ← Real.log_div (by norm_num) (by norm_num),
        ← Real.log_div (by norm_num) (by norm_num)]
      congr 1
      norm_num
    linarith
  have hWeighted := Dyadic2k.P3star.primeInterval_weighted_le hL1 hLU (by norm_num)
    hFderiv ⟨by dsimp [F]; positivity, by dsimp [F]; positivity⟩ hDcont hD0 hgInt hdom
    (fun x hx => hX₀ x ((le_max_left X₀ 1000000).trans (hLX.trans hx.1)))
  rw [hEval] at hWeighted
  have hEndBound : F U * (U / Real.log U) ≤ (1 : ℝ) / 100000 := by
    have hVU : V U = (41 : ℝ) / 50 := by
      dsimp [V]; rw [hlogU]; field_simp [hell0.ne']; ring
    have hUpos : 0 < U := hxpos ⟨hLU, le_rfl⟩
    dsimp [F]
    rw [hVU, hlogU]
    have hEq : (U * ((41 : ℝ) / 50) ^ 2)⁻¹ * (U / (((9 : ℝ) / 50) * ell)) =
        (1 : ℝ) / (((41 : ℝ) / 50) ^ 2 * ((9 : ℝ) / 50) * ell) := by
      field_simp [hUpos.ne', hell0.ne']
    rw [hEq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let S := (Finset.Icc 2 (2 * N)).filter
    (fun p₁ : ℕ => p₁.Prime ∧ L ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) < U)
  have hSub : S ⊆ insert ⌊L⌋₊ (Dyadic2k.P3star.primeInterval ⌊L⌋₊ ⌊U⌋₊) := by
    intro p₁ hp₁
    obtain ⟨_, hpPr, hpLo, hpHi⟩ := Finset.mem_filter.mp hp₁
    by_cases heq : p₁ = ⌊L⌋₊
    · exact Finset.mem_insert.mpr (Or.inl heq)
    · apply Finset.mem_insert_of_mem
      have hgt : ⌊L⌋₊ < p₁ := by
        have hle : ⌊L⌋₊ ≤ p₁ := Nat.floor_le_of_le hpLo
        omega
      have hleU : p₁ ≤ ⌊U⌋₊ := Nat.le_floor hpHi.le
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hleU⟩, hpPr⟩
  have hSingle : (if ⌊L⌋₊ ∈ S then F ⌊L⌋₊ else 0) ≤ (1 : ℝ) / 100000 := by
    split_ifs with hmem
    · obtain ⟨_, _, hLle, hLltU⟩ := Finset.mem_filter.mp hmem
      have hflIcc : (⌊L⌋₊ : ℝ) ∈ Set.Icc L U := ⟨hLle, hLltU.le⟩
      have hVfl : (41 : ℝ) / 50 ≤ V (⌊L⌋₊ : ℝ) := (hVbounds hflIcc).1
      have hflBig : (1000000 : ℝ) ≤ (⌊L⌋₊ : ℝ) :=
        (le_max_right X₀ 1000000).trans (hLX.trans hLle)
      dsimp [F]
      have hprod : (100000 : ℝ) ≤ (⌊L⌋₊ : ℝ) * (V (⌊L⌋₊ : ℝ)) ^ 2 := by
        have hsq : ((41 : ℝ) / 50) ^ 2 ≤ (V (⌊L⌋₊ : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hVfl 2
        nlinarith
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    · norm_num
  have hSumSplit : (∑ p₁ ∈ S, F p₁) ≤
      (if ⌊L⌋₊ ∈ S then F ⌊L⌋₊ else 0) +
      ∑ p₁ ∈ Dyadic2k.P3star.primeInterval ⌊L⌋₊ ⌊U⌋₊, F p₁ := by
    have hDisj : ⌊L⌋₊ ∉ Dyadic2k.P3star.primeInterval ⌊L⌋₊ ⌊U⌋₊ := by
      intro hm
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
      omega
    calc
      (∑ p₁ ∈ S, F p₁)
          = ∑ p₁ ∈ S.filter (fun p => p = ⌊L⌋₊), F p₁ +
            ∑ p₁ ∈ S.filter (fun p => p ≠ ⌊L⌋₊), F p₁ :=
        (Finset.sum_filter_add_sum_filter_not S (fun p => p = ⌊L⌋₊) (fun p => F (p : ℝ))).symm
      _ ≤ (if ⌊L⌋₊ ∈ S then F ⌊L⌋₊ else 0) +
            ∑ p₁ ∈ Dyadic2k.P3star.primeInterval ⌊L⌋₊ ⌊U⌋₊, F p₁ := by
        apply add_le_add
        · by_cases hmem : ⌊L⌋₊ ∈ S
          · have hfeq : S.filter (fun p => p = ⌊L⌋₊) = {⌊L⌋₊} := by
              ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hmem, rfl⟩⟩
            rw [hfeq, Finset.sum_singleton, ite_eq_left hmem]
          · have hfeq : S.filter (fun p => p = ⌊L⌋₊) = ∅ := by
              ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              rintro hp rfl; exact hmem hp
            rw [hfeq, Finset.sum_empty, ite_eq_right hmem]
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨hpS, hpNe⟩ := Finset.mem_filter.mp hp
            rcases Finset.mem_insert.mp (hSub hpS) with rfl | hp'
            · exact (hpNe rfl).elim
            · exact hp'
          · intro p _ _
            dsimp [F]; positivity
  have hLogNum := log_1494_div_1394_lt
  change (∑ p₁ ∈ S, F p₁) ≤ (8401 : ℝ) / 100000
  linarith

end
end Conjectures.Goldbach.ExploreCentralWindowType2

