import Mathlib
import Main
import Conjectures.Goldbach.Ogp00Additive
import Conjectures.Goldbach.Ogp00Piltz.ShiftedPiltzDivisorEPS

open AllScalesEPSElliott

def PiltzLimit461 : Prop := by
  classical
  exact ∀ k h l : ℕ, 2 ≤ k → 1 ≤ h → 1 ≤ l → ∀ b : ℤ,
    let f := fun e : ℕ => Nat.choose (e+k-1) (k-1)
    let trunc := fun m n : ℕ => ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, f (if p^m ∣ n then m else n.factorization p)
    let core := fun z : ℕ => z / k^(padicValNat k z)
    let ok := fun n : ℕ => Int.ModEq (l : ℤ) n b
    let prob := fun m : ℕ =>
      let M := l*(Nat.factorial m)^m
      let S := (Finset.Icc 1 M).filter (fun n => ok n ∧ core (trunc m n) = core (trunc m (n+h)))
      (l : ℝ)*S.card/M
    Filter.Tendsto prob Filter.atTop (nhds (cPiltzShiftAP k h l b))

theorem tail461 (hlim461 : PiltzLimit461) : (by
  classical
  exact
    ∀ k h l : ℕ, 2 ≤ k → 1 ≤ h → 1 ≤ l →
    let f := fun e : ℕ => Nat.choose (e+k-1) (k-1)
    let D := fun n : ℕ => ∏ p ∈ n.primeFactors, f (n.factorization p)
    let trunc := fun m n : ℕ => ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, f (if p^m ∣ n then m else n.factorization p)
    let core := fun z : ℕ => z / k^(padicValNat k z)
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℤ,
    let ok := fun n : ℕ => Int.ModEq (l : ℤ) n b
    let prob := fun m : ℕ =>
      let M := l*(Nat.factorial m)^m
      let S := (Finset.Icc 1 M).filter (fun n => ok n ∧ core (trunc m n) = core (trunc m (n+h)))
      (l : ℝ)*S.card/M
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ Filter.Tendsto prob Filter.atTop (nhds c) ∧
    ∃ N : ℝ, ∀ X : ℝ, N ≤ X →
    let U := Real.log (Real.log X)
    let S := (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => ok n ∧ D n = D (n+h))
    |(l : ℝ)*S.card/X - c/(2*Real.sqrt (Real.pi*U))| ≤ K/U^(5/8 : ℝ)) := by

  classical
  intro k h l hk hh hl f D trunc core
  have hraw := all_scales_shifted_ap_piltz_divisor
      (AllScalesEPSElliott.Community.modFiveThetaInput_of_community
        Conjectures.Erdos.EpsModFiveTheta)
      (AllScalesEPSElliott.Community.colemanVKPrimeSumInput_of_community
        Conjectures.Erdos.EpsColemanVkPrimeSum)
      (AllScalesEPSElliott.Community.mrtShortExponentialInput_of_community
        Conjectures.Erdos.EpsMrtShortExponential)
      (AllScalesEPSElliott.Community.oai007Input_of_wordwiseTrace
        Conjectures.Erdos.EpsOai007WordwiseTrace)
      k h l hk hh hl
  choose K hp hbound using fun b => (hraw b).2.2
  let B := Finset.Ico (0:ℤ) (l:ℤ)
  let T := 1 + ∑ z ∈ B, K z
  have hs : 0 ≤ ∑ z ∈ B, K z := Finset.sum_nonneg fun z _ => (hp z).le
  refine ⟨T, by unfold T; positivity, ?_⟩
  intro b ok prob
  let z := b % (l:ℤ)
  have hl' : 0 < (l:ℤ) := by exact_mod_cast (show 0 < l from hl)
  have hz : z ∈ B := Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hl'.ne', Int.emod_lt_of_pos _ hl'⟩
  have ht : K z ≤ T := (Finset.single_le_sum (f := K) (fun i _ => (hp i).le) hz).trans
    (le_add_of_nonneg_left zero_le_one)
  have hok : ok = (fun n : ℕ => Int.ModEq (l:ℤ) n z) := by
    funext n
    dsimp only [ok,z,Int.ModEq]
    rw [Int.emod_emod]
  refine ⟨cPiltzShiftAP k h l z,(hraw z).1,(hraw z).2.1,?_,?_⟩
  · dsimp only [prob]
    apply Filter.Tendsto.congr' _ (hlim461 k h l hk hh hl z)
    filter_upwards with m
    dsimp only
    congr 4
    apply Finset.filter_congr
    intro n hn
    rw [congrFun hok n]
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hbound z)
  refine ⟨max N (Real.exp 1),?_⟩
  intro X hX U S
  have hU : 0 ≤ U := Real.log_nonneg (by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hX))
  have hc : S.card = countEqPiltzAPShift k h l z X := by
    unfold countEqPiltzAPShift
    apply congrArg Finset.card
    dsimp only [S]
    refine Finset.filter_congr fun n hn => ?_
    rw [congrFun hok n]
    have hn' := (Finset.mem_Icc.mp hn).1
    simp only [piltzDivisor,ite_eq_right (show n ≠ 0 by omega),
      ite_eq_right (show n+h ≠ 0 by omega),D,f]
  rw [hc,mul_div_right_comm]
  exact (hN X ((le_max_left _ _).trans hX)).trans
    (div_le_div_of_nonneg_right ht (Real.rpow_nonneg hU _))
