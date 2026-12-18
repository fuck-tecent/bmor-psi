import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesFinish
import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesMassBound
import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesRayBridge
import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesAPSumBridge
import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesAPNoncoprime

open Polynomial FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical

namespace FHayes

def RayCharBound : Prop :=
  ∀ (m : Poly), m.Monic → ∀ (n : ℕ), 0 < n →
    ∀ χ : ((AdjoinRoot m)ˣ × unitsAt K 1) →* ℂˣ, χ ≠ 1 →
      ‖mixedLambdaAt K m 1 n χ‖ ≤
        (m.natDegree : ℝ) * Real.sqrt ((3 : ℝ) ^ n)

theorem raw_ap_bound_of_charBound (H : RayCharBound) : RawAPBound := by
  classical
  intro n m a hn hm _hd
  have hn' : 0 < n := by omega
  let S : ℝ := ∑ F ∈ (monicSet3 n).filter (fun F => m ∣ F - a), lamFake n F
  by_cases ha : IsCoprime a m
  · let : Finite (AdjoinRoot m) :=
      Finite.of_equiv (Fin m.natDegree → K)
        (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv.symm
    let : Fintype (AdjoinRoot m)ˣ := Fintype.ofFinite _
    let G := (AdjoinRoot m)ˣ × unitsAt K 1
    let A : ℂ := ∑ p ∈ goodDegree K m n,
      if mixedRayAt K 1 m p = (residueUnit K a m ha, 1) then
        (polyMangoldt K p.val : ℂ) else 0
    have hmass : ‖A - (3 : ℂ) ^ n / (Fintype.card G : ℂ)‖ ≤
        (m.natDegree : ℝ) * Real.sqrt ((3 : ℝ) ^ n) + m.natDegree := by
      simpa only [A, G, K, ZMod.card, Nat.cast_ofNat] using
        ray_class_mass_bound K m hm 1 n hn' (residueUnit K a m ha, 1)
          ((m.natDegree : ℝ) * Real.sqrt ((3 : ℝ) ^ n))
          (by positivity) (H m hm n hn')
    have hcard : (Fintype.card G : ℂ) = 3 * (phiM m : ℂ) := by
      have h := card_mixedRay_vecSet3 m hm
      rw [Nat.card_eq_fintype_card] at h
      change (Fintype.card G : ℂ) =
        3 * ((((HayesSets.vecSet3 m.natDegree).filter (fun p => IsCoprime p m)).card : ℝ) : ℂ)
      exact_mod_cast h
    have hsum : (S : ℂ) = 3 * A := by
      simpa only [S, A, Complex.ofReal_sum] using coprime_ap_sum_complex n m a hn' ha
    have hid : ((S - (3 : ℝ) ^ n * (1 / phiM m) : ℝ) : ℂ) =
        3 * (A - (3 : ℂ) ^ n / (Fintype.card G : ℂ)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_div, Complex.ofReal_one, hsum, hcard]
      norm_num only [Complex.ofReal_ofNat]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have hscaled : ‖(3 : ℂ) * (A - (3 : ℂ) ^ n / (Fintype.card G : ℂ))‖ ≤
        3 * ((m.natDegree : ℝ) * Real.sqrt ((3 : ℝ) ^ n) + m.natDegree) := by
      rw [norm_mul]
      norm_num only [Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left hmass (by norm_num)
    rw [← hid, Complex.norm_real, Real.norm_eq_abs] at hscaled
    change |S - (3 : ℝ) ^ n * (if IsCoprime a m then 1 / phiM m else 0)| ≤ _
    rw [ite_eq_left ha]
    nlinarith [hscaled]
  · obtain ⟨h0, hle⟩ := noncoprime_ap_bounds n hn' m a hm ha
    change 0 ≤ S at h0
    change S ≤ 3 * (m.natDegree : ℝ) at hle
    change |S - (3 : ℝ) ^ n * (if IsCoprime a m then 1 / phiM m else 0)| ≤ _
    rw [ite_eq_right ha, mul_zero, sub_zero, abs_of_nonneg h0]
    have hnonneg : 0 ≤ 3 * (m.natDegree : ℝ) * Real.sqrt ((3 : ℝ) ^ n) := by positivity
    linarith


end FHayes
