import Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits.Fourier.NonprincipalSmoothShortMeanPrimeBand

/- Adapted from NPBand.center_total and NPBand.main in
   SmoothTriplesAllTwelveResidueSmoothPairLimits.Fourier.NonprincipalSmoothShortMeanPrimeBand.
   The distance estimate uses only primes up to the square root. We keep its
   original scale X and change the argument of the smooth cutoff alone. -/

open Filter MeasureTheory Real NPBand
open scoped Interval

namespace OrdinaryTailInput

private theorem center_le {Z : ℝ} (hz : 0 < Z) (Y H c : ℝ) (hc : |c| ≤ 1) (f : ℕ → ℂ) :
    total (fun n => ((smooth Y n - c : ℝ) : ℂ) * f n) Z H ≤
      total (cut Y f) Z H + total f Z H := by
  let g := fun n => ((smooth Y n - c : ℝ) : ℂ) * f n
  have hi := window_int hz (cut Y f) H
  have hj := window_int hz f H
  unfold total
  rw [← intervalIntegral.integral_add hi hj]
  refine intervalIntegral.integral_mono_on (by linarith)
    (window_int hz g H) (hi.add hj) ?_
  intro x _
  have he : window g H x = window (cut Y f) H x - (c:ℂ) * window f H x := by
    unfold window
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro n _
    dsimp only [g]
    rw [Complex.ofReal_sub, sub_mul]
    rfl
  change ‖window g H x‖ ≤ _
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

theorem nonprincipal (a : ℝ) (ha : 25/28 ≤ a) (ha' : a < 1) : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    let s : ℝ := 1 + Real.log a
    let f : ℕ → ℝ := fun n =>
      if n ∈ Nat.smoothNumbers (⌊X ^ a⌋₊ + 1) then 1 else 0
    let a : ℕ → ℂ := fun n => ((f n - s : ℝ) : ℂ) * χ (n : ZMod q)
    (∫ t in Z..2*Z, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n‖) ≤
      C * Z * H * (Real.log H) ^ (-4/5 : ℝ)) := by
  classical
  have variance : ∃ V : ℝ, 0 < V ∧ Variance V :=
    Conjectures.Erdos.EpsMrtL2ShortVariance
  have halasz : ∃ B : ℝ, 0 < B ∧ Halasz B :=
    Conjectures.Erdos.EpsMrtHalaszBound
  have coleman : ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop, Coleman A Y :=
    Conjectures.Erdos.EpsColemanVkPrimeSum
  have mertens : Mertens := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have hcenter : |1 + log a| ≤ 1 := by
    have hlow := Real.log_le_log (by norm_num : (0:ℝ) < 2⁻¹) (show (2:ℝ)⁻¹ ≤ a by linarith)
    rw [Real.log_inv] at hlow
    have hup := Real.log_le_log (by linarith : 0 < a) ha'.le
    rw [Real.log_one] at hup
    rw [abs_le]
    constructor <;> linarith [Real.log_two_lt_d9]
  obtain ⟨V, hv, hvar⟩ := variance
  obtain ⟨B, hb, hhal⟩ := halasz
  obtain ⟨A, hA, hc⟩ := coleman
  obtain ⟨K, hk, hm⟩ := mass_bound mertens
  refine ⟨2*(26*V+6*B+3), by positivity, ?_⟩
  have hs : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (100:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (100*(K+A+1))),
    bottom_tendsto.eventually (eventually_ge_atTop 10), hs.eventually hc]
    with X hx hl hll hbottom hC
  change 100*(K+A+1) ≤ log (log X) at hll
  intro Z H hz hnear hh hshort q hq hq' χ hχ
  let R := (log H) ^ (4/5 : ℝ)
  have s : Scale X Z H R := scale_of hx hl (by linarith) hz hnear hh hshort
  have hg := mass_gap hk hA hm hx hl hll hbottom s.small
  have hf := charGood χ
  let Y := (X ^ a)^2
  have hy : √Y = X ^ a := Real.sqrt_sq (Real.rpow_nonneg (by linarith : 0 ≤ X) a)
  have hXY : √X ≤ √Y := by
    rw [hy, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hf' := cutGood hf Y
  have h1 := far_of s hC hg hq hq' hχ hf (fun _ _ => rfl)
  have h2 : Far Z R (cut Y (charSeq χ)) := by
    apply far_of s hC hg hq hq' hχ hf'
    intro p hp
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp (primes_mono hXY hp)
    have hm' := Nat.mem_smoothNumbers_of_lt hp.pos (Nat.lt_succ_of_le hle)
    simp [cut, smooth, hm']
  have hsum := add_le_add (short_bound s hb hhal hv hvar hf' h2)
    (short_bound s hb hhal hv hvar hf h1)
  have bound := (center_le hz Y H (1 + log a) hcenter (charSeq χ)).trans hsum
  simp only [total, window, smooth, hy, charSeq] at bound
  refine bound.trans (le_of_eq ?_)
  rw [show (-4/5:ℝ) = -(4/5) by ring, Real.rpow_neg (by linarith [s.logH] : 0 ≤ log H)]
  unfold R
  ring

end OrdinaryTailInput
