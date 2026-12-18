import Conjectures.Oeis.A064413AboveDiagonalDensity.Frontier
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Conjectures.Oeis.A064413AboveDiagonalDensity.IntervalCounts
import Conjectures.Oeis.A064413AboveDiagonalDensity.LargeValues
import Mathlib.NumberTheory.LSeries.WeakPNT
import Conjectures.Oeis.A064413AboveDiagonalDensity.MissingValues

/-
Port to 4.36.0 from Peter Graham, The second-order asymptotic of the EKG sequence,
v7, https://doi.org/10.5281/zenodo.24382514 . New material under Apache-2.0.
https://www.apache.org/licenses/LICENSE-2.0
Changed module boundaries, dependencies, tactic settings and proofs for this port.
G marks source modules by Peter Graham.
-/

-- G  EKG.EndpointAnalytics
section
namespace EKG.CanonicalEndpoint

open Real Filter Asymptotics
open scoped Topology

theorem endpoint_logRate_tendsto : Tendsto EKG.logRate atTop atTop := by
  obtain ⟨C, hC, hb⟩ := EKG.sqrt_isBigO_logRate.exists_pos
  apply tendsto_atTop_mono' atTop ?_
    (Real.tendsto_sqrt_atTop.atTop_div_const hC)
  filter_upwards [hb.bound, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hb' : Real.sqrt x ≤ C * EKG.logRate x := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x),
      abs_of_nonneg (EKG.logRate_nonneg hx1)] using hx
  exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hb')

theorem endpoint_shift_time_equivalent (j : ℕ) :
    (fun n : ℕ => ((n - j : ℕ) : ℝ) + 1) ~[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  have h := (IsEquivalent.refl : (fun n : ℕ => (n : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ))).add_const_of_norm_tendsto_atTop
      (c := 1 - (j : ℝ))
      (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)
  apply h.congr_left
  filter_upwards [eventually_ge_atTop j] with n hn
  simp only [Nat.cast_sub hn]
  ring

theorem endpoint_shift_logRate_equivalent (j : ℕ) :
    (fun n : ℕ => EKG.logRate (((n-j : ℕ) : ℝ) + 1)) ~[atTop]
      (fun n : ℕ => EKG.logRate (n : ℝ)) := by
  unfold EKG.logRate
  convert! (endpoint_shift_time_equivalent j).div
      ((endpoint_shift_time_equivalent j).log tendsto_natCast_atTop_atTop) using 1

theorem endpoint_shift_expansion {F : ℕ → ℝ}
    (h : (fun t : ℕ => F t - ((t : ℝ)+1) - EKG.logRate ((t : ℝ)+1)/3)
      =o[atTop] (fun t => EKG.logRate ((t : ℝ)+1))) (j : ℕ) :
    (fun n : ℕ => F (n-j) - (n : ℝ) - EKG.logRate (n : ℝ)/3)
      =o[atTop] (fun n => EKG.logRate (n : ℝ)) := by
  have hc := (h.comp_tendsto (tendsto_sub_atTop_nat j)).trans_isBigO
    (endpoint_shift_logRate_equivalent j).isBigO
  have hconst : (fun _ : ℕ => (1 - (j : ℝ))) =o[atTop]
      (fun n : ℕ => EKG.logRate (n : ℝ)) :=
    isLittleO_const_left.mpr (Or.inr
      (tendsto_norm_atTop_atTop.comp
        (endpoint_logRate_tendsto.comp tendsto_natCast_atTop_atTop)))
  have htime : (fun n : ℕ => ((n-j : ℕ) : ℝ)+1-(n : ℝ)) =o[atTop]
      (fun n : ℕ => EKG.logRate (n : ℝ)) := by
    apply hconst.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop j] with n hn
    simp only [Nat.cast_sub hn]
    ring
  have hlog := (endpoint_shift_logRate_equivalent j).isLittleO.const_mul_left (1/3 : ℝ)
  have hs := (hc.add htime).add hlog
  apply hs.congr_left
  intro n
  simp only [Function.comp_def, Pi.add_apply, Pi.sub_apply]
  ring

theorem endpoint_shift_frontier_scale :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
      EKG.logRate (frontier canonical (n-j) : ℝ) ≤
        4 * EKG.logRate (n : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_frontier_comparable canonical)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 * Real.log 4))
  filter_upwards [eventually_ge_atTop (N+10), hlog] with n hn hln
  intro j hj2 hj4
  have hcomp := hN (n-j) (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlo : (n : ℝ) ≤ 2 * (((n-j : ℕ) : ℝ)+1) := by
    exact_mod_cast (show n ≤ 2*((n-j)+1) by omega)
  have hhi : ((n-j : ℕ) : ℝ)+1 ≤ (n : ℝ) := by
    exact_mod_cast (show n-j+1 ≤ n by omega)
  have hc1 : (((n-j : ℕ) : ℝ)+1)/2 ≤ (frontier canonical (n-j) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hcomp.1
  have hc2 : (frontier canonical (n-j) : ℝ) ≤ 2*(((n-j : ℕ) : ℝ)+1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hcomp.2
  exact logRate_le_of_quarter_comparable hnpos (by linarith) (by linarith) hln

end EKG.CanonicalEndpoint
end

-- G  EKG.EndpointRemainders
section
namespace EKG.CanonicalEndpoint

open Filter Asymptotics
open EKG.CanonicalCounting

private theorem canonical_frontier_real_tendsto :
    Tendsto (fun t : ℕ => (frontier canonical t : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)

theorem canonical_H_littleO :
    (fun t : ℕ => (H t : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have hbound : (fun t : ℕ => (H t : ℝ)) =O[atTop]
      (fun t => sqrtPrimeCount (frontier canonical t : ℝ) *
        (13 * sqrtPrimeCount (frontier canonical t : ℝ) + 725)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (8 : ℕ)] with t ht
    have hc := (Nat.cast_le (α := ℝ)).mpr (Clock.holes_card_bound canonical ht)
    push_cast at hc
    have hc' : (H t : ℝ) ≤ sqrtPrimeCount (frontier canonical t : ℝ) *
        (13 * sqrtPrimeCount (frontier canonical t : ℝ) + 725) := by
      simpa only [H, primeCounting_sqrt_nat_eq] using hc
    have hnonneg : 0 ≤ sqrtPrimeCount (frontier canonical t : ℝ) *
        (13 * sqrtPrimeCount (frontier canonical t : ℝ) + 725) := by
      unfold sqrtPrimeCount realPrimeCount
      positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (H t : ℝ) by positivity),
      abs_of_nonneg hnonneg, one_mul] using hc'
  exact hbound.trans_isLittleO
    (holes_majorant_isLittleO_logRate.comp_tendsto canonical_frontier_real_tendsto)

theorem canonical_K_littleO :
    (fun t : ℕ => (K t : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have hbound : (fun t : ℕ => (K t : ℝ)) =O[atTop]
      (fun t => sqrtLogRate (frontier canonical t : ℝ)) := by
    apply IsBigO.of_bound 793
    filter_upwards [eventually_early_count_bound canonical,
      canonical_frontier_real_tendsto.eventually (eventually_gt_atTop (1 : ℝ))]
      with t ht he
    have hle : (K t : ℝ) ≤ ((earlyEvenCount canonical t + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show earlyEvenCount canonical t ≤ earlyEvenCount canonical t + 1
        from Nat.le_add_right _ _)
    have hc := hle.trans ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (K t : ℝ) by positivity),
      abs_of_nonneg (sqrtLogRate_nonneg he)] using hc
  exact hbound.trans_isLittleO
    (sqrtLogRate_isLittleO_logRate.comp_tendsto canonical_frontier_real_tendsto)

theorem canonical_O_le_upper_excursion (t : ℕ) :
    (O t : ℝ) ≤
      max ((nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ)) 0 := by
  classical
  have hcard : O t ≤ nonTickTop canonical t - frontier canonical t := by
    apply Clock.nonTickOddAbove_card_le_span canonical t spanTickValue
      (nonTickTop canonical t)
    intro m hm
    obtain ⟨hodd, hnot⟩ := Finset.mem_filter.mp hm
    have hused := (Finset.mem_filter.mp hodd).1
    obtain ⟨i, hi, hv⟩ := (Clock.mem_usedValues canonical t m).mp hused
    have hnt : ¬ spanTickValue (canonical.a i) := by rwa [hv]
    have htop := nonTick_le_top canonical (by omega : i ≤ t) hnt
    rwa [hv] at htop
  have hcast := (Nat.cast_le (α := ℝ)).mpr hcard
  exact hcast.trans (nat_sub_cast_le_of_difference_bound
    (le_max_right _ _) (le_max_left _ _))

theorem canonical_O_littleO :
    (fun t : ℕ => (O t : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  apply IsLittleO.of_bound
  intro δ hδ
  obtain ⟨u0, hu0⟩ := PartA.canonical_upper_excursion δ hδ
  filter_upwards [eventually_ge_atTop u0,
    canonical_frontier_real_tendsto.eventually (eventually_gt_atTop (1 : ℝ))]
    with t ht he
  have hc : (O t : ℝ) ≤ δ * logRate (frontier canonical t : ℝ) := by
    apply (canonical_O_le_upper_excursion t).trans
    simpa only [logRate, mul_div_assoc] using hu0 t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (O t : ℝ) by positivity),
    abs_of_nonneg (logRate_nonneg he)] using hc

theorem canonical_correction_littleO :
    (fun t : ℕ => (correction t : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have hbound : (fun t : ℕ => (correction t : ℝ)) =O[atTop]
      (fun t => sqrtLogRate (frontier canonical t : ℝ)) := by
    apply IsBigO.of_bound 5
    filter_upwards [eventually_ge_atTop (8 : ℕ),
      canonical_frontier_real_tendsto.eventually eventually_one_le_sqrtLogRate]
      with t ht hr
    have hc : (correction t : ℝ) ≤ 5 := by
      exact_mod_cast (correction_bounds t ht).2
    have hc' : (correction t : ℝ) ≤ 5 * sqrtLogRate (frontier canonical t : ℝ) := by
      linarith
    have hnonneg : 0 ≤ sqrtLogRate (frontier canonical t : ℝ) := by linarith
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (correction t : ℝ) by positivity),
      abs_of_nonneg hnonneg] using hc'
  exact hbound.trans_isLittleO
    (sqrtLogRate_isLittleO_logRate.comp_tendsto canonical_frontier_real_tendsto)

theorem canonical_counting_remainder_littleO :
    (fun t : ℕ => (H t : ℝ) - (K t : ℝ) - (O t : ℝ) + (correction t : ℝ))
      =o[atTop] (fun t => logRate (frontier canonical t : ℝ)) :=
  ((canonical_H_littleO.sub canonical_K_littleO).sub canonical_O_littleO).add
    canonical_correction_littleO

end EKG.CanonicalEndpoint
end

-- G  EKG.EndpointClock
section
namespace EKG.CanonicalEndpoint

open Real Filter Asymptotics
open scoped Topology

theorem endpoint_realPrimeCount_equivalent :
    realPrimeCount ~[atTop] logRate := Nat.isEquivalent_primeCounting

theorem endpoint_log_div_equivalent (k : ℝ) (hk : 0 < k) :
    (fun x : ℝ => Real.log (x / k)) ~[atTop] Real.log := by
  have h := (IsEquivalent.refl : Real.log ~[atTop] Real.log).sub_isLittleO
    (Real.isLittleO_const_log_atTop (c := Real.log k))
  apply h.congr_left
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (Real.log_div hx.ne' hk.ne').symm

theorem endpoint_logRate_div_equivalent (k : ℝ) (hk : 0 < k) :
    (fun x : ℝ => logRate (x / k)) ~[atTop] (fun x => logRate x / k) := by
  have h := (IsEquivalent.refl : (fun x : ℝ => x / k) ~[atTop]
      (fun x : ℝ => x / k)).div (endpoint_log_div_equivalent k hk)
  convert! h using 1 <;> ext x <;> simp only [Pi.div_apply, logRate] <;> ring

theorem endpoint_primeCounting_div (k : ℕ) (hk : 0 < k) :
    (fun t : ℕ => (Nat.primeCounting (frontier canonical t / k) : ℝ) -
      logRate (frontier canonical t : ℝ) / (k : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdiv : Tendsto (fun x : ℝ => x / (k : ℝ)) atTop atTop :=
    tendsto_id.atTop_div_const hk'
  have hp := (endpoint_realPrimeCount_equivalent.comp_tendsto hdiv).trans
    (endpoint_logRate_div_equivalent (k : ℝ) hk')
  have hf : Tendsto (fun t : ℕ => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hp' := (hp.comp_tendsto hf).isLittleO
  simp only [Function.comp_def, realPrimeCount, Nat.floor_div_eq_div, Nat.floor_natCast] at hp'
  have hp'' : (fun t : ℕ =>
      (Nat.primeCounting (frontier canonical t / k) : ℝ) -
        logRate (frontier canonical t : ℝ) / (k : ℝ)) =o[atTop]
      (fun t => (k : ℝ)⁻¹ * logRate (frontier canonical t : ℝ)) := by
    convert! hp' using 1 <;> ext t <;>
      simp only [Pi.sub_apply, div_eq_mul_inv, mul_comm]
  exact hp''.of_const_mul_right

theorem canonical_prime_combination_littleO :
    (fun t : ℕ => (Nat.primeCounting (frontier canonical t) : ℝ) -
      2 * (Nat.primeCounting (frontier canonical t / 2) : ℝ) +
      (Nat.primeCounting (frontier canonical t / 3) : ℝ) -
      logRate (frontier canonical t : ℝ) / 3) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have h1 := endpoint_primeCounting_div 1 (by omega)
  have h2 := endpoint_primeCounting_div 2 (by omega)
  have h3 := endpoint_primeCounting_div 3 (by omega)
  have h := (h1.sub (h2.const_mul_left 2)).add h3
  apply h.congr_left
  intro t
  simp only [Pi.add_apply, Pi.sub_apply, Nat.div_one, Nat.cast_one, div_one,
    Nat.cast_ofNat]
  ring

theorem canonical_frontier_clock_frontier_littleO :
    (fun t : ℕ => (frontier canonical t : ℝ) - ((t : ℝ) + 1) -
      logRate (frontier canonical t : ℝ) / 3) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have h := canonical_prime_combination_littleO.add canonical_counting_remainder_littleO
  apply h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with t ht
  have hc := (ekg_exact_counting t ht).2.2.2.2.2.2.2
  have hc' : (CanonicalCounting.e t : ℝ) - ((t + 1 : ℕ) : ℝ) =
      (Nat.primeCounting (CanonicalCounting.e t) : ℝ) -
      2 * (Nat.primeCounting (CanonicalCounting.e t / 2) : ℝ) +
      (Nat.primeCounting (CanonicalCounting.e t / 3) : ℝ) +
      (CanonicalCounting.H t : ℝ) - (CanonicalCounting.K t : ℝ) -
      (CanonicalCounting.O t : ℝ) + (CanonicalCounting.correction t : ℝ) := by
    exact_mod_cast hc
  simp only [CanonicalCounting.e, Nat.cast_add, Nat.cast_one] at hc'
  linarith

theorem canonical_frontier_equivalent_time :
    (fun t : ℕ => (frontier canonical t : ℝ)) ~[atTop]
      (fun t => (t : ℝ) + 1) := by
  have hf : Tendsto (fun t : ℕ => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have h := (frontier_error_isBigO canonical).trans_isLittleO
    (logRate_isLittleO_self.comp_tendsto hf)
  have h' : (fun t : ℕ => (t : ℝ) + 1) ~[atTop]
      (fun t => (frontier canonical t : ℝ)) := by
    change (fun t : ℕ => ((t : ℝ) + 1) - (frontier canonical t : ℝ)) =o[atTop]
      (fun t => (frontier canonical t : ℝ))
    convert! h.neg_left using 1 <;> ext t <;>
      simp only [Function.comp_def, Pi.neg_apply, Nat.cast_add, Nat.cast_one, neg_sub]
  exact h'.symm

theorem canonical_frontier_logRate_equivalent_time :
    (fun t : ℕ => logRate (frontier canonical t : ℝ)) ~[atTop]
      (fun t => logRate ((t : ℝ) + 1)) := by
  have ht : Tendsto (fun t : ℕ => (t : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  convert! canonical_frontier_equivalent_time.div
    (canonical_frontier_equivalent_time.log ht) using 1 <;> rfl

theorem canonical_sharp_frontier_clock :
    (fun t : ℕ => (frontier canonical t : ℝ) - ((t : ℝ) + 1) -
      logRate ((t : ℝ) + 1) / 3) =o[atTop]
      (fun t => logRate ((t : ℝ) + 1)) := by
  have hclock := canonical_frontier_clock_frontier_littleO.trans_isBigO
    canonical_frontier_logRate_equivalent_time.isBigO
  have hchange := canonical_frontier_logRate_equivalent_time.isLittleO.const_mul_left
    (1 / 3 : ℝ)
  have h := hclock.add hchange
  apply h.congr_left
  intro t
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

end EKG.CanonicalEndpoint
end

-- G  EKG.EndpointTransfer
section
namespace EKG.CanonicalEndpoint

open Real Filter Asymptotics
open scoped Topology

theorem canonical_endpoint_error_littleO :
    (fun n : ℕ => (b n : ℝ) - (n : ℝ) - EKG.logRate (n : ℝ)/3)
      =o[atTop] (fun n : ℕ => EKG.logRate (n : ℝ)) := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N, hN⟩ := eventual_frontier_proxy (ε/8) (by positivity)
  have h2 := (endpoint_shift_expansion canonical_sharp_frontier_clock 2).def (half_pos hε)
  have h3 := (endpoint_shift_expansion canonical_sharp_frontier_clock 3).def (half_pos hε)
  have h4 := (endpoint_shift_expansion canonical_sharp_frontier_clock 4).def (half_pos hε)
  filter_upwards [eventually_ge_atTop N, h2, h3, h4, endpoint_shift_frontier_scale,
    eventually_ge_atTop (3 : ℕ)] with n hn hc2 hc3 hc4 hscale hn3
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hL : 0 ≤ EKG.logRate (n : ℝ) := EKG.logRate_nonneg hn1
  have hclock : ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
      |(frontier canonical (n-j) : ℝ) - (n : ℝ) - EKG.logRate (n : ℝ)/3| ≤
        (ε/2) * EKG.logRate (n : ℝ) := by
    intro j hj2 hj4
    have hj : j=2 ∨ j=3 ∨ j=4 := by omega
    rcases hj with rfl | rfl | rfl
    · simpa only [Real.norm_eq_abs, abs_of_nonneg hL] using hc2
    · simpa only [Real.norm_eq_abs, abs_of_nonneg hL] using hc3
    · simpa only [Real.norm_eq_abs, abs_of_nonneg hL] using hc4
  obtain ⟨j, hj2, hj4, hnear⟩ := hN n hn
  have hnear' : |(b n : ℝ) - (frontier canonical (n-j) : ℝ)| ≤
      (ε/8) * (4 * EKG.logRate (n : ℝ)) :=
    hnear.trans (mul_le_mul_of_nonneg_left (hscale j hj2 hj4) (by positivity))
  change |(b n : ℝ) - (n : ℝ) - EKG.logRate (n : ℝ)/3| ≤
    ε * |EKG.logRate (n : ℝ)|
  rw [abs_of_nonneg hL]
  calc
    _ = |((b n : ℝ)-(frontier canonical (n-j) : ℝ)) +
        ((frontier canonical (n-j) : ℝ)-(n : ℝ)-EKG.logRate (n : ℝ)/3)| := by
      congr 1
      ring
    _ ≤ |(b n : ℝ)-(frontier canonical (n-j) : ℝ)| +
        |(frontier canonical (n-j) : ℝ)-(n : ℝ)-EKG.logRate (n : ℝ)/3| := abs_add_le _ _
    _ ≤ (ε/8)*(4*EKG.logRate (n : ℝ)) + (ε/2)*EKG.logRate (n : ℝ) :=
      (add_le_add hnear' (hclock j hj2 hj4))
    _ = ε*EKG.logRate (n : ℝ) := by ring

end EKG.CanonicalEndpoint
end
