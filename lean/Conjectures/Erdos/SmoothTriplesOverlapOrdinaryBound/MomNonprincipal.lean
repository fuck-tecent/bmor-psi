import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBasic
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBounds
import Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits.Fourier.NonprincipalSmoothShortMeanPrimeBand

/- Adapted from NPBand.far_of, NPBand.center_total and NPBand.main in
   SmoothTriplesAllTwelveResidueSmoothPairLimits.Fourier.NonprincipalSmoothShortMeanPrimeBand.
   On primes up to the square root, the new weight changes the distance by
   at most a bounded multiple of t, by the first Mertens estimate. -/
open Filter MeasureTheory Real NPBand
open scoped Interval
noncomputable section
namespace OrdinaryPairInput

private theorem prime_loss (t : ℝ) (ht : 0 ≤ t) (hm : Mertens) :
    ∀ᶠ X : ℝ in atTop,
      (∑ p ∈ NPBand.primes (√X), (1 - F X t p) / (p:ℝ)) ≤ 2*t := by
  obtain ⟨_,_,C,_,_,hC⟩ := hm
  filter_upwards [eventually_ge_atTop (9:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop C)] with X hx hl
  have hx' : 0 < X := by linarith
  have hlog : 0 < log X := log_pos (by linarith)
  have hs : 3 ≤ √X := Real.le_sqrt_of_sq_le (by linarith)
  have hs' : √X ≤ X := Real.sqrt_le_iff.mpr ⟨hx'.le, by nlinarith⟩
  have hn : 3 ≤ ⌊√X⌋₊ := Nat.le_floor (by norm_num; exact hs)
  have he : NPBand.primes (√X) =
      @Finset.filter ℕ Nat.Prime (fun p => Classical.propDecidable (Nat.Prime p)) (Finset.Icc 2 ⌊√X⌋₊) := by
    ext p
    simp only [NPBand.primes, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩
  have hsum : (∑ p ∈ NPBand.primes (√X), log (p:ℝ) / p) ≤ 2*log X := by
    rw [he]
    have hlf := Real.log_le_log (by exact_mod_cast (show 0 < ⌊√X⌋₊ by omega))
      ((Nat.floor_le (Real.sqrt_nonneg X)).trans hs')
    have hb : C + log (⌊√X⌋₊:ℝ) ≤ 2*log X := by rw [two_mul]; exact add_le_add hl hlf
    exact (sub_le_iff_le_add.mp (abs_le.mp (hC _ hn).1).2).trans hb
  calc
    _ ≤ ∑ p ∈ NPBand.primes (√X), (t / log X) * (log (p:ℝ) / p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hp',hpr⟩ := Nat.mem_primesLE.mp hp
      have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hpr.one_le
      have hpl : 0 ≤ log (p:ℝ) := log_nonneg hp1
      have hpu := Real.log_le_log (by linarith : 0 < (p:ℝ))
        (((Nat.le_floor_iff (Real.sqrt_nonneg X)).mp hp').trans hs')
      have hu : 0 ≤ u X p := div_nonneg hpl hlog.le
      have hu' : u X p ≤ 1 := (div_le_one hlog).mpr hpu
      have hS : S X p ≤ u X p := by
        simp only [S, hpr.primeFactors, Finset.sum_singleton, wt]
        split <;> nlinarith
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [show t / log X * log (p:ℝ) = t * u X p by unfold u; ring, F]
      linarith [Real.add_one_le_exp (-t * S X p), mul_le_mul_of_nonneg_left hS ht]
    _ = t / log X * ∑ p ∈ NPBand.primes (√X), log (p:ℝ) / p := (Finset.mul_sum ..).symm
    _ ≤ t / log X * (2 * log X) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2*t := by field_simp

private def weighted (X t : ℝ) (f : ℕ → ℂ) (n : ℕ) := (F X t n : ℂ) * f n

private theorem weighted_good {X t : ℝ} (ht : 0 ≤ t) {f : ℕ → ℂ}
    (hf : Good f) : Good (weighted X t f) := by
  constructor
  · simp [weighted, F_one, hf.one]
  · intro n hn
    have he := F_range X t ht n
    rw [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) he.2).trans (hf.bound n hn)
  · intro a b ha hb hc
    rw [weighted, weighted, weighted, F_mul X t a b hc ha hb, Complex.ofReal_mul,
      hf.mult a b ha hb hc]
    ring

private theorem re_bound {f : ℕ → ℂ} (hf : Good f) (r v : ℝ)
    {p : ℕ} (hp : 0 < p) :
    |(twist f r p * star (phase v p)).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star, phase_norm, mul_one]
  exact (hf.twistGood r).bound p hp

private theorem compare_distance {X t : ℝ} (ht : 0 ≤ t)
    (hl : (∑ p ∈ NPBand.primes (√X), (1 - F X t p) / (p:ℝ)) ≤ 2*t)
    {f : ℕ → ℂ} (hf : Good f) (r v : ℝ) {Y : ℝ} (hy : √X ≤ Y) :
    distance (twist f r) v (√X) ≤ distance (twist (weighted X t f) r) v Y + 2*t := by
  have hmono : distance (twist (weighted X t f) r) v (√X) ≤
      distance (twist (weighted X t f) r) v Y := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (primes_mono hy) ?_
    intro p hp _
    exact div_nonneg (sub_nonneg.mpr (abs_le.mp
      (re_bound (weighted_good ht hf) r v (Nat.mem_primesLE.mp hp).2.pos)).2)
      (Nat.cast_nonneg p)
  refine le_trans ?_ (add_le_add hmono hl)
  unfold distance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have e : (twist (weighted X t f) r p * star (phase v p)).re =
      F X t p * (twist f r p * star (phase v p)).re := by
    rw [twist, weighted, mul_assoc, mul_assoc, twist, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]
  rw [e]
  nlinarith [(abs_le.mp (re_bound hf r v (Nat.mem_primesLE.mp hp).2.pos)).1,
    (F_range X t ht p).2]

private theorem weighted_far {X Z H R A t : ℝ} (s : Scale X Z H R)
    (ht : 0 ≤ t) (hl : (∑ p ∈ NPBand.primes (√X), (1 - F X t p) / (p:ℝ)) ≤ 2*t)
    (hc : Coleman A (X^2))
    (hg : 4 * log R ≤ 2 * mass (√X) - mass (X^2/2) - mass (bottom X) - (A + 2*t))
    {q : ℕ} (hq : 0 < q) (hq' : (q:ℝ) ≤ log H)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Far Z R (weighted X t (charSeq χ)) := by
  intro r hr Y hy hy' v hv
  have hv' : |r + -v| ≤ (X^2)^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith [s.high]
  have hd := distance_lower (charGood χ) (fun _ _ => rfl) le_rfl s.top
    (coleman_sum hc hq (hq'.trans s.q) hχ hv')
  have he := compare_distance ht hl (charGood χ) r v (s.low.trans hy)
  linarith

private theorem center_le {Z : ℝ} (hz : 0 < Z) (Y t H c : ℝ) (hc : |c| ≤ 1) (f : ℕ → ℂ) :
    total (fun n => ((F Y t n - c : ℝ) : ℂ) * f n) Z H ≤
      total (weighted Y t f) Z H + total f Z H := by
  let g := fun n => ((F Y t n - c : ℝ) : ℂ) * f n
  have hi := window_int hz (weighted Y t f) H
  have hj := window_int hz f H
  unfold total
  rw [← intervalIntegral.integral_add hi hj]
  refine intervalIntegral.integral_mono_on (by linarith)
    (window_int hz g H) (hi.add hj) ?_
  intro x _
  have he : window g H x = window (weighted Y t f) H x - (c:ℂ) * window f H x := by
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

theorem nonprincipal (t : ℝ) (ht : 0 ≤ t) : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    let s : ℝ := center X t
    let f : ℕ → ℝ := F X t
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
  obtain ⟨V, hv, hvar⟩ := variance
  obtain ⟨B, hb, hhal⟩ := halasz
  obtain ⟨A, hA, hc⟩ := coleman
  obtain ⟨K, hk, hm⟩ := mass_bound mertens
  refine ⟨2*(26*V+6*B+3), by positivity, ?_⟩
  have hs : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (100:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (100*(K+(A+2*t)+1))),
    bottom_tendsto.eventually (eventually_ge_atTop 10), hs.eventually hc, prime_loss t ht mertens]
    with X hx hl hll hbottom hC hloss
  change 100*(K+(A+2*t)+1) ≤ log (log X) at hll
  intro Z H hz hnear hh hshort q hq hq' χ hχ
  let R := (log H) ^ (4/5 : ℝ)
  have s : Scale X Z H R := scale_of hx hl (by linarith) hz hnear hh hshort
  have hg := mass_gap hk (by linarith : 0 < A + 2*t) hm hx hl hll hbottom s.small
  have hf := charGood χ
  have hf' := weighted_good (X := X) ht hf
  have h1 := far_of s hC (A := A) (by linarith) hq hq' hχ hf (fun _ _ => rfl)
  have h2 := weighted_far s ht hloss hC hg hq hq' hχ
  have hsum := add_le_add (short_bound s hb hhal hv hvar hf' h2)
    (short_bound s hb hhal hv hvar hf h1)
  have hc := center_range X t ht (by linarith)
  have hcenter : |center X t| ≤ 1 := by rw [abs_of_nonneg hc.1]; exact hc.2
  have bound := (center_le hz X t H (center X t) hcenter (charSeq χ)).trans hsum
  refine bound.trans (le_of_eq ?_)
  rw [show (-4/5:ℝ) = -(4/5) by ring, Real.rpow_neg (by linarith [s.logH] : 0 ≤ log H)]
  unfold R
  ring

end OrdinaryPairInput
