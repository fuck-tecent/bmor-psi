import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDyadicEntropy
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib

section

namespace OddLogChowla

open Finset Filter Tao2016Chowla
open scoped Topology

noncomputable section

private def boundary (p : Nat.Primes) : ℝ := Real.log (p : ℝ) + 2 + ((p : ℝ)+1)*(3*(p : ℝ))

private theorem boundary_budget (s : Finset Nat.Primes) :
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ s, 2 * (boundary p/logH N)^2) ≤ 1 := by
  have h : Tendsto (fun N : ℕ => ∑ p ∈ s, 2 * (boundary p/logH N)^2) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun p _ => ((logH_tendsto.const_div_atTop (boundary p)).pow 2).const_mul 2)
  exact h.eventually_le_const zero_lt_one

variable {k : ℕ}

private def squareError (h : Fin (2*k+1) → ℕ) (N : ℕ) (a : Nat.Primes → ℕ) (p : Nat.Primes) :=
  (scaledCorr h (a p) N + scaledCorr h ((p : ℕ)*a p) N)^2

private theorem squareError_le (h : Fin (2*k+1) → ℕ) {N L : ℕ} (hN : 1 ≤ N)
    (a : Nat.Primes → ℕ) (p : Nat.Primes) (hL : ∀ j, (p : ℕ) + ((p : ℕ) * a p)*h j < L) :
    squareError h N a p ≤
      4 * rvMutInfo (Icc 1 N) (logW N) (residue p.property.pos) (signBlock L) +
        2 * (boundary p/logH N)^2 := by
  let I := rvMutInfo (Icc 1 N) (logW N) (residue p.property.pos) (signBlock L)
  let v := scaledCorr h (a p) N + scaledCorr h ((p : ℕ)*a p) N
  let e := boundary p/logH N
  have hmi : 0 ≤ I := rvMutInfo_nonneg _ _ (fun n _ => logW_nonneg N n hN) (sum_logW hN) _ _
  have h := single_prime_error h p.property hN (a p) hL
  have hv : |v| ≤ Real.sqrt (2*I) + e := by
    refine h.trans_eq ?_
    dsimp [I, e, boundary]
    ring
  have hs := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [sq_abs] at hs
  change v^2 ≤ 4*I + 2*e^2
  nlinarith only [hs, Real.sq_sqrt (show 0 ≤ 2*I by positivity), sq_nonneg (Real.sqrt (2*I) - e)]

private def blockWidth (A D : ℕ) := 2*(1+A*D)+1

private theorem sum_error_le {ι : Type*} (s : Finset ι) (x i e : ι → ℝ)
    (hx : ∀ p ∈ s, x p ≤ 4*i p + e p) (he : ∑ p ∈ s, e p ≤ 1) :
    ∑ p ∈ s, x p ≤ 4*(∑ p ∈ s, i p) + 1 := by
  have hs := Finset.sum_le_sum hx
  rw [sum_add_distrib, ← mul_sum] at hs
  exact hs.trans (add_le_add le_rfl he)

private theorem per_band (h : Fin (2*k+1) → ℕ) (A D : ℕ) (hD : ∀ j, h j ≤ D) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Nat.Primes → ℕ, (∀ p ∈ band m, a p ≤ A) →
      (∑ p ∈ band m, squareError h N a p / (p : ℝ)) ≤
        (1/2 : ℝ)^m * (4 * scaleInfo (blockWidth A D) N m + 1) := by
  let B := blockWidth A D
  let L := B*2^m
  filter_upwards [eventually_ge_atTop 1, boundary_budget (band m)] with N hN he
  intro a ha
  have hsize (p : Nat.Primes) (hp : p ∈ band m) (j) : (p : ℕ) + ((p : ℕ)*a p)*h j < L := by
    have hp₂ : (p : ℕ) ≤ 2*2^m := by
      simpa only [pow_succ, Nat.mul_comm] using mem_primeCut.mp (mem_sdiff.mp hp).1
    calc
      (p : ℕ) + ((p : ℕ)*a p)*h j = (p : ℕ)*(1+a p*h j) := by ring
      _ ≤ (2*2^m)*(1+A*D) := Nat.mul_le_mul hp₂
        (Nat.add_le_add_left (Nat.mul_le_mul (ha p hp) (hD j)) 1)
      _ < L := by dsimp [L, B, blockWidth]; nlinarith [show 0 < 2^m by positivity]
  have hsum : (∑ p ∈ band m, squareError h N a p) ≤ 4 * scaleInfo B N m + 1 :=
    sum_error_le (band m) (squareError h N a)
      (fun p => rvMutInfo (Icc 1 N) (logW N) (residue p.property.pos) (signBlock L))
      (fun p => 2*(boundary p/logH N)^2) (fun p hp => squareError_le h hN a p (hsize p hp)) he
  have hweight (p : Nat.Primes) (hp : p ∈ band m) : 1/(p : ℝ) ≤ (1/2 : ℝ)^m := by
    have hlt : 2^m < (p : ℕ) := lt_of_not_ge (fun hn => (mem_sdiff.mp hp).2 (mem_primeCut.mpr hn))
    rw [div_pow, one_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hlt.le
  calc
    _ ≤ ∑ p ∈ band m, (1/2 : ℝ)^m * squareError h N a p := by
      refine sum_le_sum fun p hp => ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hweight p hp)
        (sq_nonneg _)
    _ = (1/2 : ℝ)^m * ∑ p ∈ band m, squareError h N a p := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

private theorem sum_by_bands (g : Nat.Primes → ℝ) (T : ℕ) :
    (∑ p ∈ primeCut T, g p) = ∑ m ∈ range T, ∑ p ∈ band m, g p := by
  induction T with
  | zero =>
    have he : primeCut 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := mem_primeCut.mp hp
      have := p.property.two_le
      omega
    simp [he]
  | succ T ih =>
    rw [← band_union T, sum_union disjoint_sdiff_self_left, sum_range_succ, ih, add_comm]

/-- Uniform logarithmic square budget for the prime-dilation errors. Each prime may
use a different dilation up to A. The bound only depends on A and the shifts. -/
theorem finite_prime_dilation_budget (h : Fin (2*k+1) → ℕ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Nat.Primes, ∀ᶠ N : ℕ in atTop,
      ∀ a : Nat.Primes → ℕ, (∀ p ∈ S, a p ≤ A) →
        (∑ p ∈ S, (scaledCorr h (a p) N + scaledCorr h ((p : ℕ)*a p) N)^2 / (p : ℝ)) ≤ C := by
  classical
  let D := univ.sup h
  let B := blockWidth A D
  let K := Real.log (Fintype.card (Fin B → Bool) : ℝ) + 4
  have hlog : 0 ≤ Real.log (Fintype.card (Fin B → Bool) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  refine ⟨4*K+2, by dsimp [K]; linarith, ?_⟩
  intro S
  let T := S.sup (fun p => (p : ℕ))
  have hsub : S ⊆ primeCut T := fun p hp => mem_primeCut.mpr
    ((show (p : ℕ) ≤ T from Finset.le_sup hp).trans T.lt_two_pow_self.le)
  have hbands := (eventually_all_finset (range T)).2
    (fun m _ => per_band h A D (fun j => Finset.le_sup (mem_univ j)) m)
  filter_upwards [hbands, entropy_budget B T] with N hb he
  intro a ha
  let a' (p : Nat.Primes) := if p ∈ S then a p else 0
  have ha' (p : Nat.Primes) : a' p ≤ A := by
    dsimp [a']; split <;> rename_i hp
    · exact ha p hp
    · exact Nat.zero_le _
  calc
    _ = ∑ p ∈ S, squareError h N a' p / (p : ℝ) := by
      refine sum_congr rfl fun p hp => ?_
      simp only [squareError, a', ite_eq_left hp]
    _ ≤ ∑ p ∈ primeCut T, squareError h N a' p / (p : ℝ) := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _ = _ := sum_by_bands _ T
    _ ≤ ∑ m ∈ range T, (1/2 : ℝ)^m * (4 * scaleInfo B N m + 1) :=
      sum_le_sum fun m hm => hb m hm a' (fun p _ => ha' p)
    _ = 4 * (∑ m ∈ range T, (1/2 : ℝ)^m * scaleInfo B N m) + ∑ m ∈ range T, (1/2 : ℝ)^m := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun m _ => by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) (sum_geometric_two_le T)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Filter Finset Tao2016Chowla
open scoped Topology

noncomputable section

variable {k : ℕ}

/-- All dilations converge on the same sequence of cutoffs. -/
def IsCorrelationLimit (h : Fin (2*k+1) → ℕ) (F : ℕ → ℝ) : Prop :=
  ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ a, Tendsto (fun j => scaledCorr h a (u j)) atTop (𝓝 (F a))

theorem abs_scaledCorr (h : Fin (2*k+1) → ℕ) (a N : ℕ) : |scaledCorr h a N| ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [scaledCorr]
  have hpos := Nat.pos_of_ne_zero hN
  unfold scaledCorr
  calc
    _ ≤ ∑ n ∈ Icc 1 N, |logW N n * blockProd h a n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 N, logW N n := by
      refine sum_le_sum fun n _ => ?_
      rw [abs_mul, abs_of_nonneg (logW_nonneg N n hpos)]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (abs_blockProd h a n) (logW_nonneg N n hpos)
    _ = 1 := sum_logW hpos

theorem IsCorrelationLimit.summable_prime_errors {h : Fin (2*k+1) → ℕ} {F : ℕ → ℝ}
    (hc : IsCorrelationLimit h F) (a : ℕ) :
    Summable (fun p : Nat.Primes => (F a + F ((p : ℕ)*a))^2 / (p : ℝ)) := by
  obtain ⟨u, hu, hlim⟩ := hc
  obtain ⟨C, _, hbudget⟩ := finite_prime_dilation_budget h a
  apply summable_of_sum_le (c := C) (fun p => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  intro S
  apply le_of_tendsto (tendsto_finsetSum S (fun (p : Nat.Primes) _ =>
    (((hlim a).add (hlim ((p : ℕ)*a))).pow 2).div_const (p : ℝ)))
  filter_upwards [hu.tendsto_atTop.eventually (hbudget S)] with j hj
  exact hj (fun _ => a) (fun _ _ => le_rfl)

/-- Any persistent lower bound yields a simultaneous subsequential limit retaining
the lower bound at dilation one. -/
theorem exists_limit_of_frequently {h : Fin (2*k+1) → ℕ} {δ : ℝ}
    (hbad : ∃ᶠ N : ℕ in atTop, δ ≤ |scaledCorr h 1 N|) :
    ∃ F, IsCorrelationLimit h F ∧ δ ≤ |F 1| ∧ ∀ a, |F a| ≤ 1 := by
  let box := {F : ℕ → ℝ | ∀ a, F a ∈ Set.Icc (-1 : ℝ) 1}
  have hb : IsCompact box := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hclosed : IsClosed {F : ℕ → ℝ | δ ≤ |F 1|} :=
    isClosed_le continuous_const (continuous_abs.comp (continuous_apply 1))
  let y (N a : ℕ) := scaledCorr h a N
  have hy : ∃ᶠ N in atTop, y N ∈ box ∩ {F : ℕ → ℝ | δ ≤ |F 1|} :=
    hbad.mono fun N hn => ⟨fun a => abs_le.mp (abs_scaledCorr h a N), hn⟩
  obtain ⟨F, hF, u, hu, hlim⟩ := (hb.inter_right hclosed).tendsto_subseq' hy
  exact ⟨F, ⟨u, hu, tendsto_pi_nhds.mp hlim⟩, hF.2, fun a => abs_le.mpr (hF.1 a)⟩

private theorem raw_at_one (h : Fin (2*k+1) → ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (∏ j, (-1 : ℝ)^(n + h j).primeFactorsList.length)/(n : ℝ)) /
      logH N = scaledCorr h 1 N := by
  rw [sum_div]
  refine sum_congr rfl fun n hn => ?_
  have hnpos := (mem_Icc.mp hn).1
  have hp : (∏ j, (-1 : ℝ)^(n+h j).primeFactorsList.length) = blockProd h 1 n := by
    simp only [blockProd, one_mul]
    exact prod_congr rfl (fun j _ => (liou_eq (by omega : n+h j ≠ 0)).symm)
  rw [hp, logW]
  ring

/-- Convert vanishing of every subsequential limit into the real-cutoff
logarithmic estimate of the frozen statement. -/
theorem estimate_of_limit_zero (h : Fin (2*k+1) → ℕ)
    (hz : ∀ F, IsCorrelationLimit h F → F 1 = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (∏ j, (-1 : ℝ)^(n+h j).primeFactorsList.length)/(n : ℝ)| ≤
        ε * Real.log x := by
  have hsmall : ∀ᶠ N : ℕ in atTop, |scaledCorr h 1 N| ≤ ε/2 := by
    by_contra hfail
    have hbad : ∃ᶠ N in atTop, ¬ |scaledCorr h 1 N| ≤ ε/2 := not_eventually.mp hfail
    obtain ⟨F,hF,hlarge,_⟩ := exists_limit_of_frequently (hbad.mono fun _ hn => (lt_of_not_ge hn).le)
    rw [hz F hF, abs_zero] at hlarge
    linarith
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hsmall
  refine ⟨max (max 3 (N₀ : ℝ)) (Real.exp 1), (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro x hx
  let N := ⌊x⌋₊
  have hx₃ : 3 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hN : 1 ≤ N := Nat.le_floor (by linarith : (1 : ℝ) ≤ x)
  have hlarge : N₀ ≤ N := Nat.le_floor (((le_max_right _ _).trans (le_max_left _ _)).trans hx)
  have hUn := hN₀ N hlarge
  rw [← raw_at_one, abs_div, abs_of_pos (logH_pos hN)] at hUn
  have hraw := (div_le_iff₀ (logH_pos hN)).mp hUn
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr ((le_max_right _ _).trans hx)
  have hupper : logH N ≤ Real.log x + 1 :=
    (logH_le_log_add_one hN).trans (add_le_add (Real.log_le_log (by exact_mod_cast hN)
      (Nat.floor_le (by linarith : 0 ≤ x))) le_rfl)
  exact hraw.trans (by nlinarith [mul_nonneg hε.le (show 0 ≤ 2*Real.log x - logH N by linarith)])

end

end OddLogChowla

end

section

namespace OddLogChowla

open Filter Finset MeasureTheory Tao2016Chowla
open scoped Topology BoundedContinuousFunction

noncomputable section

/-- Two-sided bounded real signals, with the product topology. -/
abbrev SignalSpace := ℤ → Set.Icc (-1 : ℝ) 1

def signalShift : SignalSpace ≃ₜ SignalSpace where
  toFun x i := x (i+1)
  invFun x i := x (i-1)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply (i+1)
  continuous_invFun := continuous_pi fun i => continuous_apply (i-1)

private def orbitPoint (n : ℕ) (i : ℤ) : Set.Icc (-1:ℝ) 1 :=
  ⟨liou ((n:ℤ)+i).toNat, abs_le.mp (abs_liou _)⟩

private theorem orbitPoint_succ (n : ℕ) : orbitPoint (n+1) = signalShift (orbitPoint n) := by
  funext i
  apply Subtype.ext
  change liou _ = liou _
  congr 2
  push_cast
  ring

private def orbitMeasure (N : ℕ) : Measure SignalSpace :=
  ∑ n ∈ Icc 1 N, (ENNReal.ofReal (logW N n)) • Measure.dirac (orbitPoint n)

private theorem orbitMeasure_prob (N : ℕ) (hN : 1 ≤ N) : IsProbabilityMeasure (orbitMeasure N) := by
  constructor
  simp only [orbitMeasure, sum_apply, smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => logW_nonneg N n hN), sum_logW hN]
  simp

private def orbitProbability (N : ℕ) : ProbabilityMeasure SignalSpace :=
  ⟨orbitMeasure (max 1 N), orbitMeasure_prob _ (le_max_left ..)⟩

private theorem orbit_integral (N : ℕ) (hN : 1 ≤ N) (f : SignalSpace →ᵇ ℝ) :
    ∫ x, f x ∂(orbitProbability N : Measure SignalSpace) =
      ∑ n ∈ Icc 1 N, logW N n * f (orbitPoint n) := by
  change ∫ x, f x ∂orbitMeasure (max 1 N) = _
  rw [max_eq_right hN, orbitMeasure, integral_finsetSum_measure]
  · refine sum_congr rfl fun n _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (logW_nonneg N n hN),
      smul_eq_mul]
  · exact fun n _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private theorem shift_invariant_of_limit (μ : ProbabilityMeasure SignalSpace) {u : ℕ → ℕ}
    (hu : StrictMono u) (hμ : Tendsto (fun j => orbitProbability (u j)) atTop (𝓝 μ)) :
    MeasurePreserving signalShift (μ : Measure SignalSpace) μ := by
  have hweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
  have hsubst (g : SignalSpace →ᵇ ℝ) (hg : ∀ x, |g x| ≤ 1) :
      ∫ x, g (signalShift x) ∂(μ : Measure SignalSpace) = ∫ x, g x ∂(μ : Measure SignalSpace) := by
    let sg := g.compContinuous (signalShift : C(SignalSpace,SignalSpace))
    have hdiff := (hweak sg).sub (hweak g)
    have hzero : Tendsto (fun j =>
        (∫ x, sg x ∂(orbitProbability (u j) : Measure SignalSpace)) -
          ∫ x, g x ∂(orbitProbability (u j) : Measure SignalSpace)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((logH_tendsto.const_div_atTop 3).comp hu.tendsto_atTop)
      filter_upwards [hu.tendsto_atTop.eventually (eventually_ge_atTop 1)] with j hj
      rw [orbit_integral _ hj, orbit_integral _ hj]
      change |(∑ n ∈ Icc 1 (u j), logW (u j) n * g (signalShift (orbitPoint n))) -
        ∑ n ∈ Icc 1 (u j), logW (u j) n * g (orbitPoint n)| ≤ 3/logH (u j)
      have he := log_shift_diff (r := 1) hj (fun n => g (orbitPoint n)) (fun n => hg _)
      simpa only [orbitPoint_succ, Nat.cast_one, mul_one] using he
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)
  refine ⟨signalShift.continuous.measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map signalShift.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  let c := ‖f‖+1
  have hc : 0 < c := by dsimp [c]; positivity
  let g : SignalSpace →ᵇ ℝ := c⁻¹ • f
  have hg (x : SignalSpace) : |g x| ≤ 1 := by
    change |c⁻¹*f x| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr hc),← div_eq_inv_mul,div_le_one hc]
    exact (f.norm_coe_le_norm x).trans (by dsimp [c]; linarith)
  have he := hsubst g hg
  change (∫ x, c⁻¹ * f (signalShift x) ∂(μ : Measure SignalSpace)) =
    (∫ x, c⁻¹ * f x ∂(μ : Measure SignalSpace)) at he
  simp only [integral_const_mul] at he
  exact mul_left_cancel₀ (inv_ne_zero hc.ne') he

/-- Every simultaneous limit of the logarithmic correlations is realized in
one concrete invertible probability-preserving system at all integer dilations. -/
theorem IsCorrelationLimit.exists_shift_system {k : ℕ} {h : Fin (2*k+1) → ℕ} {F : ℕ → ℝ}
    (hF : IsCorrelationLimit h F) :
    ∃ μ : ProbabilityMeasure SignalSpace, MeasurePreserving signalShift (μ : Measure SignalSpace) μ ∧
      ∀ a, F a = ∫ x : SignalSpace, ∏ i, (x (a*h i : ℕ) : ℝ) ∂(μ : Measure SignalSpace) := by
  obtain ⟨u,hu,hlim⟩ := hF
  obtain ⟨μ,v,hv,hm⟩ := CompactSpace.tendsto_subseq (fun j => orbitProbability (u j))
  let t := u ∘ v
  have ht : StrictMono t := hu.comp hv
  have hμ : Tendsto (fun j => orbitProbability (t j)) atTop (𝓝 μ) := hm
  refine ⟨μ, shift_invariant_of_limit μ ht hμ, ?_⟩
  intro a
  let f : SignalSpace →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => ∏ i, (x (a*h i : ℕ) : ℝ), continuous_finsetProd _ (fun i _ =>
      continuous_subtype_val.comp (continuous_apply _))⟩
  have hval (n : ℕ) : f (orbitPoint n) = blockProd h a n := by
    change (∏ i, (orbitPoint n (a*h i : ℕ) : ℝ)) = ∏ i, liou (n + a*h i)
    refine prod_congr rfl fun i _ => ?_
    change liou ((n:ℤ)+((a*h i : ℕ):ℤ)).toNat = _
    rw [← Nat.cast_add, Int.toNat_natCast]
  have hother := (hlim a).comp hv.tendsto_atTop
  apply tendsto_nhds_unique hother
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f).congr'
  filter_upwards [ht.tendsto_atTop.eventually (eventually_ge_atTop 1)] with j hj
  rw [orbit_integral _ hj]
  simp only [hval]
  rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset MeasureTheory

noncomputable section

def translateSignal (a : ℕ) (x : SignalSpace) (i : ℤ) := x (i+(a:ℤ))

theorem signalShift_iterate (a : ℕ) : (signalShift : SignalSpace → SignalSpace)^[a] = translateSignal a := by
  induction a with
  | zero => funext x i; simp [translateSignal]
  | succ a ih =>
    funext x i
    rw [Function.iterate_succ_apply',ih]
    change x ((i+1)+(a:ℤ)) = x (i+((a+1:ℕ):ℤ))
    congr 1
    push_cast
    ring

def productShift (a b : ℕ) : SignalSpace × SignalSpace → SignalSpace × SignalSpace :=
  Prod.map (translateSignal a) (translateSignal b)

def productReadout (x : SignalSpace × SignalSpace) : ℝ := (x.1 0:ℝ) * (x.2 0:ℝ)

theorem productShift_iterate (a b n : ℕ) : (productShift a b)^[n] = productShift (a*n) (b*n) := by
  induction n with
  | zero =>
    funext x
    ext i <;> simp [productShift, translateSignal]
  | succ n ih =>
    funext x
    rw [Function.iterate_succ_apply',ih]
    apply Prod.ext <;> funext i <;> dsimp [productShift,translateSignal]
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring

/-- At two fixed dilation factors the product of the scalar correlations is
a multiple correlation for one transformation preserving the product measure.
The same probability measure works for every choice of factors. -/
theorem IsCorrelationLimit.exists_product_system {k : ℕ} {h : Fin (2*k+1) → ℕ} {F : ℕ → ℝ}
    (hF : IsCorrelationLimit h F) :
    ∃ μ : ProbabilityMeasure SignalSpace, MeasurePreserving signalShift (μ:Measure SignalSpace) μ ∧
      ∀ a b : ℕ, MeasurePreserving (productShift a b) ((μ:Measure SignalSpace).prod μ)
        ((μ:Measure SignalSpace).prod μ) ∧ ∀ n : ℕ,
        F (a*n)*F (b*n) = ∫ x, ∏ i,
          productReadout ((productShift a b)^[n*h i] x) ∂((μ : Measure SignalSpace).prod μ) := by
  obtain ⟨μ,hμ,hrep⟩ := hF.exists_shift_system
  refine ⟨μ,hμ,?_⟩
  intro a b
  have ht (s : ℕ) : MeasurePreserving (translateSignal s) (μ:Measure SignalSpace) μ := by
    rw [← signalShift_iterate]
    exact hμ.iterate s
  refine ⟨(ht a).prod (ht b), ?_⟩
  intro n
  rw [hrep (a*n),hrep (b*n),← integral_prod_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [productShift_iterate]
  simp only [productReadout,productShift,Prod.map_fst,Prod.map_snd,translateSignal,zero_add,Nat.mul_assoc]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter
open scoped Topology

noncomputable section

def signalTranslation (a : ℤ) : SignalSpace ≃ₜ SignalSpace where
  toFun x i := x (i+a)
  invFun x i := x (i-a)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply (i+a)
  continuous_invFun := continuous_pi fun i => continuous_apply (i-a)

def signalAction (μ : ProbabilityMeasure SignalSpace)
    (hμ : MeasurePreserving signalShift (μ : Measure SignalSpace) μ) :
    StationaryIntAction SignalSpace (μ : Measure SignalSpace) where
  shift a := signalTranslation a
  shift_zero x := by funext i; simp [signalTranslation]
  shift_add a b x := by funext i; simp [signalTranslation,add_assoc]
  preserves a := by
    have hnat (n : ℕ) : MeasurePreserving (signalTranslation n) (μ : Measure SignalSpace) μ := by
      change MeasurePreserving (translateSignal n) (μ : Measure SignalSpace) μ
      rw [←signalShift_iterate]
      exact hμ.iterate n
    cases a with
    | ofNat n => exact hnat n
    | negSucc n =>
      let e := (signalTranslation ((n+1:ℕ):ℤ)).toMeasurableEquiv
      have h := MeasurePreserving.symm e (hnat (n+1))
      convert h using 1
      funext x i
      change x (i+Int.negSucc n) = x (i-((n+1:ℕ):ℤ))
      congr 1

def signalCoordinate (x : SignalSpace) : ℝ := x 0

theorem signalCoordinate_measurable : Measurable signalCoordinate :=
  (continuous_subtype_val.comp (continuous_apply 0)).measurable

theorem signalCoordinate_unit (x : SignalSpace) : |signalCoordinate x| ≤ 1 :=
  abs_le.mpr (x 0).property

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def threeOrbitCorrelation (T : StationaryIntAction X μ) (a b c : ℤ) (f g h : X → ℝ) (n : ℕ) : ℝ :=
  ∫ x, f (T.shift (a*n) x)*(g (T.shift (b*n) x)*h (T.shift (c*n) x)) ∂μ

theorem threeOrbitCorrelation_recenter (T : StationaryIntAction X μ) (a b c : ℤ)
    {f g h : X → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (n : ℕ) :
    threeOrbitCorrelation T a b c f g h n =
      ∫ x, f x*(g (T.shift ((b-a)*n) x)*h (T.shift ((c-a)*n) x)) ∂μ := by
  let W (x : X) := f x*(g (T.shift ((b-a)*n) x)*h (T.shift ((c-a)*n) x))
  have hm : Measurable W := hf.mul
    ((hg.comp (T.preserves _).measurable).mul (hh.comp (T.preserves _).measurable))
  change _ = ∫ x, W x ∂μ
  rw [←T.integral_shift (a*n) W hm]
  unfold threeOrbitCorrelation
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [W,←T.shift_add]
  ring_nf

theorem threeOrbitCorrelation_null_middle [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)
    (a b c : ℤ) (hba : b ≠ a) (hbc : b ≠ c) {f g h : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) (hhb : ∀ x, |h x| ≤ 1)
    (hz : realHostKraPower T 3 g = 0) :
    Tendsto (fun N => windowMean N (fun n => (threeOrbitCorrelation T a b c f g h n)^2)) atTop (𝓝 0) := by
  simp only [threeOrbitCorrelation_recenter T a b c hf hg hh]
  exact triple_squareMean_zero_of_power_three T (b-a) (c-a) (sub_ne_zero.mpr hba)
    (by omega) f g h hf hg hh hfb hgb hhb hz

/-- The stationary representation of the actual three-shift Liouville limit
uses these very integer actions and the same coordinate at each slope. -/
theorem IsCorrelationLimit.exists_three_orbit_representation {h : Fin 3 → ℕ} {F : ℕ → ℝ}
    (hF : IsCorrelationLimit (k := 1) h F) :
    ∃ (ν : ProbabilityMeasure SignalSpace) (hν : MeasurePreserving signalShift (ν : Measure SignalSpace) ν),
      F = threeOrbitCorrelation (signalAction ν hν) (h 0) (h 1) (h 2)
        signalCoordinate signalCoordinate signalCoordinate := by
  obtain ⟨ν,hν,hrep⟩ := hF.exists_shift_system
  refine ⟨ν,hν,?_⟩
  funext n
  rw [hrep n]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (∏ i : Fin 3, (x ((n*h i : ℕ):ℤ):ℝ)) = _
  rw [Fin.prod_univ_three]
  change (x ((n*h 0 : ℕ):ℤ):ℝ)*(x ((n*h 1 : ℕ):ℤ):ℝ)*(x ((n*h 2 : ℕ):ℤ):ℝ) =
    (x (0+(h 0:ℤ)*n):ℝ)*((x (0+(h 1:ℤ)*n):ℝ)*(x (0+(h 2:ℤ)*n):ℝ))
  simp only [zero_add,Nat.cast_mul,mul_assoc,mul_comm (n:ℤ)]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Filter ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology

noncomputable section

variable {q : ℕ}

private def reciprocalInClass (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod q) = a then 1/(n : ℝ) else 0

private def nonprimeWeight (a : ZMod q) (n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass a n)/(n : ℝ)

private theorem dominated_residue {a : ZMod q} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (n : ℕ) :
    ‖t * (residueClass a n / (n : ℝ)^(1+t))‖ ≤ reciprocalInClass a n + nonprimeWeight a n := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (div_nonneg (residueClass_nonneg a n)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)))]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [reciprocalInClass, nonprimeWeight]
  have hR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hR₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hp : n.Prime
  · by_cases ha : (n : ZMod q) = a
    · simp only [reciprocalInClass, nonprimeWeight, hp, ha, and_self, ↓reduceIte, zero_div, add_zero]
      have hv : residueClass a n = Real.log n := by
        simp [residueClass, ha, vonMangoldt_apply_prime hp]
      have hpow := (le_div_iff₀ ht).mp (Real.log_le_rpow_div hR.le ht)
      have hfrac : t*Real.log n/(n : ℝ)^t ≤ 1 :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hR t)).mpr (by linarith only [hpow])
      calc
        _ = (t*Real.log n/(n : ℝ)^t)/(n : ℝ) := by
          rw [hv, Real.rpow_add hR, Real.rpow_one]; ring
        _ ≤ _ := div_le_div_of_nonneg_right hfrac hR.le
    · simp [reciprocalInClass, nonprimeWeight, residueClass, hp, ha]
  · simp only [reciprocalInClass, nonprimeWeight, hp, false_and, ↓reduceIte, zero_add]
    calc
      _ ≤ 1 * (residueClass a n / (n : ℝ)^(1+t)) :=
        mul_le_mul_of_nonneg_right ht' (div_nonneg (residueClass_nonneg a n) (Real.rpow_nonneg hR.le _))
      _ ≤ _ := by
        rw [one_mul]
        apply div_le_div_of_nonneg_left (residueClass_nonneg a n) hR
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR₁ (show 1 ≤ 1+t by linarith)

/-- Divergence for the undamped reciprocal primes in each reduced residue class.
The pole for the logarithmically weighted series gives this by dominated convergence. -/
theorem reciprocal_primes_in_class_diverge [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun p : Nat.Primes => if ((p : ℕ) : ZMod q) = a then 1/(p : ℝ) else 0) := by
  intro hsum
  have hnat : Summable (reciprocalInClass a) := by
    have h := (summable_subtype_iff_indicator (s := {n : ℕ | n.Prime})
      (f := fun n : ℕ => if (n : ZMod q) = a then 1/(n : ℝ) else 0)).mp hsum
    apply h.congr
    intro n
    by_cases hp : n.Prime <;> simp [reciprocalInClass, hp]
  let f (t : ℝ) (n : ℕ) := t * (residueClass a n / (n : ℝ)^(1+t))
  have hpoint (n : ℕ) : Tendsto (f · n) (𝓝[>] 0) (𝓝 0) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [f]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hc : ContinuousAt (f · n) 0 := by dsimp [f]; fun_prop (disch := positivity)
    simpa [f] using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 :=
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have hdom := tendsto_tsum_of_dominated_convergence
    (hnat.add (summable_residueClass_non_primes_div a)) hpoint
    (hsmall.mono fun t ht n => dominated_residue (a := a) ht.1 ht.2 n)
  have hzero : Tendsto (fun t : ℝ => ∑' n, f t n) (𝓝[>] 0) (𝓝 0) := by simpa using hdom
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have hlow : ∀ᶠ t : ℝ in 𝓝[>] 0, (q.totient : ℝ)⁻¹ - t*C ≤ ∑' n, f t n := by
    filter_upwards [hsmall] with t ht
    have hi := hC (x := 1+t) (show 1+t ∈ Set.Ioc 1 2 by constructor <;> linarith [ht.1,ht.2])
    rw [add_sub_cancel_left] at hi
    have hm := mul_le_mul_of_nonneg_left hi ht.1.le
    have he : t*((q.totient : ℝ)⁻¹/t-C) = (q.totient : ℝ)⁻¹ - t*C := by
      rw [mul_sub, mul_div_cancel₀ _ ht.1.ne']
    rwa [he, ← tsum_mul_left] at hm
  have hleft : Tendsto (fun t : ℝ => (q.totient : ℝ)⁻¹ - t*C) (𝓝[>] 0) (𝓝 (q.totient : ℝ)⁻¹) := by
    simpa using (tendsto_const_nhds (x := (q.totient : ℝ)⁻¹)).sub
      ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const C)
  have habs := le_of_tendsto_of_tendsto hleft hzero hlow
  exact (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero : (0 : ℝ) < q.totient)).not_ge habs

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter
open scoped Topology

noncomputable section

variable {k : ℕ} {h : Fin (2*k+1) → ℕ} {F : ℕ → ℝ}

/-- The simultaneous good primes retain divergent reciprocal mass in each
reduced residue class. -/
theorem IsCorrelationLimit.not_summable_good_prime_reciprocals (hF : IsCorrelationLimit h F)
    {M : ℕ} [NeZero M] (r : ZMod M) (hr : IsUnit r) (A : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ¬ Summable (({p : Nat.Primes | ((p : ℕ) : ZMod M) = r ∧
      ∀ a ∈ A, |F a + F ((p : ℕ)*a)| < ε} : Set Nat.Primes).indicator (fun p => 1/(p : ℝ))) := by
  classical
  let G := {p : Nat.Primes | ((p : ℕ) : ZMod M) = r ∧ ∀ a ∈ A, |F a + F ((p : ℕ)*a)| < ε}
  let e (a : ℕ) (p : Nat.Primes) := ((F a + F ((p : ℕ)*a))^2 / (p : ℝ))/ε^2
  have hnn (a : ℕ) (p : Nat.Primes) : 0 ≤ e a p := by dsimp [e]; positivity
  have hsum (S : Finset ℕ) : Summable (fun p => ∑ a ∈ S, e a p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simpa only [Finset.sum_insert ha] using ((hF.summable_prime_errors a).div_const (ε^2)).add ih
  let g := G.indicator (fun p : Nat.Primes => 1/(p : ℝ))
  change ¬ Summable g
  intro hg
  apply reciprocal_primes_in_class_diverge r hr
  refine (hg.add (hsum A)).of_nonneg_of_le (fun p => by split <;> positivity) ?_
  intro p
  have hsnn := Finset.sum_nonneg (s := A) (fun a _ => hnn a p)
  have hgnn : 0 ≤ g p := Set.indicator_apply_nonneg (fun _ => by positivity)
  change _ ≤ g p + ∑ a ∈ A, e a p
  split
  next hpr =>
    by_cases hp : p ∈ G
    · simpa only [g, Set.indicator_of_mem hp] using
        (le_add_of_nonneg_right hsnn : 1/(p : ℝ) ≤ 1/(p : ℝ) + ∑ a ∈ A, e a p)
    · have hfail : ¬ ∀ a ∈ A, |F a + F ((p : ℕ)*a)| < ε := fun hall => hp ⟨hpr,hall⟩
      push Not at hfail
      obtain ⟨a, ha, hb⟩ := hfail
      have hs := pow_le_pow_left₀ hε.le hb 2
      rw [sq_abs] at hs
      have he : 1/(p : ℝ) ≤ e a p := by
        apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
        calc
          _ = ε^2/(p : ℝ) := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
      exact he.trans ((Finset.single_le_sum (fun a _ => hnn a p) ha).trans (le_add_of_nonneg_left hgnn))
  next => exact add_nonneg hgnn hsnn

/-- Inside any reduced residue class, infinitely many primes simultaneously
reverse the signs of all correlations in a prescribed finite family. -/
theorem IsCorrelationLimit.infinite_good_primes (hF : IsCorrelationLimit h F)
    {M : ℕ} [NeZero M] (r : ZMod M) (hr : IsUnit r) (A : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {p : Nat.Primes | ((p : ℕ) : ZMod M) = r ∧
      ∀ a ∈ A, |F a + F ((p : ℕ)*a)| < ε} := by
  intro hfin
  apply hF.not_summable_good_prime_reciprocals r hr A hε
  exact summable_of_hasFiniteSupport (hfin.subset (Set.support_indicator_subset ..))

/-- Simultaneous prime and semiprime dilations exhibit opposite signs. The prime
p may be prescribed to lie in the unit residue class, and the q's are distinct. -/
theorem IsCorrelationLimit.prime_semiprime_family (hF : IsCorrelationLimit h F)
    (M : ℕ) [NeZero M] (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Nat.Primes, ((p : ℕ) : ZMod M) = 1 ∧
      ∃ Q : Finset Nat.Primes, Q.card = J ∧ p ∉ Q ∧ ∀ q ∈ Q,
        |F (q : ℕ) + F 1| < ε ∧ |F ((p : ℕ)*(q : ℕ)) - F 1| < 2*ε := by
  classical
  obtain ⟨p,hp⟩ := (hF.infinite_good_primes (1 : ZMod M) isUnit_one {1} hε).nonempty
  have hpsign : |F 1 + F (p : ℕ)| < ε := by simpa using hp.2 1 (mem_singleton_self _)
  let B := {q : Nat.Primes | ((q : ℕ) : ZMod M) = 1 ∧
    ∀ a ∈ ({1,(p : ℕ)} : Finset ℕ), |F a + F ((q : ℕ)*a)| < ε}
  have hB : B.Infinite := hF.infinite_good_primes (1 : ZMod M) isUnit_one _ hε
  obtain ⟨Q,hQ,hcard⟩ := (hB.sdiff (Set.finite_singleton p)).exists_subset_card_eq J
  refine ⟨p,hp.1,Q,hcard,fun hpQ => (hQ hpQ).2 rfl, ?_⟩
  intro q hq
  have hq' := (hQ hq).1.2
  have hfirst := hq' 1 (by simp)
  have hsecond := hq' (p : ℕ) (by simp)
  refine ⟨by simpa only [mul_one, add_comm] using hfirst, ?_⟩
  calc
    |F ((p : ℕ)*(q : ℕ)) - F 1| =
        |(F (p : ℕ) + F ((q : ℕ)*(p : ℕ))) - (F 1 + F (p : ℕ))| := by
          rw [Nat.mul_comm (p : ℕ)]; congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ < 2*ε := by linarith only [hsecond, hpsign]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter

noncomputable section

/-- The signed discrepancy between a prime family and its dilation by p. -/
def dilationDifference (F : ℕ → ℝ) (p : Nat.Primes) (Q : Finset Nat.Primes) (d : ℕ) : ℝ :=
  (∑ q ∈ Q, (F ((q : ℕ)*d) - F (((p : ℕ)*(q : ℕ))*d))) / (Q.card : ℝ)

def integerSquareMean (f : ℕ → ℝ) (L : ℕ) : ℝ :=
  (∑ n ∈ Icc 1 L, (f n)^2)/(L : ℝ)

private theorem discrepancy_at_one (F : ℕ → ℝ) (p : Nat.Primes) (Q : Finset Nat.Primes)
    (hQ : 0 < Q.card) {ε : ℝ} (hq : ∀ q ∈ Q, |F (q : ℕ) + F 1| < ε ∧
      |F ((p : ℕ)*(q : ℕ)) - F 1| < 2*ε) :
    |dilationDifference F p Q 1 + 2*F 1| ≤ 3*ε := by
  let e (q : Nat.Primes) := (F (q : ℕ) + F 1) - (F ((p : ℕ)*(q : ℕ)) - F 1)
  have hterm (q : Nat.Primes) (hq' : q ∈ Q) : |e q| ≤ 3*ε := by
    obtain ⟨ha,hb⟩ := hq q hq'
    exact (abs_sub _ _).trans (by linarith)
  have hx : |∑ q ∈ Q, e q| ≤ (Q.card : ℝ)*(3*ε) := by
    calc
      _ ≤ ∑ q ∈ Q, |e q| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _q ∈ Q, (3*ε) := sum_le_sum hterm
      _ = _ := by simp
  have hcard : 0 < (Q.card : ℝ) := by exact_mod_cast hQ
  have hsum : ∑ q ∈ Q, e q = (∑ q ∈ Q, (F (q : ℕ) - F ((p : ℕ)*(q : ℕ)))) +
      (Q.card : ℝ)*(2*F 1) := by
    calc
      _ = ∑ q ∈ Q, ((F (q : ℕ) - F ((p : ℕ)*(q : ℕ))) + 2*F 1) :=
        sum_congr rfl fun _ _ => by dsimp [e]; ring
      _ = _ := by simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hid : dilationDifference F p Q 1 + 2*F 1 = (∑ q ∈ Q, e q)/(Q.card : ℝ) := by
    simp only [dilationDifference, Nat.mul_one, hsum]
    field_simp
  rw [hid, abs_div, abs_of_pos hcard]
  exact (div_le_iff₀ hcard).mpr (by rwa [mul_comm])

/-- It suffices to compare the square at dilation one with the ordinary integer
square mean of the same discrepancy. The constant is uniform in the prime family. -/
def SquareComparison (F : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ p Q, 0 < Q.card → ∀ b : ℝ,
    (∀ᶠ L : ℕ in atTop, integerSquareMean (dilationDifference F p Q) L ≤ b) →
      (dilationDifference F p Q 1)^2 ≤ C*b + η

/-- A single modulus works for every sufficiently long family of distinct prime
dilations. Integer averages are taken after the finite family is fixed. -/
def IntegerDilationCancellation (F : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, 0 < M ∧ ∃ J₀ : ℕ, ∀ p : Nat.Primes,
    ((p : ℕ) : ZMod M) = 1 → ∀ Q : Finset Nat.Primes, J₀ ≤ Q.card →
      ∀ᶠ L : ℕ in atTop, integerSquareMean (dilationDifference F p Q) L ≤ δ

/-- Only one sign-reversing family with small ordinary energy is needed at
each requested precision. The same p and Q witness both conditions. -/
def HasSignedDilationWitness (F : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∃ (p : Nat.Primes) (Q : Finset Nat.Primes), 0 < Q.card ∧
      (∀ q ∈ Q, |F (q : ℕ) + F 1| < ε ∧ |F ((p : ℕ)*(q : ℕ)) - F 1| < 2*ε) ∧
      ∀ᶠ L : ℕ in atTop, integerSquareMean (dilationDifference F p Q) L ≤ δ

theorem limit_zero_of_signed_dilation {F : ℕ → ℝ} (hS : SquareComparison F)
    (hI : HasSignedDilationWitness F) : F 1 = 0 := by
  by_contra hc
  let v := |F 1|
  have hv : 0 < v := abs_pos.mpr hc
  obtain ⟨C,hC,hs⟩ := hS (v^2/4) (by positivity)
  let δ := v^2/(4*C)
  obtain ⟨p,Q,hn,hq,hi⟩ := hI (v/6) (by positivity) δ (by dsimp [δ]; positivity)
  let D := dilationDifference F p Q 1
  have hD : D^2 ≤ C*δ + v^2/4 := hs p Q hn δ hi
  have hclose := discrepancy_at_one F p Q hn hq
  have htri : 2*v ≤ |D + 2*F 1| + |D| := by
    calc
      2*v = |(D+2*F 1)-D| := by simp [v, abs_mul]
      _ ≤ _ := abs_sub _ _
  have hlow : v ≤ |D| := by
    change |D+2*F 1| ≤ 3*(v/6) at hclose
    linarith only [hclose,htri,hv]
  have hsq := pow_le_pow_left₀ hv.le hlow 2
  rw [sq_abs D] at hsq
  have hδ : C*δ = v^2/4 := by dsimp [δ]; field_simp
  rw [hδ] at hD
  nlinarith only [hD,hsq,sq_pos_of_pos hv]

theorem IsCorrelationLimit.signed_witness_of_integer_cancellation {k : ℕ}
    {h : Fin (2*k+1) → ℕ} {F : ℕ → ℝ} (hF : IsCorrelationLimit h F)
    (hI : IntegerDilationCancellation F) : HasSignedDilationWitness F := by
  intro ε hε δ hδ
  obtain ⟨M,hM,J₀,hi⟩ := hI δ hδ
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨p,hp,Q,hcard,_,hq⟩ := hF.prime_semiprime_family M (max 1 J₀) hε
  exact ⟨p,Q,by omega,hq,hi p hp Q (by omega)⟩

theorem limit_zero_of_comparisons {k : ℕ} {h : Fin (2*k+1) → ℕ} {F : ℕ → ℝ}
    (hF : IsCorrelationLimit h F) (hS : SquareComparison F) (hI : IntegerDilationCancellation F) :
    F 1 = 0 :=
  limit_zero_of_signed_dilation hS (hF.signed_witness_of_integer_cancellation hI)

end

end OddLogChowla

end
