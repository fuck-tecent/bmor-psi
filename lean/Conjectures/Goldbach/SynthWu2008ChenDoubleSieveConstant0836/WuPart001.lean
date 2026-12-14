import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.PntQualitative

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: AnalyticNumberTheory.Mertens.Basic

namespace AnalyticNumberTheory.Mertens

open Finset Real

def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime

@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]

theorem primesUpTo_mono {x y : ℕ} (hxy : x ≤ y) : primesUpTo x ⊆ primesUpTo y := by
  intro p hp
  rw [mem_primesUpTo] at hp ⊢
  exact ⟨hp.1, hp.2.trans hxy⟩

theorem primesUpTo_eq_empty_of_le_one {x : ℕ} (hx : x ≤ 1) : primesUpTo x = ∅ := by
  ext p
  simp only [mem_primesUpTo, Finset.notMem_empty, iff_false]
  intro hp'
  have hp2 := hp'.1.two_le
  omega

noncomputable def primeReciprocalSum (x : ℕ) : ℝ :=
  (primesUpTo x).sum fun p => 1 / (p : ℝ)

noncomputable def primeProduct (x : ℕ) : ℝ :=
  (primesUpTo x).prod fun p => 1 - 1 / (p : ℝ)

theorem primeReciprocalSum_nonneg (x : ℕ) : 0 ≤ primeReciprocalSum x := by
  unfold primeReciprocalSum
  exact Finset.sum_nonneg fun p _ => by positivity

theorem primeReciprocalSum_mono : Monotone primeReciprocalSum := by
  intro x y hxy
  unfold primeReciprocalSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (primesUpTo_mono hxy) ?_
  intro p _ _
  positivity

theorem primeFactor_pos {p : ℕ} (hp : p.Prime) :
    0 < 1 - 1 / (p : ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp1)).mpr hp1)

theorem primeProduct_pos (x : ℕ) : 0 < primeProduct x := by
  unfold primeProduct
  exact Finset.prod_pos fun p hp => primeFactor_pos (mem_primesUpTo.mp hp).1

theorem log_primeProduct (x : ℕ) :
    log (primeProduct x) =
      (primesUpTo x).sum (fun p => log (1 - 1 / (p : ℝ))) := by
  unfold primeProduct
  rw [Real.log_prod]
  intro p hp
  exact (primeFactor_pos (mem_primesUpTo.mp hp).1).ne'

theorem abs_log_one_sub_add_le {t : ℝ} (ht0 : 0 < t) (htle : t ≤ 1 / 2) :
    |log (1 - t) + t| ≤ 2 * t ^ 2 := by
  have hpos : 0 < 1 - t := by linarith
  have hne : 1 - t ≠ 0 := ne_of_gt hpos
  have hub : log (1 - t) ≤ -t := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlb : -t - 2 * t ^ 2 ≤ log (1 - t) := by
    have hrec2 : 1 / (1 - t) ≤ 1 + 2 * t := by
      rw [div_le_iff₀ hpos]
      nlinarith
    have hmul : t / (1 - t) ≤ t * (1 + 2 * t) := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left hrec2 (le_of_lt ht0)
    calc
      -t - 2 * t ^ 2 = -(t * (1 + 2 * t)) := by ring
      _ ≤ -(t / (1 - t)) := neg_le_neg hmul
      _ = 1 - (1 - t)⁻¹ := by field_simp [hne]; ring
      _ ≤ log (1 - t) := Real.one_sub_inv_le_log_of_pos hpos
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_log_primeFactor_add_le {p : ℕ} (hp : p.Prime) :
    |log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)| ≤ 2 / (p : ℝ) ^ 2 := by
  have ht0 : 0 < 1 / (p : ℝ) := by
    exact div_pos one_pos (by exact_mod_cast hp.pos)
  have htle : 1 / (p : ℝ) ≤ 1 / 2 := by
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast hp.two_le)
  simpa only [div_pow, one_pow, mul_one_div] using
    abs_log_one_sub_add_le ht0 htle

end AnalyticNumberTheory.Mertens

end

section

-- Source: AnalyticNumberTheory.Mertens.PrimeAbel

private theorem wu92_wuSubtypeSumPrimeAbel {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    (s : Set ℕ) (f : ℕ → A) : (∑' n : s, f n) = ∑' n : ℕ, s.indicator f n :=
  tsum_subtype s f


namespace AnalyticNumberTheory.Mertens

open Filter Finset Real

open Asymptotics

open scoped Topology

noncomputable def primeReciprocalCoeff (n : ℕ) : ℝ :=
  if n.Prime then 1 / (n : ℝ) else 0

theorem primeReciprocalCoeff_nonneg (n : ℕ) : 0 ≤ primeReciprocalCoeff n := by
  simp only [primeReciprocalCoeff]
  split_ifs <;> positivity

theorem primeReciprocalLSeries_eq_primeDirichletSum (s : ℂ) :
    LSeries (fun n => primeReciprocalCoeff n) s =
      ∑' n : ℕ, if n.Prime then (n : ℂ) ^ (-(1 + s)) else 0 := by
  rw [LSeries_def₀ (s := s) (by simp [primeReciprocalCoeff])]
  apply tsum_congr
  intro n
  by_cases hn : n.Prime
  · simp only [primeReciprocalCoeff, hn, ↓reduceIte, div_eq_mul_inv, ← Complex.cpow_neg]
    push_cast
    rw [one_mul]
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne_zero)]
    congr 2
    ring
  · simp [primeReciprocalCoeff, hn]

theorem sum_Icc_primeReciprocalCoeff (n : ℕ) :
    (∑ k ∈ Icc 1 n, primeReciprocalCoeff k) = primeReciprocalSum n := by
  unfold primeReciprocalCoeff primeReciprocalSum primesUpTo
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨_, hkn⟩, hkprime⟩
    exact ⟨Nat.lt_succ_of_le hkn, hkprime⟩
  · rintro ⟨hkn, hkprime⟩
    exact ⟨⟨hkprime.one_lt.le, Nat.le_of_lt_succ hkn⟩, hkprime⟩

theorem primeReciprocalSum_le_one_add_log (n : ℕ) :
    primeReciprocalSum n ≤ 1 + Real.log n := by
  unfold primeReciprocalSum
  calc
    (primesUpTo n).sum (fun p => 1 / (p : ℝ)) ≤
        ∑ k ∈ Icc 1 n, 1 / (k : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [mem_Icc]
        exact ⟨(mem_primesUpTo.mp hp).1.one_le, (mem_primesUpTo.mp hp).2⟩
      · intro p _ _
        positivity
    _ = (harmonic n : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      simp [one_div]
    _ ≤ 1 + Real.log n := harmonic_le_one_add_log n

theorem primeReciprocalSum_isBigO_rpow {r : ℝ} (hr : 0 < r) :
    primeReciprocalSum =O[atTop] fun n : ℕ => (n : ℝ) ^ r := by
  have hsumlog : primeReciprocalSum =O[atTop]
      fun n : ℕ => Real.log (n : ℝ) := by
    apply IsBigO.of_bound 2
    have hlogEvent : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        (eventually_ge_atTop 1)
    filter_upwards [hlogEvent] with n hlog1
    rw [Real.norm_eq_abs, abs_of_nonneg (primeReciprocalSum_nonneg n),
      Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one hlog1)]
    calc
      primeReciprocalSum n ≤ 1 + Real.log n :=
        primeReciprocalSum_le_one_add_log n
      _ ≤ 2 * Real.log n := by linarith
  exact hsumlog.trans
    ((isLittleO_log_rpow_atTop hr).isBigO.comp_tendsto
      tendsto_natCast_atTop_atTop)

theorem primeReciprocalLSeries_eq_mul_integral
    {r : ℝ} (hr : 0 ≤ r) {s : ℂ} (hs : r < s.re)
    (hO : primeReciprocalSum =O[atTop] fun n : ℕ => (n : ℝ) ^ r) :
    LSeries (fun n => primeReciprocalCoeff n) s =
      s * ∫ t in Set.Ioi (1 : ℝ),
        (primeReciprocalSum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [LSeries_eq_mul_integral_of_nonneg primeReciprocalCoeff hr hs]
  · congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    have hsum :
        (∑ k ∈ Icc 1 ⌊t⌋₊, (primeReciprocalCoeff k : ℂ)) =
          (primeReciprocalSum ⌊t⌋₊ : ℂ) := by
      exact_mod_cast sum_Icc_primeReciprocalCoeff ⌊t⌋₊
    rw [hsum]
  · simpa only [sum_Icc_primeReciprocalCoeff] using hO
  · exact primeReciprocalCoeff_nonneg

theorem primeDirichletSum_eq_mul_integral
    {r : ℝ} (hr : 0 ≤ r) {s : ℂ} (hs : r < s.re)
    (hO : primeReciprocalSum =O[atTop] fun n : ℕ => (n : ℝ) ^ r) :
    (∑' n : ℕ, if n.Prime then (n : ℂ) ^ (-(1 + s)) else 0) =
      s * ∫ t in Set.Ioi (1 : ℝ),
        (primeReciprocalSum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← primeReciprocalLSeries_eq_primeDirichletSum]
  exact primeReciprocalLSeries_eq_mul_integral hr hs hO

theorem primeDirichletSum_eq_mul_integral_of_pos
    (ε : ℝ) (hε : 0 < ε) :
    (∑' n : ℕ, if n.Prime then (n : ℂ) ^ (-(1 + (ε : ℂ))) else 0) =
      (ε : ℂ) * ∫ t in Set.Ioi (1 : ℝ),
        (primeReciprocalSum ⌊t⌋₊ : ℂ) *
          (t : ℂ) ^ (-((ε : ℂ) + 1)) := by
  have hr : 0 ≤ ε / 2 := by linarith
  have hrs : ε / 2 < ((ε : ℂ)).re := by simp; linarith
  simpa [add_comm] using
    (primeDirichletSum_eq_mul_integral hr hrs
      (primeReciprocalSum_isBigO_rpow (by linarith : 0 < ε / 2)))

theorem realPrimeDirichletSum_eq_mul_integral_of_pos
    (ε : ℝ) (hε : 0 < ε) :
    (↑(∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + ε))) : ℂ) =
      (ε : ℂ) * ∫ t in Set.Ioi (1 : ℝ),
        (primeReciprocalSum ⌊t⌋₊ : ℂ) *
          (t : ℂ) ^ (-((ε : ℂ) + 1)) := by
  rw [Complex.ofReal_tsum]
  calc
    (∑' p : Nat.Primes, (↑((p : ℝ) ^ (-(1 + ε))) : ℂ)) =
        ∑' n : ℕ, if n.Prime then (n : ℂ) ^ (-(1 + (ε : ℂ))) else 0 := by
      change (∑' p : ↑({n : ℕ | n.Prime} : Set ℕ),
        (↑((p : ℝ) ^ (-(1 + ε))) : ℂ)) = _
      rw [wu92_wuSubtypeSumPrimeAbel {n : ℕ | n.Prime}
        (fun n : ℕ => (↑((n : ℝ) ^ (-(1 + ε))) : ℂ))]
      apply tsum_congr
      intro n
      simp only [Set.indicator, Set.mem_ofPred_eq]
      split_ifs
      · rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
        simp
      · rfl
    _ = _ := primeDirichletSum_eq_mul_integral_of_pos ε hε

end AnalyticNumberTheory.Mertens

end

section

-- Source: AnalyticNumberTheory.Mertens.LogChange

namespace AnalyticNumberTheory.Mertens

open Real Set

private theorem wu93_exp_smul_prime_cpow (ε u : ℝ) :
    Real.exp u •
        ((primeReciprocalSum ⌊Real.exp u⌋₊ : ℂ) *
          (Real.exp u : ℂ) ^ (-((ε : ℂ) + 1))) =
      (primeReciprocalSum ⌊Real.exp u⌋₊ : ℂ) *
        (Real.exp (-(ε * u)) : ℂ) := by
  rw [Complex.real_smul]
  rw [Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero u))]
  rw [← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  simp_rw [Complex.ofReal_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

theorem primeAbel_integral_log_change (ε : ℝ) (_hε : 0 < ε) :
    (∫ x : ℝ in Ioi 1,
        (primeReciprocalSum ⌊x⌋₊ : ℂ) *
          (x : ℂ) ^ (-((ε : ℂ) + 1))) =
      ∫ u : ℝ in Ioi 0,
        (primeReciprocalSum ⌊Real.exp u⌋₊ : ℂ) *
          (Real.exp (-(ε * u)) : ℂ) := by
  rw [← Real.exp_zero]
  rw [← MeasureTheory.integral_comp_exp_Ioi
    (fun x : ℝ =>
      (primeReciprocalSum ⌊x⌋₊ : ℂ) *
        (x : ℂ) ^ (-((ε : ℂ) + 1))) 0]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  exact wu93_exp_smul_prime_cpow ε u

end AnalyticNumberTheory.Mertens

end

section

-- Source: AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem

namespace AnalyticNumberTheory.PrimeDistribution

open Asymptotics Filter Real

open scoped Chebyshev

theorem chebyshevPsi_medium_error :
    ∃ c > 0,
      (Chebyshev.psi - id) =O[atTop]
        fun x : ℝ => x * exp (-c * log x ^ ((1 : ℝ) / 10)) :=
  MediumPNT

end AnalyticNumberTheory.PrimeDistribution

end

section

-- Source: AnalyticNumberTheory.PrimeDistribution.ChebyshevTheta

namespace AnalyticNumberTheory.PrimeDistribution

open Asymptotics Filter Real

open scoped Chebyshev

theorem chebyshevTheta_error :
    (Chebyshev.theta - id) =O[atTop] fun x : ℝ => x / log x := by
  obtain ⟨c, hc, hpsi⟩ := chebyshevPsi_medium_error
  have hlog : ∀ᶠ x : ℝ in atTop, log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (Real.log_pos hx).ne'
  have hsqrt : sqrt =o[atTop] fun x : ℝ => x / log x := by
    apply (isLittleO_mul_iff_isLittleO_div (f := log) (g := sqrt) (h := id) hlog).mp
    change (fun x : ℝ => log x * sqrt x) =o[atTop] (fun x : ℝ => x)
    simpa only [mul_comm] using isLittleO_sqrt_mul_log
  have hpow :
      (fun x : ℝ => (log x ^ ((1 : ℝ) / 10)) ^ (-10 : ℝ))
        =ᶠ[atTop] fun x => log x ^ (-1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [← Real.rpow_mul (Real.log_nonneg hx)]
    norm_num
  have hdecay :
      (fun x : ℝ => exp (-c * log x ^ ((1 : ℝ) / 10)))
        =o[atTop] fun x => log x ^ (-1 : ℝ) := by
    exact
      ((isLittleO_exp_neg_mul_rpow_atTop hc (-10)).comp_tendsto
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_log_atTop)).congr'
        (Eventually.of_forall fun _ => rfl) hpow
  have hmedium :
      (fun x : ℝ => x * exp (-c * log x ^ ((1 : ℝ) / 10)))
        =o[atTop] fun x => x / log x := by
    simpa [Real.rpow_neg_one, div_eq_mul_inv] using
      (isBigO_refl id atTop).mul_isLittleO hdecay
  have hpsi' : (Chebyshev.psi - id) =O[atTop] fun x : ℝ => x / log x :=
    hpsi.trans hmedium.isBigO
  have hdelta : (Chebyshev.psi - Chebyshev.theta) =O[atTop]
      fun x : ℝ => x / log x :=
    Chebyshev.isBigO_psi_sub_theta_sqrt.trans hsqrt.isBigO
  calc
    Chebyshev.theta - id =
        (Chebyshev.psi - id) - (Chebyshev.psi - Chebyshev.theta) := by
      funext x
      simp only [Pi.sub_apply, id_eq]
      ring
    _ =O[atTop] fun x : ℝ => x / log x := hpsi'.sub hdelta

theorem chebyshevTheta_endpoint_error :
    (fun x : ℝ => (Chebyshev.theta x - x) / (x * log x)) =O[atTop]
      fun x : ℝ => 1 / (log x) ^ 2 := by
  have hkernel : (fun x : ℝ => (x * log x)⁻¹) =O[atTop]
      fun x : ℝ => (x * log x)⁻¹ :=
    isBigO_refl _ _
  have h := chebyshevTheta_error.mul hkernel
  refine h.congr' ?_ ?_
  · exact Eventually.of_forall fun x => by simp [div_eq_mul_inv]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog : log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp

end AnalyticNumberTheory.PrimeDistribution

end

section

-- Source: AnalyticNumberTheory.Mertens.PartialSummation

namespace AnalyticNumberTheory.Mertens

open Asymptotics Filter Finset MeasureTheory Real

open scoped Chebyshev

noncomputable def thetaErrorKernel (t : ℝ) : ℝ :=
  (Chebyshev.theta t - t) * (log t + 1) / (t * log t) ^ 2

theorem thetaErrorKernel_eq (t : ℝ) :
    thetaErrorKernel t =
      Chebyshev.theta t * (log t + 1) / (t * log t) ^ 2 -
        t * (log t + 1) / (t * log t) ^ 2 := by
  unfold thetaErrorKernel
  ring

theorem norm_integral_Ioi_le_div_log {f : ℝ → ℝ} {x C : ℝ} (hx : 1 < x)
    (hbound : ∀ t ∈ Set.Ioi x, ‖f t‖ ≤ C * (t⁻¹ / (log t) ^ 2)) :
    ‖∫ t in Set.Ioi x, f t‖ ≤ C / log x := by
  have hk : IntegrableOn (fun t : ℝ => t⁻¹ / (log t) ^ 2) (Set.Ioi x) volume :=
    integrableOn_inv_div_log_sq_Ioi hx
  have hCk : IntegrableOn (fun t : ℝ => C * (t⁻¹ / (log t) ^ 2)) (Set.Ioi x) volume :=
    hk.const_mul C
  calc
    ‖∫ t in Set.Ioi x, f t‖ ≤ ∫ t in Set.Ioi x, C * (t⁻¹ / (log t) ^ 2) := by
      apply MeasureTheory.norm_integral_le_of_norm_le hCk
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hbound t ht
    _ = C * ∫ t in Set.Ioi x, t⁻¹ / (log t) ^ 2 := by rw [integral_const_mul]
    _ = C / log x := by rw [integral_inv_div_log_sq_Ioi hx]; ring

theorem locallyIntegrableOn_theta :
    LocallyIntegrableOn Chebyshev.theta (Set.Ici (2 : ℝ)) volume := by
  let c : ℕ → ℝ := fun p => if p.Prime then log p else 0
  have h : LocallyIntegrableOn
      (fun t : ℝ => (1 : ℝ) * ∑ p ∈ Icc 0 ⌊t⌋₊, c p) (Set.Ici 2) volume := by
    exact locallyIntegrableOn_mul_sum_Icc c (by norm_num) (locallyIntegrableOn_const 1)
  have htheta : Chebyshev.theta = fun t : ℝ => ∑ p ∈ Icc 0 ⌊t⌋₊, c p := by
    ext t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rw [htheta]
  simpa using h

theorem locallyIntegrableOn_thetaErrorKernel :
    LocallyIntegrableOn thetaErrorKernel (Set.Ici 2) volume := by
  have herror : LocallyIntegrableOn (fun t : ℝ => Chebyshev.theta t - t)
      (Set.Ici 2) volume :=
    locallyIntegrableOn_theta.sub
      (ContinuousOn.locallyIntegrableOn (by fun_prop) measurableSet_Ici)
  have hcont : ContinuousOn (fun t : ℝ => (log t + 1) / (t * log t) ^ 2) (Set.Ici 2) := by
    have hlog : ContinuousOn log (Set.Ici 2) := fun t ht => by
      change 2 ≤ t at ht
      exact (Real.continuousAt_log (by linarith)).continuousWithinAt
    refine (hlog.add continuousOn_const).div
      (((continuousOn_id' _).mul hlog).pow 2) fun t ht => ?_
    change 2 ≤ t at ht
    exact pow_ne_zero 2 <| mul_ne_zero (by linarith)
      (Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith))
  unfold thetaErrorKernel
  simpa [mul_div_assoc, mul_comm, mul_left_comm] using
    herror.continuousOn_mul hcont isLocallyClosed_Ici

theorem thetaErrorKernel_isBigO :
    thetaErrorKernel =O[atTop] fun t : ℝ => t⁻¹ / (log t) ^ 2 := by
  obtain ⟨K, hK, htheta⟩ := Asymptotics.isBigO_iff'.mp
    AnalyticNumberTheory.PrimeDistribution.chebyshevTheta_error
  refine Asymptotics.isBigO_iff'.mpr ⟨2 * K, mul_pos (by norm_num) hK, ?_⟩
  filter_upwards [htheta, eventually_ge_atTop (exp 1)] with t hE ht
  have ht0 : 0 < t := lt_of_lt_of_le (exp_pos 1) ht
  have hlog1 : 1 ≤ log t := (Real.le_log_iff_exp_le ht0).mpr ht
  have hlog0 : 0 < log t := lt_of_lt_of_le zero_lt_one hlog1
  have hplus : log t + 1 ≤ 2 * log t := by linarith
  have hEabs : |Chebyshev.theta t - t| ≤ K * (t / log t) := by
    simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs,
      abs_of_pos (div_pos ht0 hlog0)] using hE
  have hfactor : (log t + 1) / (t * log t) ^ 2 ≤ 2 / (t ^ 2 * log t) := by
    field_simp [ne_of_gt ht0, ne_of_gt hlog0]
    linarith [hplus]
  have hfactor0 : 0 ≤ (log t + 1) / (t * log t) ^ 2 := by positivity
  rw [show ‖thetaErrorKernel t‖ = |Chebyshev.theta t - t| *
      ((log t + 1) / (t * log t) ^ 2) by
        unfold thetaErrorKernel
        calc
          |(Chebyshev.theta t - t) * (log t + 1) / (t * log t) ^ 2| =
              |Chebyshev.theta t - t| * |log t + 1| / |(t * log t) ^ 2| := by
                rw [abs_div, abs_mul]
          _ = |Chebyshev.theta t - t| * ((log t + 1) / (t * log t) ^ 2) := by
                rw [abs_of_nonneg (by linarith : 0 ≤ log t + 1),
                  abs_of_nonneg (sq_nonneg (t * log t))]
                ring]
  calc
    |Chebyshev.theta t - t| * ((log t + 1) / (t * log t) ^ 2) ≤
        (K * (t / log t)) * ((log t + 1) / (t * log t) ^ 2) :=
      mul_le_mul_of_nonneg_right hEabs hfactor0
    _ ≤ (K * (t / log t)) * (2 / (t ^ 2 * log t)) :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = (2 * K) * ‖t⁻¹ / (log t) ^ 2‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < t⁻¹ / (log t) ^ 2)]
      have htne : t ≠ 0 := ne_of_gt ht0
      have hlogne : log t ≠ 0 := ne_of_gt hlog0
      field_simp [htne, hlogne]

theorem integrableOn_thetaErrorKernel :
    IntegrableOn thetaErrorKernel (Set.Ioi 2) volume := by
  let g : ℝ → ℝ := fun t => t⁻¹ / (log t) ^ 2
  have hgIoi : IntegrableOn g (Set.Ioi 2) volume := by
    have htwo : (1 : ℝ) < 2 := by norm_num
    simpa only [g] using integrableOn_inv_div_log_sq_Ioi htwo
  have hgTop : IntegrableAtFilter g atTop volume :=
    ⟨Set.Ioi 2, Ioi_mem_atTop 2, hgIoi⟩
  have hO : thetaErrorKernel =O[atTop] g := by
    simpa [g] using thetaErrorKernel_isBigO
  exact (locallyIntegrableOn_thetaErrorKernel.integrableOn_of_isBigO_atTop hO hgTop).mono_set
    Set.Ioi_subset_Ici_self

noncomputable def mertensSecondConstant : ℝ :=
  -log (log 2) + 1 / log 2 + ∫ t in Set.Ioi (2 : ℝ), thetaErrorKernel t

theorem thetaErrorKernel_interval_sub_total_eq_neg_tail {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in 2..x, thetaErrorKernel t) -
        ∫ t in Set.Ioi (2 : ℝ), thetaErrorKernel t =
      -∫ t in Set.Ioi x, thetaErrorKernel t := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi integrableOn_thetaErrorKernel hx
  linarith

theorem theta_weighted_integral_decomposition {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in 2..x, Chebyshev.theta t * (log t + 1) / (t * log t) ^ 2) =
      (∫ t in 2..x, t * (log t + 1) / (t * log t) ^ 2) +
        ∫ t in 2..x, thetaErrorKernel t := by
  let q : ℝ → ℝ := fun t => (log t + 1) / (t * log t) ^ 2
  have hq : ContinuousOn q (Set.Ici 2) := by
    have hlog : ContinuousOn log (Set.Ici 2) := fun t ht => by
      change 2 ≤ t at ht
      exact (Real.continuousAt_log (by linarith)).continuousWithinAt
    refine (hlog.add continuousOn_const).div
      (((continuousOn_id' _).mul hlog).pow 2) fun t ht => ?_
    change 2 ≤ t at ht
    exact pow_ne_zero 2 <| mul_ne_zero (by linarith)
      (Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith))
  have htheta_local : LocallyIntegrableOn (fun t : ℝ => q t * Chebyshev.theta t)
      (Set.Ici 2) volume :=
    locallyIntegrableOn_theta.continuousOn_mul hq isLocallyClosed_Ici
  have hmain_local : LocallyIntegrableOn (fun t : ℝ => t * q t) (Set.Ici 2) volume :=
    ((continuousOn_id' _).mul hq).locallyIntegrableOn measurableSet_Ici
  have htheta_int : IntervalIntegrable (fun t : ℝ => q t * Chebyshev.theta t) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact htheta_local.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc
  have hmain_int : IntervalIntegrable (fun t : ℝ => t * q t) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact hmain_local.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc
  calc
    (∫ t in 2..x, Chebyshev.theta t * (log t + 1) / (t * log t) ^ 2) =
        ∫ t in 2..x, q t * Chebyshev.theta t := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [q]
      ring
    _ = (∫ t in 2..x, t * q t) + ∫ t in 2..x, (q t * Chebyshev.theta t - t * q t) := by
      rw [intervalIntegral.integral_sub htheta_int hmain_int]
      ring
    _ = (∫ t in 2..x, t * (log t + 1) / (t * log t) ^ 2) +
        ∫ t in 2..x, thetaErrorKernel t := by
      congr 1
      · apply intervalIntegral.integral_congr
        intro t _
        dsimp [q]
        ring
      · apply intervalIntegral.integral_congr
        intro t _
        dsimp [q]
        rw [mul_comm ((log t + 1) / (t * log t) ^ 2) (Chebyshev.theta t)]
        calc
          Chebyshev.theta t * ((log t + 1) / (t * log t) ^ 2) -
              t * ((log t + 1) / (t * log t) ^ 2) =
            Chebyshev.theta t * (log t + 1) / (t * log t) ^ 2 -
              t * (log t + 1) / (t * log t) ^ 2 := by ring
          _ = thetaErrorKernel t := (thetaErrorKernel_eq t).symm

theorem thetaErrorKernel_tail_eventually :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ‖∫ t in Set.Ioi x, thetaErrorKernel t‖ ≤ C / log x := by
  obtain ⟨C, hC, hO⟩ := Asymptotics.isBigO_iff'.mp thetaErrorKernel_isBigO
  obtain ⟨A, hA⟩ := eventually_atTop.mp hO
  refine ⟨C, hC, eventually_atTop.mpr ⟨max 2 A, fun x hx => ?_⟩⟩
  have hx1 : 1 < x := by linarith [le_max_left 2 A]
  apply norm_integral_Ioi_le_div_log hx1
  intro t ht
  have hAt : A ≤ t := le_trans (le_max_right 2 A |>.trans hx) ht.le
  have ht1 : 1 < t := lt_of_lt_of_le hx1 ht.le
  have ht0 : 0 < t := by linarith
  have hlog : 0 < log t := Real.log_pos ht1
  have hgt : 0 < t⁻¹ / (log t) ^ 2 :=
    div_pos (inv_pos.mpr ht0) (sq_pos_of_pos hlog)
  simpa only [Real.norm_eq_abs, abs_of_pos hgt] using hA t hAt

private theorem wu85_deriv_inv_mul_log {x : ℝ} (hx : 2 ≤ x) :
    deriv (fun u : ℝ => (u * log u)⁻¹) x =
      -(log x + 1) / (x * log x) ^ 2 := by
  have hx0 : x ≠ 0 := by linarith
  have hxlog : log x ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
  change deriv (id * log)⁻¹ x = _
  convert ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)).inv
    (mul_ne_zero hx0 hxlog) |>.deriv using 1
  simp only [Pi.mul_apply, id_eq, one_mul]
  field_simp [hx0, hxlog]

theorem primeReciprocalSum_eq_theta_abel {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum ⌊x⌋₊ =
      (x * log x)⁻¹ * Chebyshev.theta x -
        ∫ t in 2..x,
          deriv (fun u : ℝ => (u * log u)⁻¹) t * Chebyshev.theta t := by
  let a : ℕ → ℝ := Set.indicator (Set.ofPred Nat.Prime) fun n ↦ log n
  unfold primeReciprocalSum primesUpTo
  rw [Nat.range_succ_eq_Icc_zero, sum_filter]
  trans ∑ n ∈ Icc 0 ⌊x⌋₊, (n * log n)⁻¹ * a n
  · refine sum_congr rfl fun n hn ↦ ?_
    split_ifs with hp
    · have hlog : log (n : ℝ) ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one
          (by exact_mod_cast hp.pos) (by exact_mod_cast hp.ne_one)
      simp [a, hp]
      field_simp
    · simp [a, hp]
  rw [sum_mul_eq_sub_integral_mul₁ a (f := fun u : ℝ => (u * log u)⁻¹)
    (by simp [a]) (by simp [a]) x]
  · rw [← intervalIntegral.integral_of_le hx]
    simp only [a, Set.indicator_apply, sum_filter, Chebyshev.theta_eq_sum_Icc]
    grind
  · intro z hz
    have hz0 : z ≠ 0 := by linarith [hz.1]
    have hzlog : log z ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [hz.1]) (by linarith [hz.1])
    exact ((hasDerivAt_id z).mul (Real.hasDerivAt_log hz0)).inv (mul_ne_zero hz0 hzlog) |>.differentiableAt
  · refine ContinuousOn.integrableOn_Icc fun z hz ↦ ?_
    have hcont : ContinuousOn (fun y : ℝ => -(log y + 1) / (y * log y) ^ 2) (Set.Icc 2 x) := by
      have hlogcont : ContinuousOn log (Set.Icc 2 x) := fun y hy ↦
        (Real.continuousAt_log (by linarith [hy.1])).continuousWithinAt
      refine (hlogcont.add continuousOn_const).neg.div
        (((continuousOn_id' (Set.Icc 2 x)).mul hlogcont).pow 2) fun y hy ↦ ?_
      exact pow_ne_zero 2 <| mul_ne_zero (by linarith [hy.1])
        (Real.log_ne_zero_of_pos_of_ne_one (by linarith [hy.1]) (by linarith [hy.1]))
    exact (ContinuousOn.congr hcont fun y hy ↦ wu85_deriv_inv_mul_log hy.1) z hz

theorem primeReciprocalSum_eq_theta_div_mul_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum ⌊x⌋₊ =
      Chebyshev.theta x / (x * log x) +
        ∫ t in 2..x, Chebyshev.theta t * (log t + 1) / (t * log t) ^ 2 := by
  rw [primeReciprocalSum_eq_theta_abel hx]
  rw [show (x * log x)⁻¹ * Chebyshev.theta x = Chebyshev.theta x / (x * log x) by ring,
    sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht2 : 2 ≤ t := by
    rcases Set.mem_uIcc.mp ht with h | h
    · exact h.1
    · linarith [h.2]
  change -(deriv (fun u : ℝ => (u * log u)⁻¹) t * Chebyshev.theta t) = _
  rw [wu85_deriv_inv_mul_log ht2]
  ring

theorem theta_abel_main_term {x : ℝ} (hx : 2 ≤ x) :
    x / (x * log x) +
        ∫ t in 2..x, t * (log t + 1) / (t * log t) ^ 2 =
      log (log x) + (-log (log 2) + 1 / log 2) := by
  have hx1 : 1 < x := by linarith
  have hkernel :
      (∫ t in 2..x, t * (log t + 1) / (t * log t) ^ 2) =
        ∫ t in 2..x, (t⁻¹ / log t + t⁻¹ / log t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht2 : 2 ≤ t := by
      rcases Set.mem_uIcc.mp ht with h | h
      · exact h.1
      · linarith [h.2]
    have ht0 : t ≠ 0 := by linarith
    have htlog : log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one
      (by linarith) (by linarith)
    field_simp
  have hfirst : IntervalIntegrable (fun t : ℝ => t⁻¹ / log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    fun_prop (disch := grind [Real.log_pos, Set.uIcc])
  have hsecond : IntervalIntegrable (fun t : ℝ => t⁻¹ / log t ^ 2) volume 2 x := by
    have hlog : ContinuousOn log (Set.uIcc (2 : ℝ) x) := fun t ht ↦
      (Real.continuousAt_log (by
        rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1, h.2])).continuousWithinAt
    have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 2 x) :=
      (continuousOn_id' _).inv₀ fun t ht ↦ by
        rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1, h.2]
    apply ContinuousOn.intervalIntegrable
    exact hinv.div (hlog.pow 2) fun t ht ↦ pow_ne_zero 2 <|
      Real.log_ne_zero_of_pos_of_ne_one
        (by rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1, h.2])
        (by rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1, h.2])
  rw [hkernel, intervalIntegral.integral_add hfirst hsecond,
    integral_inv_div_log (by norm_num) hx1, integral_inv_div_log_sq (by norm_num) hx1]
  field_simp
  ring

theorem mertensSecond_error_decomposition {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum ⌊x⌋₊ - (log (log x) + mertensSecondConstant) =
      (Chebyshev.theta x - x) / (x * log x) -
        ∫ t in Set.Ioi x, thetaErrorKernel t := by
  have habel := primeReciprocalSum_eq_theta_div_mul_log_add_integral hx
  have hmain := theta_abel_main_term hx
  have hsplit := theta_weighted_integral_decomposition hx
  have htail := thetaErrorKernel_interval_sub_total_eq_neg_tail hx
  have hend : Chebyshev.theta x / (x * log x) - x / (x * log x) =
      (Chebyshev.theta x - x) / (x * log x) := by ring
  unfold mertensSecondConstant
  linarith

theorem mertensSecond_eventually :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      |primeReciprocalSum ⌊x⌋₊ - (log (log x) + mertensSecondConstant)| ≤
        C / log x := by
  obtain ⟨C₁, hC₁, hendpoint⟩ := Asymptotics.isBigO_iff'.mp
    AnalyticNumberTheory.PrimeDistribution.chebyshevTheta_endpoint_error
  obtain ⟨C₂, hC₂, htail⟩ := thetaErrorKernel_tail_eventually
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  filter_upwards [htail, hendpoint,
    eventually_ge_atTop (max 2 (exp 1) : ℝ)] with x htailx hendpointx hx
  have hx2 : 2 ≤ x := le_trans (le_max_left 2 (exp 1)) hx
  have hxexp : exp 1 ≤ x := le_trans (le_max_right 2 (exp 1)) hx
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos 1) hxexp
  have hlog1 : 1 ≤ log x := (Real.le_log_iff_exp_le hx0).mpr hxexp
  have hlog0 : 0 < log x := lt_of_lt_of_le zero_lt_one hlog1
  rw [mertensSecond_error_decomposition hx2]
  calc
    |(Chebyshev.theta x - x) / (x * log x) -
        ∫ t in Set.Ioi x, thetaErrorKernel t| ≤
          |(Chebyshev.theta x - x) / (x * log x)| +
          |∫ t in Set.Ioi x, thetaErrorKernel t| := by
            simpa [sub_eq_add_neg] using abs_add_le
              ((Chebyshev.theta x - x) / (x * log x))
              (-(∫ t in Set.Ioi x, thetaErrorKernel t))
    _ ≤ C₁ / (log x) ^ 2 + C₂ / log x := by
      have hsum := add_le_add hendpointx htailx
      calc
        |(Chebyshev.theta x - x) / (x * log x)| +
            |∫ t in Set.Ioi x, thetaErrorKernel t| ≤
            C₁ * (1 / (log x) ^ 2) + C₂ / log x := by
              simpa only [Real.norm_eq_abs,
                abs_of_pos (by positivity : 0 < 1 / (log x) ^ 2)] using hsum
        _ = C₁ / (log x) ^ 2 + C₂ / log x := by ring
    _ ≤ (C₁ + C₂) / log x := by
      have hsq : log x ≤ (log x) ^ 2 := by nlinarith
      have hfirst : C₁ / (log x) ^ 2 ≤ C₁ / log x := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le hlog0 hsq) hC₁.le
      calc
        C₁ / (log x) ^ 2 + C₂ / log x ≤ C₁ / log x + C₂ / log x := by
          exact add_le_add hfirst le_rfl
        _ = (C₁ + C₂) / log x := by ring

theorem mertensSecond_isBigO :
    (fun n : ℕ => primeReciprocalSum n -
      (log (log (n : ℝ)) + mertensSecondConstant)) =O[atTop]
      fun n => 1 / log (n : ℝ) := by
  obtain ⟨D, _hD, hD_bound⟩ := mertensSecond_eventually
  have hreal :
      (fun x : ℝ => primeReciprocalSum ⌊x⌋₊ -
        (log (log x) + mertensSecondConstant)) =O[atTop]
        fun x : ℝ => 1 / log x := by
    apply Asymptotics.IsBigO.of_bound D
    filter_upwards [hD_bound, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 < log x := Real.log_pos hx1
    simpa [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlog),
      div_eq_mul_inv, abs_of_pos hlog] using hx
  simpa [Nat.floor_natCast] using hreal.natCast_atTop

theorem mertensSecond_nat :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      |primeReciprocalSum n - (log (log n) + mertensSecondConstant)| ≤
        C / log n := by
  obtain ⟨C, hC, hbound⟩ :=
    Asymptotics.bound_of_isBigO_nat_atTop mertensSecond_isBigO
  refine ⟨C, hC, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < log (n : ℝ) := Real.log_pos hn1
  have hne : 1 / log (n : ℝ) ≠ 0 :=
    one_div_ne_zero (ne_of_gt hlog)
  simpa [Nat.floor_natCast, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hlog), abs_of_pos hlog, div_eq_mul_inv]
    using hbound hne

theorem primeReciprocalSum_range_le :
    ∃ E : ℝ, 0 < E ∧ ∀ a b : ℕ, 3 ≤ a → a ≤ b →
      primeReciprocalSum b - primeReciprocalSum (a - 1) ≤
        log (log (b : ℝ) / log (a : ℝ)) + E := by
  obtain ⟨C, hC, hM⟩ := mertensSecond_nat
  let E : ℝ := log 2 + 2 * C / log 2
  refine ⟨E, ?_, ?_⟩
  · dsimp [E]
    positivity
  · intro a b ha hb
    have hb2 : 2 ≤ b := by omega
    have ha2 : 2 ≤ a - 1 := by omega
    have hMb : primeReciprocalSum b ≤
        log (log (b : ℝ)) + mertensSecondConstant + C / log (b : ℝ) := by
      have h := hM b hb2
      have hle : primeReciprocalSum b - (log (log (b : ℝ)) + mertensSecondConstant) ≤
          C / log (b : ℝ) := (abs_le.mp h).2
      linarith
    have hMa : log (log ((a - 1 : ℕ) : ℝ)) + mertensSecondConstant -
          C / log ((a - 1 : ℕ) : ℝ) ≤ primeReciprocalSum (a - 1) := by
      have h := hM (a - 1) ha2
      have hge : -(C / log ((a - 1 : ℕ) : ℝ)) ≤
          primeReciprocalSum (a - 1) - (log (log ((a - 1 : ℕ) : ℝ)) + mertensSecondConstant) :=
        (abs_le.mp h).1
      linarith
    have hdiff : primeReciprocalSum b - primeReciprocalSum (a - 1) ≤
        log (log (b : ℝ)) - log (log ((a - 1 : ℕ) : ℝ)) +
          C / log (b : ℝ) + C / log ((a - 1 : ℕ) : ℝ) := by
      linarith
    have hlogb : 0 < log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
    have hloga1 : 0 < log ((a - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < a - 1))
    have hloga : 0 < log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
    have hlogratio : log (log (b : ℝ)) - log (log ((a - 1 : ℕ) : ℝ)) =
        log (log (b : ℝ) / log ((a - 1 : ℕ) : ℝ)) := by
      rw [← Real.log_div (ne_of_gt hlogb) (ne_of_gt hloga1)]
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hratio_le : log (a : ℝ) / log ((a - 1 : ℕ) : ℝ) ≤ 2 := by
      have hla : log (a : ℝ) ≤ log 2 + log ((a - 1 : ℕ) : ℝ) := by
        have ha_le : (a : ℝ) ≤ 2 * ((a - 1 : ℕ) : ℝ) := by
          have : a ≤ 2 * (a - 1) := by omega
          exact_mod_cast this
        calc
          log (a : ℝ) ≤ log (2 * ((a - 1 : ℕ) : ℝ)) :=
            Real.log_le_log (by positivity) ha_le
          _ = log 2 + log ((a - 1 : ℕ) : ℝ) :=
            Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : ((a - 1 : ℕ) : ℝ) ≠ 0)
      have hla1ge : log 2 ≤ log ((a - 1 : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ a - 1))
      rw [div_le_iff₀ hloga1]
      nlinarith
    have hratio_ge : 1 ≤ log (a : ℝ) / log ((a - 1 : ℕ) : ℝ) := by
      have hge : log ((a - 1 : ℕ) : ℝ) ≤ log (a : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < a - 1))
          (by exact_mod_cast (by omega : a - 1 ≤ a))
      rw [le_div_iff₀ hloga1]
      simpa using hge
    have hsplit : log (log (b : ℝ) / log ((a - 1 : ℕ) : ℝ)) =
        log (log (b : ℝ) / log (a : ℝ)) + log (log (a : ℝ) / log ((a - 1 : ℕ) : ℝ)) := by
      have hprod : log (b : ℝ) / log ((a - 1 : ℕ) : ℝ) =
          log (b : ℝ) / log (a : ℝ) * (log (a : ℝ) / log ((a - 1 : ℕ) : ℝ)) := by
        field_simp [hloga.ne', hloga1.ne']
      rw [hprod]
      exact Real.log_mul (div_ne_zero (ne_of_gt hlogb) (ne_of_gt hloga))
        (div_ne_zero (ne_of_gt hloga) (ne_of_gt hloga1))
    have hratio_log : log (log (a : ℝ) / log ((a - 1 : ℕ) : ℝ)) ≤ log 2 :=
      Real.log_le_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hratio_ge) hratio_le
    have htail : C / log (b : ℝ) + C / log ((a - 1 : ℕ) : ℝ) ≤ 2 * C / log 2 := by
      have hb1 : log 2 ≤ log (b : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ b))
      have ha1 : log 2 ≤ log ((a - 1 : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ a - 1))
      have hb_inv : 1 / log (b : ℝ) ≤ 1 / log 2 := one_div_le_one_div_of_le hlog2 hb1
      have ha_inv : 1 / log ((a - 1 : ℕ) : ℝ) ≤ 1 / log 2 :=
        one_div_le_one_div_of_le hlog2 ha1
      have hsum : 1 / log (b : ℝ) + 1 / log ((a - 1 : ℕ) : ℝ) ≤ 2 / log 2 := by
        calc
          1 / log (b : ℝ) + 1 / log ((a - 1 : ℕ) : ℝ)
              ≤ 1 / log 2 + 1 / log 2 := add_le_add hb_inv ha_inv
          _ = 2 / log 2 := by ring
      calc
        C / log (b : ℝ) + C / log ((a - 1 : ℕ) : ℝ)
            = C * (1 / log (b : ℝ) + 1 / log ((a - 1 : ℕ) : ℝ)) := by ring
        _ ≤ C * (2 / log 2) := mul_le_mul_of_nonneg_left hsum hC.le
        _ = 2 * C / log 2 := by ring
    calc
      primeReciprocalSum b - primeReciprocalSum (a - 1)
          ≤ log (log (b : ℝ)) - log (log ((a - 1 : ℕ) : ℝ)) +
              C / log (b : ℝ) + C / log ((a - 1 : ℕ) : ℝ) := hdiff
      _ = log (log (b : ℝ) / log ((a - 1 : ℕ) : ℝ)) +
              C / log (b : ℝ) + C / log ((a - 1 : ℕ) : ℝ) := by rw [hlogratio]
      _ = log (log (b : ℝ) / log (a : ℝ)) +
              log (log (a : ℝ) / log ((a - 1 : ℕ) : ℝ)) +
              C / log (b : ℝ) + C / log ((a - 1 : ℕ) : ℝ) := by rw [hsplit]
      _ ≤ log (log (b : ℝ) / log (a : ℝ)) + log 2 +
              C / log (b : ℝ) + C / log ((a - 1 : ℕ) : ℝ) := by
            linarith
      _ ≤ log (log (b : ℝ) / log (a : ℝ)) + (log 2 + 2 * C / log 2) := by
            linarith
      _ = log (log (b : ℝ) / log (a : ℝ)) + E := by rfl

theorem primeReciprocalSum_range_eq (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ (Finset.range (b + 1)).filter (fun p => p.Prime ∧ a ≤ p), 1 / (p : ℝ)) =
      primeReciprocalSum b - primeReciprocalSum (a - 1) := by
  have hsmall : (Finset.range (b + 1)).filter (fun p => p.Prime ∧ p < a) =
      (Finset.range a).filter Nat.Prime := by
    ext p
    constructor
    · intro hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp with ⟨hp1, hp2⟩
      exact ⟨by simpa using hp2.2, hp2.1⟩
    · intro hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp with ⟨hp1, hp2⟩
      have hp_lt : p < a := by simpa using hp1
      exact ⟨by simpa using (by omega : p < b + 1), ⟨hp2, hp_lt⟩⟩
  have hsplit :
      (∑ p ∈ (Finset.range (b + 1)).filter (fun p => p.Prime ∧ a ≤ p), 1 / (p : ℝ)) +
      (∑ p ∈ (Finset.range (b + 1)).filter (fun p => p.Prime ∧ p < a), 1 / (p : ℝ)) =
      (∑ p ∈ (Finset.range (b + 1)).filter Nat.Prime, 1 / (p : ℝ)) := by
    have h₁ : (∑ p ∈ (Finset.range (b + 1)).filter (fun p => p.Prime ∧ a ≤ p), 1 / (p : ℝ)) =
        (∑ p ∈ ((Finset.range (b + 1)).filter Nat.Prime).filter (fun p => a ≤ p), 1 / (p : ℝ)) := by
      congr 1
      ext p
      simp [Finset.filter_filter, and_comm]
    have h₂ : (∑ p ∈ (Finset.range (b + 1)).filter (fun p => p.Prime ∧ p < a), 1 / (p : ℝ)) =
        (∑ p ∈ ((Finset.range (b + 1)).filter Nat.Prime).filter (fun p => ¬ a ≤ p), 1 / (p : ℝ)) := by
      congr 1
      ext p
      simp [Finset.filter_filter, and_comm, not_le]
    rw [h₁, h₂]
    simpa [Finset.filter_filter, and_comm, and_assoc] using
      (Finset.sum_filter_add_sum_filter_not
        ((Finset.range (b + 1)).filter Nat.Prime) (fun p => a ≤ p) (fun p => 1 / (p : ℝ)))
  have hsmallsum : (∑ p ∈ (Finset.range (b + 1)).filter (fun p => p.Prime ∧ p < a), 1 / (p : ℝ)) =
      primeReciprocalSum (a - 1) := by
    rw [hsmall]
    unfold primeReciprocalSum primesUpTo
    congr 1
    rw [Nat.sub_add_cancel ha]
  have htotal : (∑ p ∈ (Finset.range (b + 1)).filter Nat.Prime, 1 / (p : ℝ)) =
      primeReciprocalSum b := rfl
  linarith

theorem primeReciprocal_doubleSum_eq (A B : Finset ℕ) :
    (∑ p ∈ A, ∑ q ∈ B, 1 / ((p : ℝ) * (q : ℝ))) =
      (∑ p ∈ A, 1 / (p : ℝ)) * (∑ q ∈ B, 1 / (q : ℝ)) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  ring

end AnalyticNumberTheory.Mertens

end

section

-- Source: AnalyticNumberTheory.Mertens.Product

namespace AnalyticNumberTheory.Mertens

open Finset Real Set MeasureTheory

open Filter Topology

noncomputable def logarithmicCorrection (x : ℕ) : ℝ :=
  (primesUpTo x).sum fun p => -log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)

noncomputable def logarithmicCorrectionTerm (p : ℕ) : ℝ :=
  if p.Prime then -log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) else 0

noncomputable def logarithmicCorrectionLimit : ℝ :=
  ∑' p : ℕ, logarithmicCorrectionTerm p

theorem logarithmicCorrection_eq_sum_range (x : ℕ) :
    logarithmicCorrection x =
      ∑ p ∈ Finset.range (x + 1), logarithmicCorrectionTerm p := by
  unfold logarithmicCorrection primesUpTo logarithmicCorrectionTerm
  rw [Finset.sum_filter]

private theorem wu88_summable_two_div_nat_sq : Summable (fun p : ℕ => 2 / (p : ℝ) ^ 2) := by
  simpa [div_eq_mul_inv] using
    ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num : (1 : ℕ) < 2)).mul_left 2

private theorem wu88_norm_logarithmicCorrectionTerm_le (p : ℕ) :
    ‖logarithmicCorrectionTerm p‖ ≤ 2 / (p : ℝ) ^ 2 := by
  unfold logarithmicCorrectionTerm
  split_ifs with hp
  · rw [Real.norm_eq_abs]
    calc
      |-log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)| =
          |-(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))| := by congr 1; ring
      _ = |log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)| := abs_neg _
      _ ≤ 2 / (p : ℝ) ^ 2 := abs_log_primeFactor_add_le hp
  · simp only [norm_zero]
    positivity

theorem summable_logarithmicCorrectionTerm : Summable logarithmicCorrectionTerm :=
  wu88_summable_two_div_nat_sq.of_norm_bounded wu88_norm_logarithmicCorrectionTerm_le

theorem logarithmicCorrectionLimit_sub_eq_tail (x : ℕ) :
    logarithmicCorrectionLimit - logarithmicCorrection x =
      ∑' n : ℕ, logarithmicCorrectionTerm (n + (x + 1)) := by
  have htail := summable_logarithmicCorrectionTerm.sum_add_tsum_nat_add (x + 1)
  rw [← logarithmicCorrection_eq_sum_range] at htail
  unfold logarithmicCorrectionLimit
  linarith

theorem logarithmicCorrection_tail_norm_le (x : ℕ) :
    ‖logarithmicCorrectionLimit - logarithmicCorrection x‖ ≤
      ∑' n : ℕ, 2 / ((n + (x + 1) : ℕ) : ℝ) ^ 2 := by
  rw [logarithmicCorrectionLimit_sub_eq_tail]
  apply tsum_of_norm_bounded
  · exact ((summable_nat_add_iff (f := fun p : ℕ => 2 / (p : ℝ) ^ 2) (x + 1)).2
      wu88_summable_two_div_nat_sq).hasSum
  · intro n
    exact wu88_norm_logarithmicCorrectionTerm_le (n + (x + 1))

theorem shifted_reciprocal_square_tail_le (x : ℕ) (hx : 1 ≤ x) :
    ∑' n : ℕ, 2 / ((n + (x + 1) : ℕ) : ℝ) ^ 2 ≤ 2 / (x : ℝ) := by
  have hxR : 0 < (x : ℝ) := by
    exact_mod_cast (show 0 < x by omega)
  let f : ℝ → ℝ := fun t => 2 * t ^ (-2 : ℝ)
  have hanti0 : AntitoneOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi 0) :=
    antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num)
  have hanti : AntitoneOn f (Ici (x : ℝ)) := by
    intro a ha b hb hab
    have ha0 : 0 < a := lt_of_lt_of_le hxR ha
    have hb0 : 0 < b := lt_of_lt_of_le hxR hb
    exact mul_le_mul_of_nonneg_left (hanti0 ha0 hb0 hab) (by norm_num)
  have hint : IntegrableOn f (Ioi (x : ℝ)) volume := by
    exact (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hxR).const_mul 2
  have hnonneg : ∀ t ∈ Ioi (x : ℝ), 0 ≤ f t := by
    intro t ht
    exact mul_nonneg (by norm_num)
      (Real.rpow_nonneg (le_of_lt (lt_trans hxR ht)) _)
  have hsum : ∑' n : ℕ, f (n + x + 1 : ℕ) ≤ ∫ t in Ioi (x : ℝ), f t :=
    hanti.tsum_comp_add_le_integral x hint hnonneg
  calc
    ∑' n : ℕ, 2 / ((n + (x + 1) : ℕ) : ℝ) ^ 2 =
        ∑' n : ℕ, f (n + x + 1 : ℕ) := by
          apply tsum_congr
          intro n
          dsimp [f]
          have hp : 0 < ((n + x + 1 : ℕ) : ℝ) := by positivity
          have hcast : ((n + (x + 1) : ℕ) : ℝ) = (n + x + 1 : ℕ) := by
            push_cast
            ring
          rw [hcast, Real.rpow_neg (le_of_lt hp)]
          norm_num
          ring
    _ ≤ ∫ t in Ioi (x : ℝ), f t := hsum
    _ = 2 / (x : ℝ) := by
      dsimp [f]
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hxR]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num,
        Real.rpow_neg (le_of_lt hxR)]
      field_simp
      simp

theorem logarithmicCorrection_tail_norm_le_div (x : ℕ) (hx : 1 ≤ x) :
    ‖logarithmicCorrectionLimit - logarithmicCorrection x‖ ≤ 2 / (x : ℝ) :=
  (logarithmicCorrection_tail_norm_le x).trans
    (shifted_reciprocal_square_tail_le x hx)

theorem logarithmicCorrection_tail_isBigO :
    (fun n : ℕ => logarithmicCorrectionLimit - logarithmicCorrection n) =O[atTop]
      fun n => 1 / log (n : ℝ) := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n : ℝ) := by positivity
  have hlog0 : 0 < log (n : ℝ) := Real.log_pos hn1
  have hlog_le : log (n : ℝ) ≤ n := by
    have h := Real.log_le_sub_one_of_pos hn0
    linarith
  have hinv : 1 / (n : ℝ) ≤ 1 / log (n : ℝ) :=
    one_div_le_one_div_of_le hlog0 hlog_le
  calc
    ‖logarithmicCorrectionLimit - logarithmicCorrection n‖ ≤ 2 / (n : ℝ) :=
      logarithmicCorrection_tail_norm_le_div n (by omega)
    _ ≤ 2 * ‖1 / log (n : ℝ)‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlog0)]
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)

theorem neg_log_primeProduct_eq_reciprocal_add_correction (x : ℕ) :
    -log (primeProduct x) = primeReciprocalSum x + logarithmicCorrection x := by
  rw [log_primeProduct]
  unfold primeReciprocalSum logarithmicCorrection
  rw [← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem log_primeProduct_error_eq (n : ℕ) :
    log (primeProduct n) + log (log (n : ℝ)) +
        (mertensSecondConstant + logarithmicCorrectionLimit) =
      -(primeReciprocalSum n -
          (log (log (n : ℝ)) + mertensSecondConstant)) +
        (logarithmicCorrectionLimit - logarithmicCorrection n) := by
  have h := neg_log_primeProduct_eq_reciprocal_add_correction n
  linarith

theorem log_primeProduct_mertens_isBigO :
    (fun n : ℕ => log (primeProduct n) + log (log (n : ℝ)) +
      (mertensSecondConstant + logarithmicCorrectionLimit)) =O[atTop]
      fun n => 1 / log (n : ℝ) := by
  refine (mertensSecond_isBigO.neg_left.add logarithmicCorrection_tail_isBigO).congr_left ?_
  intro n
  exact (log_primeProduct_error_eq n).symm

theorem exp_log_primeProduct_error_isBigO :
    (fun n : ℕ => exp (log (primeProduct n) + log (log (n : ℝ)) +
      (mertensSecondConstant + logarithmicCorrectionLimit)) - 1) =O[atTop]
      fun n => 1 / log (n : ℝ) := by
  let E : ℕ → ℝ := fun n => log (primeProduct n) + log (log (n : ℝ)) +
    (mertensSecondConstant + logarithmicCorrectionLimit)
  have hE : E =O[atTop] fun n => 1 / log (n : ℝ) := by
    simpa [E] using log_primeProduct_mertens_isBigO
  have hE0 : Tendsto E atTop (𝓝 0) := by
    exact hE.trans_tendsto (by
      simpa [Function.comp_def, one_div] using
        Real.inv_log_isLittleO_one.comp_tendsto tendsto_natCast_atTop_atTop)
  have hexp : (fun n : ℕ => exp (E n) - 1) =O[atTop] E := by
    simpa [Function.comp_def, Finset.sum_range_succ] using
      (Real.exp_sub_sum_range_isBigO_pow 1).comp_tendsto hE0
  simpa [E] using hexp.trans hE

theorem primeProduct_error_eq_canonical_factor (n : ℕ) (hn : 1 < n) :
    primeProduct n - exp (-(mertensSecondConstant + logarithmicCorrectionLimit)) /
        log (n : ℝ) =
      (exp (-(mertensSecondConstant + logarithmicCorrectionLimit)) /
        log (n : ℝ)) *
        (exp (log (primeProduct n) + log (log (n : ℝ)) +
          (mertensSecondConstant + logarithmicCorrectionLimit)) - 1) := by
  have hp : 0 < primeProduct n := primeProduct_pos n
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < log (n : ℝ) := log_pos hnR
  rw [exp_add, exp_add, exp_log hp, exp_log hlog]
  have hcancel : exp (-(mertensSecondConstant + logarithmicCorrectionLimit)) *
      exp (mertensSecondConstant + logarithmicCorrectionLimit) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  field_simp [hlog.ne']
  calc
    primeProduct n * log (n : ℝ) -
        exp (-(mertensSecondConstant + logarithmicCorrectionLimit)) =
      (exp (-(mertensSecondConstant + logarithmicCorrectionLimit)) *
        exp (mertensSecondConstant + logarithmicCorrectionLimit)) *
          (primeProduct n * log (n : ℝ)) -
        exp (-(mertensSecondConstant + logarithmicCorrectionLimit)) := by rw [hcancel]; ring
    _ = exp (-(mertensSecondConstant + logarithmicCorrectionLimit)) *
          (primeProduct n * log (n : ℝ) *
            exp (mertensSecondConstant + logarithmicCorrectionLimit) - 1) := by ring

theorem primeProduct_canonical_mertens_isBigO :
    (fun n : ℕ => primeProduct n -
      exp (-(mertensSecondConstant + logarithmicCorrectionLimit)) / log (n : ℝ)) =O[atTop]
      fun n => 1 / (log (n : ℝ)) ^ 2 := by
  let A : ℝ := mertensSecondConstant + logarithmicCorrectionLimit
  have hfactor : (fun n : ℕ => exp (-A) / log (n : ℝ)) =O[atTop]
      fun n => 1 / log (n : ℝ) := by
    simpa [div_eq_mul_inv] using
      (Asymptotics.isBigO_refl (fun n : ℕ => 1 / log (n : ℝ)) atTop).const_mul_left (exp (-A))
  have herr : (fun n : ℕ => exp (log (primeProduct n) + log (log (n : ℝ)) + A) - 1) =O[atTop]
      fun n => 1 / log (n : ℝ) := by
    simpa [A] using exp_log_primeProduct_error_isBigO
  refine (hfactor.mul herr).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    simpa [A] using (primeProduct_error_eq_canonical_factor n hn).symm
  · filter_upwards with n
    simp [pow_two]

theorem primeProduct_mertens_isBigO_of_constant_eq
    (hconstant : mertensSecondConstant + logarithmicCorrectionLimit =
      Real.eulerMascheroniConstant) :
    (fun n : ℕ => primeProduct n -
      exp (-Real.eulerMascheroniConstant) / log (n : ℝ)) =O[atTop]
      fun n => 1 / (log (n : ℝ)) ^ 2 := by
  simpa [hconstant] using primeProduct_canonical_mertens_isBigO

end AnalyticNumberTheory.Mertens

end

section

-- Source: AnalyticNumberTheory.Mertens.AbelianRemainder

namespace AnalyticNumberTheory.Mertens

open Filter Topology Real Set MeasureTheory

theorem mul_exp_neg_mul_le_inv {ε u : ℝ} (hε : 0 < ε) (hu : 0 < u) :
    ε * Real.exp (-(ε * u)) ≤ u⁻¹ := by
  have hmain : (ε * u) * Real.exp (-(ε * u)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one (ε * u)).trans
      (Real.exp_le_one_iff.mpr (by norm_num))
  calc
    ε * Real.exp (-(ε * u)) =
        ((ε * u) * Real.exp (-(ε * u))) / u := by field_simp
    _ ≤ 1 / u := (div_le_div_iff_of_pos_right hu).2 hmain
    _ = u⁻¹ := by simp

theorem tendsto_mul_integral_exp_remainder_of_integrable_norm_div
    {E : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hE : AEStronglyMeasurable E (volume.restrict (Ioi a)))
    (hdiv : IntegrableOn (fun u : ℝ => ‖E u‖ / u) (Ioi a)) :
    Tendsto
      (fun ε : ℝ =>
        (ε : ℂ) * ∫ u : ℝ in Ioi a,
          E u * (Real.exp (-(ε * u)) : ℂ))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  let μ := volume.restrict (Ioi a)
  let F : ℝ → ℝ → ℂ := fun ε u =>
    (ε : ℂ) * (E u * (Real.exp (-(ε * u)) : ℂ))
  have hlim : ∀ᵐ u ∂μ, Tendsto (fun ε => F ε u)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    refine ae_of_all _ fun u => ?_
    have hc : ContinuousAt (fun ε : ℝ => F ε u) 0 := by
      dsimp only [F]
      fun_prop
    have hsub : nhdsWithin (0 : ℝ) (Ioi 0) ≤ 𝓝 0 := inf_le_left
    simpa [F] using hc.tendsto.mono_left hsub
  have hmeas : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      AEStronglyMeasurable (F ε) μ := by
    filter_upwards with ε
    exact (hE.mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg)).aestronglyMeasurable).const_mul ε
  have hbound : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ∀ᵐ u ∂μ, ‖F ε u‖ ≤ ‖E u‖ / u := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [mem_Ioi] at hε hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      ε * (‖E u‖ * Real.exp (-(ε * u))) =
          ‖E u‖ * (ε * Real.exp (-(ε * u))) := by ring
      _ ≤ ‖E u‖ * u⁻¹ := mul_le_mul_of_nonneg_left
        (mul_exp_neg_mul_le_inv hε (ha.trans hu)) (norm_nonneg _)
      _ = ‖E u‖ / u := by rw [div_eq_mul_inv]
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := F) (f := fun _ => (0 : ℂ))
    (fun u => ‖E u‖ / u) hmeas hbound hdiv hlim
  simpa only [μ, F, integral_zero, integral_const_mul] using ht

theorem integrableOn_norm_div_of_compact_of_inv_tail
    {E : ℝ → ℂ} {a A C : ℝ} (ha : 0 < a) (haA : a ≤ A)
    (hcompact : IntegrableOn (fun u : ℝ => ‖E u‖ / u) (Ioc a A))
    (hmeas : AEStronglyMeasurable (fun u : ℝ => ‖E u‖ / u)
      (volume.restrict (Ioi A)))
    (htail : ∀ u ∈ Ioi A, ‖E u‖ ≤ C / u) :
    IntegrableOn (fun u : ℝ => ‖E u‖ / u) (Ioi a) := by
  have hA : 0 < A := ha.trans_le haA
  have hpow : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi A) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hA
  have hmajor : IntegrableOn (fun u : ℝ => C * u ^ (-2 : ℝ)) (Ioi A) :=
    hpow.const_mul C
  have htailInt : IntegrableOn (fun u : ℝ => ‖E u‖ / u) (Ioi A) := by
    apply Integrable.mono' hmajor hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hA.trans hu
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hu0.le)]
    calc
      ‖E u‖ / u ≤ (C / u) / u :=
        div_le_div_of_nonneg_right (htail u hu) hu0.le
      _ = C * u ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by norm_num]
        rw [Real.rpow_add hu0, Real.rpow_neg_one]
        ring
  rw [← Ioc_union_Ioi_eq_Ioi haA]
  exact hcompact.union htailInt

theorem tendsto_mul_integral_exp_remainder_of_inv_tail
    {E : ℝ → ℂ} {a A C : ℝ} (ha : 0 < a) (haA : a ≤ A)
    (hE : AEStronglyMeasurable E (volume.restrict (Ioi a)))
    (hcompact : IntegrableOn (fun u : ℝ => ‖E u‖ / u) (Ioc a A))
    (hmeas : AEStronglyMeasurable (fun u : ℝ => ‖E u‖ / u)
      (volume.restrict (Ioi A)))
    (htail : ∀ u ∈ Ioi A, ‖E u‖ ≤ C / u) :
    Tendsto
      (fun ε : ℝ =>
        (ε : ℂ) * ∫ u : ℝ in Ioi a,
          E u * (Real.exp (-(ε * u)) : ℂ))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
  tendsto_mul_integral_exp_remainder_of_integrable_norm_div ha hE
    (integrableOn_norm_div_of_compact_of_inv_tail ha haA hcompact hmeas htail)

end AnalyticNumberTheory.Mertens

end

section

-- Source: AnalyticNumberTheory.Mertens.Abelian

namespace AnalyticNumberTheory.Mertens

open Filter Topology Real

noncomputable def primeEulerCorrection (s : ℝ) (p : Nat.Primes) : ℝ :=
  -log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s)

theorem prime_rpow_neg_le_half (p : Nat.Primes) {s : ℝ} (hs : 1 < s) :
    (p : ℝ) ^ (-s) ≤ 1 / 2 := by
  calc
    (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast p.prop.one_lt.le
      · linarith
    _ = 1 / (p : ℝ) := by rw [Real.rpow_neg_one, one_div]
    _ ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le
      · norm_num
      · exact_mod_cast p.prop.two_le

theorem norm_primeEulerCorrection_le (p : Nat.Primes) {s : ℝ} (hs : 1 < s) :
    ‖primeEulerCorrection s p‖ ≤ 2 * (p : ℝ) ^ (-2 : ℝ) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  have ht : 0 < (p : ℝ) ^ (-s) := Real.rpow_pos_of_pos hp _
  have htle := prime_rpow_neg_le_half p hs
  have hbase : (p : ℝ) ^ (-s) ≤ 1 / (p : ℝ) := by
    calc
      (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le
        · exact_mod_cast p.prop.one_lt.le
        · linarith
      _ = 1 / (p : ℝ) := by rw [Real.rpow_neg_one, one_div]
  rw [primeEulerCorrection, Real.norm_eq_abs]
  calc
    |-log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s)| =
        |-(log (1 - (p : ℝ) ^ (-s)) + (p : ℝ) ^ (-s))| := by
          congr 1
          ring
    _ = |log (1 - (p : ℝ) ^ (-s)) + (p : ℝ) ^ (-s)| := abs_neg _
    _ ≤ 2 * ((p : ℝ) ^ (-s)) ^ 2 := abs_log_one_sub_add_le ht htle
    _ ≤ 2 * (1 / (p : ℝ)) ^ 2 := by gcongr
    _ = 2 * (p : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (le_of_lt hp)]
      field_simp [ne_of_gt hp]
      norm_num [Real.rpow_natCast]

theorem tendsto_primeEulerCorrection (p : Nat.Primes) :
    Tendsto (fun s : ℝ => primeEulerCorrection s p) (𝓝[>] 1)
      (𝓝 (-log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hrpow : Tendsto (fun s : ℝ => (p : ℝ) ^ (-s)) (𝓝[>] 1)
      (𝓝 (1 / (p : ℝ))) := by
    have hc : ContinuousAt (fun s : ℝ => (p : ℝ) ^ (-s)) 1 :=
      (Real.continuousAt_const_rpow (ne_of_gt hp)).comp continuousAt_neg
    simpa [Real.rpow_neg_one, one_div] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    apply sub_pos.mpr
    exact (div_lt_one hp).2 (by exact_mod_cast p.prop.one_lt)
  have hlog : Tendsto (fun s : ℝ => log (1 - (p : ℝ) ^ (-s))) (𝓝[>] 1)
      (𝓝 (log (1 - 1 / (p : ℝ)))) :=
    (continuousAt_log hpos.ne').tendsto.comp ((tendsto_const_nhds.sub hrpow))
  exact (hlog.neg.sub hrpow).congr' (by rfl)

theorem tendsto_tsum_primeEulerCorrection :
    Tendsto (fun s : ℝ => ∑' p : Nat.Primes, primeEulerCorrection s p) (𝓝[>] 1)
      (𝓝 (∑' p : Nat.Primes, primeEulerCorrection 1 p)) := by
  refine tendsto_tsum_of_dominated_convergence
    (𝓕 := 𝓝[Set.Ioi (1 : ℝ)] 1)
    (f := fun s p => primeEulerCorrection s p)
    (g := fun p => primeEulerCorrection 1 p)
    ((Nat.Primes.summable_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left 2) ?_ ?_
  · intro p
    simpa [primeEulerCorrection, Real.rpow_neg_one, one_div] using
      tendsto_primeEulerCorrection p
  · filter_upwards [eventually_mem_nhdsWithin] with s hs
    intro p
    exact norm_primeEulerCorrection_le p hs

theorem tsum_primeEulerCorrection_one :
    (∑' p : Nat.Primes, primeEulerCorrection 1 p) = logarithmicCorrectionLimit := by
  classical
  let f : ℕ → ℝ := fun n =>
    -log (1 - (n : ℝ) ^ (-(1 : ℝ))) - (n : ℝ) ^ (-(1 : ℝ))
  change (∑' (p : ↑({n : ℕ | n.Prime} : Set ℕ)), f p) = logarithmicCorrectionLimit
  rw [tsum_subtype {n : ℕ | n.Prime} f]
  simp [Set.indicator, f, logarithmicCorrectionLimit, logarithmicCorrectionTerm,
    Real.rpow_neg_one, one_div]

theorem tendsto_tsum_primeEulerCorrection_limit :
    Tendsto (fun s : ℝ => ∑' p : Nat.Primes, primeEulerCorrection s p) (𝓝[>] 1)
      (𝓝 logarithmicCorrectionLimit) := by
  convert tendsto_tsum_primeEulerCorrection using 1
  rw [tsum_primeEulerCorrection_one]

theorem real_primeEulerLog_decomposition {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, -log (1 - (p : ℝ) ^ (-s))) =
      (∑' p : Nat.Primes, (p : ℝ) ^ (-s)) +
        ∑' p : Nat.Primes, primeEulerCorrection s p := by
  have hprime : Summable fun p : Nat.Primes => (p : ℝ) ^ (-s) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have hcorrection : Summable fun p : Nat.Primes => primeEulerCorrection s p := by
    refine ((Nat.Primes.summable_rpow.mpr
      (by norm_num : (-2 : ℝ) < -1)).mul_left 2).of_norm_bounded ?_
    intro p
    exact norm_primeEulerCorrection_le p hs
  rw [← hprime.tsum_add hcorrection]
  apply tsum_congr
  intro p
  simp only [primeEulerCorrection]
  ring

theorem complex_integral_log_mul_exp_eq_neg_eulerMascheroni :
    (∫ t : ℝ in Set.Ioi 0,
      (t : ℂ) ^ ((1 : ℂ) - 1) * ((Real.log t : ℂ) * (Real.exp (-t) : ℂ))) =
      (-Real.eulerMascheroniConstant : ℂ) := by
  simp only [sub_self, Complex.cpow_zero, one_mul, ← Complex.ofReal_mul,
    integral_complex_ofReal, Real.eulerMascheroniConstant_eq_neg_integral_log,
    Complex.ofReal_neg, neg_neg]

theorem complex_integral_log_exp_eq_neg_eulerMascheroni :
    (∫ t : ℝ in Set.Ioi 0, (Real.log t : ℂ) * (Real.exp (-t) : ℂ)) =
      (-Real.eulerMascheroniConstant : ℂ) := by
  convert complex_integral_log_mul_exp_eq_neg_eulerMascheroni using 1
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp

end AnalyticNumberTheory.Mertens

end

section

-- Source: AnalyticNumberTheory.Mertens.GammaKernel

namespace AnalyticNumberTheory.Mertens

open Filter Topology Real Set MeasureTheory Asymptotics

theorem integrableOn_complex_log_mul_exp_neg :
    IntegrableOn
      (fun t : ℝ => (Real.log t : ℂ) * (Real.exp (-t) : ℂ)) (Ioi 0) := by
  have hconv :=
    (mellin_hasDerivAt_of_isBigO_rpow (E := ℂ)
      ((Continuous.continuousOn
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))).locallyIntegrableOn
          measurableSet_Ioi)
      (by
        rw [← isBigO_norm_left]
        simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), neg_one_mul] using
          (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-(1 + 1))).isBigO)
      (lt_add_one (1 : ℝ))
      (by
        simp_rw [neg_zero, rpow_zero]
        refine isBigO_const_of_tendsto
          (?_ : Tendsto _ _ (𝓝 (1 : ℂ))) one_ne_zero
        rw [(by simp : (1 : ℂ) = Real.exp (-0))]
        exact
          (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp continuous_neg)).continuousWithinAt)
      (by norm_num : (0 : ℝ) < (1 : ℂ).re)).1
  simpa [MellinConvergent] using hconv

theorem complex_scaled_integral_exp_eq_one (ε : ℝ) (hε : 0 < ε) :
    (ε : ℂ) *
        (∫ t : ℝ in Ioi 0, (Real.exp (-(ε * t)) : ℂ)) = 1 := by
  have hscale := integral_comp_mul_left_Ioi'
    (fun u : ℝ => (Real.exp (-u) : ℂ)) 0 hε
  have hscale' :
      ε • (∫ t : ℝ in Ioi 0, (Real.exp (-(ε * t)) : ℂ)) =
        ∫ u : ℝ in Ioi 0, (Real.exp (-u) : ℂ) := by
    simpa only [mul_zero] using hscale
  rw [show (ε : ℂ) * _ = ε •
      (∫ t : ℝ in Ioi 0, (Real.exp (-(ε * t)) : ℂ)) by rfl]
  rw [hscale']
  rw [integral_complex_ofReal]
  norm_cast
  exact integral_exp_neg_Ioi_zero

theorem integrableOn_complex_exp_neg_mul (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn
      (fun t : ℝ => (Real.exp (-(ε * t)) : ℂ)) (Ioi 0) := by
  have hexpBase : IntegrableOn
      (fun u : ℝ => (Real.exp (-u) : ℂ)) (Ioi 0) := by
    exact (integrableOn_exp_neg_Ioi 0).ofReal
  exact (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ => (Real.exp (-u) : ℂ)) 0 hε).mpr
      (by simpa only [mul_zero] using hexpBase)

theorem integrableOn_complex_log_mul_exp_neg_mul (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn
      (fun t : ℝ =>
        (Real.log t : ℂ) * (Real.exp (-(ε * t)) : ℂ)) (Ioi 0) := by
  have hlogScaled : IntegrableOn
      (fun t : ℝ =>
        (Real.log (ε * t) : ℂ) * (Real.exp (-(ε * t)) : ℂ)) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => (Real.log u : ℂ) * (Real.exp (-u) : ℂ)) 0 hε).mpr
        (by simpa only [mul_zero] using integrableOn_complex_log_mul_exp_neg)
  have hexpScaled : IntegrableOn
      (fun t : ℝ => (Real.exp (-(ε * t)) : ℂ)) (Ioi 0) := by
    exact integrableOn_complex_exp_neg_mul ε hε
  have hsub := hlogScaled.sub
    (hexpScaled.const_mul (Real.log ε : ℂ))
  refine hsub.congr_fun ?_ measurableSet_Ioi
  intro t ht
  change
    (Real.log (ε * t) : ℂ) * (Real.exp (-(ε * t)) : ℂ) -
        (Real.log ε : ℂ) * (Real.exp (-(ε * t)) : ℂ) =
      (Real.log t : ℂ) * (Real.exp (-(ε * t)) : ℂ)
  rw [Real.log_mul hε.ne' (ne_of_gt ht)]
  push_cast
  ring

theorem complex_scaled_integral_log_exp_eq_neg_eulerMascheroni
    (ε : ℝ) (hε : 0 < ε) :
    (ε : ℂ) *
          (∫ t : ℝ in Ioi 0,
            (Real.log t : ℂ) * (Real.exp (-(ε * t)) : ℂ)) +
        (Real.log ε : ℂ) =
      (-Real.eulerMascheroniConstant : ℂ) := by
  have hscaled := integral_comp_mul_left_Ioi'
    (fun u : ℝ => (Real.log u : ℂ) * (Real.exp (-u) : ℂ)) 0 hε
  have hscaled' :
      (ε : ℂ) *
          (∫ t : ℝ in Ioi 0,
            (Real.log (ε * t) : ℂ) * (Real.exp (-(ε * t)) : ℂ)) =
        (-Real.eulerMascheroniConstant : ℂ) := by
    rw [show (ε : ℂ) * _ = ε •
        (∫ t : ℝ in Ioi 0,
          (Real.log (ε * t) : ℂ) * (Real.exp (-(ε * t)) : ℂ)) by rfl]
    rw [hscaled]
    simpa using complex_integral_log_exp_eq_neg_eulerMascheroni
  have hexpScaled : IntegrableOn
      (fun t : ℝ => (Real.exp (-(ε * t)) : ℂ)) (Ioi 0) :=
    integrableOn_complex_exp_neg_mul ε hε
  have hlogDesired : IntegrableOn
      (fun t : ℝ =>
        (Real.log t : ℂ) * (Real.exp (-(ε * t)) : ℂ)) (Ioi 0) :=
    integrableOn_complex_log_mul_exp_neg_mul ε hε
  have hsplit :
      (∫ t : ℝ in Ioi 0,
          (Real.log (ε * t) : ℂ) * (Real.exp (-(ε * t)) : ℂ)) =
        (Real.log ε : ℂ) *
            (∫ t : ℝ in Ioi 0, (Real.exp (-(ε * t)) : ℂ)) +
          (∫ t : ℝ in Ioi 0,
            (Real.log t : ℂ) * (Real.exp (-(ε * t)) : ℂ)) := by
    rw [← integral_const_mul]
    rw [← integral_add (hexpScaled.const_mul (Real.log ε : ℂ)) hlogDesired]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change
      (Real.log (ε * t) : ℂ) * (Real.exp (-(ε * t)) : ℂ) =
        (Real.log ε : ℂ) * (Real.exp (-(ε * t)) : ℂ) +
          (Real.log t : ℂ) * (Real.exp (-(ε * t)) : ℂ)
    rw [Real.log_mul hε.ne' (ne_of_gt ht)]
    push_cast
    ring
  have hexpIntegral :
      (ε : ℂ) * (∫ t : ℝ in Ioi 0,
        (Real.exp (-(ε * t)) : ℂ)) = 1 :=
    complex_scaled_integral_exp_eq_one ε hε
  rw [hsplit] at hscaled'
  calc
    (ε : ℂ) *
          (∫ t : ℝ in Ioi 0,
            (Real.log t : ℂ) * (Real.exp (-(ε * t)) : ℂ)) +
        (Real.log ε : ℂ) =
        (ε : ℂ) *
          ((Real.log ε : ℂ) *
              (∫ t : ℝ in Ioi 0, (Real.exp (-(ε * t)) : ℂ)) +
            (∫ t : ℝ in Ioi 0,
              (Real.log t : ℂ) * (Real.exp (-(ε * t)) : ℂ))) := by
          have haux :
              (ε : ℂ) * (Real.log ε : ℂ) *
                  (∫ t : ℝ in Ioi 0, (Real.exp (-(ε * t)) : ℂ)) =
                (Real.log ε : ℂ) := by
            calc
              _ = (Real.log ε : ℂ) *
                    ((ε : ℂ) *
                      (∫ t : ℝ in Ioi 0,
                        (Real.exp (-(ε * t)) : ℂ))) := by ring
              _ = _ := by rw [hexpIntegral, mul_one]
          calc
            _ = (Real.log ε : ℂ) +
                (ε : ℂ) *
                  (∫ t : ℝ in Ioi 0,
                    (Real.log t : ℂ) * (Real.exp (-(ε * t)) : ℂ)) := by ring
            _ = ((ε : ℂ) * (Real.log ε : ℂ) *
                    (∫ t : ℝ in Ioi 0,
                      (Real.exp (-(ε * t)) : ℂ))) +
                  (ε : ℂ) *
                    (∫ t : ℝ in Ioi 0,
                      (Real.log t : ℂ) * (Real.exp (-(ε * t)) : ℂ)) := by
                rw [haux]
            _ = _ := by ring
    _ = (-Real.eulerMascheroniConstant : ℂ) := hscaled'

end AnalyticNumberTheory.Mertens

end

section

-- Source: AnalyticNumberTheory.Sieve.VaughanIdentity

namespace AnalyticNumberTheory.Sieve

open Finset

open scoped ArithmeticFunction

open scoped ArithmeticFunction.Moebius

open scoped ArithmeticFunction.zeta

noncomputable section

noncomputable def vaughanFirst (n u : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ u), ((μ d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)

noncomputable def vaughanSecond (n u v : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => u < d),
    ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v), ((μ d : ℤ) : ℝ) * Λ e

noncomputable def vaughanThird (n u v : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => u < d),
    ∑ e ∈ (n / d).divisors.filter (fun e => v < e), ((μ d : ℤ) : ℝ) * Λ e

noncomputable def vaughanMiddle (n u v : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ u),
    ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v), ((μ d : ℤ) : ℝ) * Λ e

theorem vaughanIdentity (n u v : ℕ) :
    Λ n = vaughanFirst n u + vaughanSecond n u v + vaughanThird n u v := by
  unfold vaughanFirst vaughanSecond vaughanThird
  have hΛ : Λ n = ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
    rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
    rw [ArithmeticFunction.mul_apply]
    rw [Nat.sum_divisorsAntidiagonal
      (f := fun i j => ((μ : ArithmeticFunction ℝ) i) * ArithmeticFunction.log j)]
    simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]
  rw [hΛ]
  rw [← Finset.sum_filter_add_sum_filter_not (s := n.divisors) (p := fun d => d ≤ u)]
  simp only [not_le]

  have hlog : (∑ d ∈ n.divisors.filter (fun d => u < d),
        ((μ d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) =
      ∑ d ∈ n.divisors.filter (fun d => u < d),
        ((μ d : ℤ) : ℝ) * (∑ e ∈ (n / d).divisors, Λ e) := by
    congr 1 with d
    rw [← ArithmeticFunction.vonMangoldt_sum (n := n / d)]
  rw [hlog]

  have hsplitE : (∑ d ∈ n.divisors.filter (fun d => u < d),
        ((μ d : ℤ) : ℝ) * (∑ e ∈ (n / d).divisors, Λ e)) =
      (∑ d ∈ n.divisors.filter (fun d => u < d),
          ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v), ((μ d : ℤ) : ℝ) * Λ e) +
        (∑ d ∈ n.divisors.filter (fun d => u < d),
          ∑ e ∈ (n / d).divisors.filter (fun e => v < e), ((μ d : ℤ) : ℝ) * Λ e) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (n / d).divisors) (p := fun e => e ≤ v)]
    simp only [not_le]
  rw [hsplitE]
  abel

theorem moebiusDivisorSum_eq_ite (m : ℕ) :
    (∑ d ∈ m.divisors, ((μ d : ℤ) : ℝ)) = if m = 1 then 1 else 0 := by
  have h : (((μ : ArithmeticFunction ℝ) * ζ) m) = (1 : ArithmeticFunction ℝ) m := by
    rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  simp only [ArithmeticFunction.intCoe_apply] at h
  rw [h, ArithmeticFunction.one_apply]

private theorem wu61_div_eq_one_iff_eq {n e : ℕ} (he : e ∣ n) (hn : n ≠ 0) :
    n / e = 1 ↔ e = n := by
  constructor
  · exact Nat.eq_of_dvd_of_div_eq_one he
  · intro rfl
    exact Nat.div_self (Nat.pos_of_ne_zero hn)

theorem vaughanDoubleSum_swap (n v : ℕ) :
    (∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v),
        ((μ d : ℤ) : ℝ) * Λ e) =
      ∑ e ∈ n.divisors.filter (fun e => e ≤ v),
        Λ e * (∑ d ∈ (n / e).divisors, ((μ d : ℤ) : ℝ)) := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (s := n.divisors) (t := fun d => (n / d).divisors.filter (fun e => e ≤ v))
    (f := fun x => ((μ x.1 : ℤ) : ℝ) * Λ x.2)]
  rw [← Finset.sum_sigma (s := n.divisors.filter (fun e => e ≤ v)) (t := fun e => (n / e).divisors)
    (f := fun x => Λ x.1 * ((μ x.2 : ℤ) : ℝ))]
  apply Finset.sum_bij (i := fun x _ => ⟨x.2, x.1⟩)
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hd, he⟩
    rcases Finset.mem_filter.mp he with ⟨hem, hev⟩
    have hdn : x.1 ∣ n := (Nat.mem_divisors.mp hd).1
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hden : x.2 ∣ n / x.1 := (Nat.mem_divisors.mp hem).1
    have hen : x.2 ∣ n := dvd_trans hden (Nat.div_dvd_of_dvd hdn)
    rw [Finset.mem_sigma]
    constructor
    · rw [Finset.mem_filter]
      constructor
      · rw [Nat.mem_divisors]
        exact ⟨hen, hn0⟩
      · exact hev
    · rw [Nat.mem_divisors]
      constructor
      · exact (Nat.dvd_div_iff_mul_dvd hen).2
          (by simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hdn).1 hden)
      · exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hen)
          (Nat.pos_of_dvd_of_pos hen (Nat.pos_of_ne_zero hn0)))
  · intro a ha b hb h
    cases a with
    | mk d₁ e₁ =>
      cases b with
      | mk d₂ e₂ =>
          apply Sigma.ext
          · exact congrArg Sigma.snd h
          · exact heq_of_eq (congrArg Sigma.fst h)
  · intro b hb
    rcases Finset.mem_sigma.mp hb with ⟨he, hd⟩
    rcases Finset.mem_filter.mp he with ⟨hem, hev⟩
    have hen : b.1 ∣ n := (Nat.mem_divisors.mp hem).1
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hem).2
    have hden : b.2 ∣ n / b.1 := (Nat.mem_divisors.mp hd).1
    have hdn : b.2 ∣ n := dvd_trans hden (Nat.div_dvd_of_dvd hen)
    refine ⟨⟨b.2, b.1⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    constructor
    · rw [Nat.mem_divisors]
      exact ⟨hdn, hn0⟩
    · rw [Finset.mem_filter]
      constructor
      · rw [Nat.mem_divisors]
        constructor
        · exact (Nat.dvd_div_iff_mul_dvd hdn).2
            (by simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hen).1 hden)
        · exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn)
            (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)))
      · exact hev
  · intro x hx
    rw [mul_comm]

theorem vaughanFullSecondSum (n v : ℕ) :
    (∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v),
        ((μ d : ℤ) : ℝ) * Λ e) = if n ≤ v then Λ n else 0 := by
  rw [vaughanDoubleSum_swap]
  rw [Finset.sum_congr rfl (by
    intro e he
    rw [moebiusDivisorSum_eq_ite, mul_ite, mul_one, mul_zero])]
  rw [← Finset.sum_filter (s := n.divisors.filter (fun e => e ≤ v))
    (p := fun e => n / e = 1)]
  have hfilt : (n.divisors.filter (fun e => e ≤ v)).filter (fun e => n / e = 1) =
      n.divisors.filter (fun e => e = n ∧ n ≤ v) := by
    ext e
    by_cases hn0 : n = 0
    · subst n
      simp
    · simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨hed, hn0'⟩, hev⟩, hdiv⟩
        have heeq : e = n := (wu61_div_eq_one_iff_eq hed hn0').1 hdiv
        subst e
        simp [hn0', hev]
      · rintro ⟨⟨hed, hn0'⟩, ⟨heq, hnv⟩⟩
        subst e
        simp [hn0', hnv, Nat.div_self (Nat.pos_of_ne_zero hn0')]
  rw [hfilt]
  by_cases hn0 : n = 0
  · subst n
    simp
  · by_cases hnv : n ≤ v <;>
      simp [Finset.sum_filter, Nat.mem_divisors, hn0, hnv]

end

end AnalyticNumberTheory.Sieve

end

section

-- Source: AnalyticNumberTheory.LargeSieve.Additive

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

noncomputable section

theorem complexCauchySchwarz {ι : Type*} (s : Finset ι) (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * star (y i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖y i‖ ^ 2) := by
  calc
    ‖∑ i ∈ s, x i * star (y i)‖ ≤ ∑ i ∈ s, ‖x i * star (y i)‖ :=
      norm_sum_le s _
    _ = ∑ i ∈ s, ‖x i‖ * ‖y i‖ := by simp only [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖y i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖x i‖) (fun i => ‖y i‖)

theorem largeSieveDuality_primalToDual {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (A : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hPrimal : ∀ a : κ → ℂ,
      ∑ i ∈ s, ‖∑ j ∈ t, A i j * a j‖ ^ 2 ≤ C * ∑ j ∈ t, ‖a j‖ ^ 2) :
    ∀ b : ι → ℂ,
      ∑ j ∈ t, ‖∑ i ∈ s, star (A i j) * b i‖ ^ 2 ≤ C * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  intro b
  let bStar : κ → ℂ := fun j => ∑ i ∈ s, star (A i j) * b i
  let AAb : ι → ℂ := fun i => ∑ j ∈ t, A i j * bStar j
  have hsquare : (∑ j ∈ t, ‖bStar j‖ ^ 2) =
      ‖∑ i ∈ s, b i * star (AAb i)‖ := by
    have hnonneg : 0 ≤ (∑ j ∈ t, ‖bStar j‖ ^ 2 : ℝ) :=
      Finset.sum_nonneg (fun j hj => sq_nonneg _)
    symm
    calc
      ‖∑ i ∈ s, b i * star (AAb i)‖
          = ‖∑ i ∈ s, ∑ j ∈ t, b i * star (A i j) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            calc
              b i * star (∑ j ∈ t, A i j * bStar j)
                  = b i * (∑ j ∈ t, star (A i j) * star (bStar j)) := by
                    congr 1
                    exact (map_sum (starRingEnd ℂ) (fun j => A i j * bStar j) t).trans
                      (Finset.sum_congr rfl (fun j hj =>
                        map_mul (starRingEnd ℂ) (A i j) (bStar j)))
              _ = ∑ j ∈ t, b i * (star (A i j) * star (bStar j)) := by
                    rw [Finset.mul_sum]
              _ = ∑ j ∈ t, b i * star (A i j) * star (bStar j) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [← mul_assoc]
      _ = ‖∑ j ∈ t, ∑ i ∈ s, b i * star (A i j) * star (bStar j)‖ := by
            congr 1
            rw [Finset.sum_comm]
      _ = ‖∑ j ∈ t, (∑ i ∈ s, b i * star (A i j)) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            rw [← Finset.sum_mul]
      _ = ‖∑ j ∈ t, (∑ i ∈ s, star (A i j) * b i) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            simp [mul_comm]
      _ = ‖∑ j ∈ t, bStar j * star (bStar j)‖ := rfl
      _ = ‖((∑ j ∈ t, ‖bStar j‖ ^ 2 : ℝ) : ℂ)‖ := by
            congr 1
            rw [Complex.ofReal_sum]
            apply Finset.sum_congr rfl
            intro j hj
            exact (Complex.mul_conj (bStar j)).trans (by rw [Complex.normSq_eq_norm_sq])
      _ = ∑ j ∈ t, ‖bStar j‖ ^ 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hcs : ‖∑ i ∈ s, b i * star (AAb i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖AAb i‖ ^ 2) := by
    exact complexCauchySchwarz s b AAb
  have hnorm : (∑ i ∈ s, ‖AAb i‖ ^ 2) ≤ C * ∑ j ∈ t, ‖bStar j‖ ^ 2 := by
    simpa [AAb] using hPrimal bStar
  have hchain : (∑ j ∈ t, ‖bStar j‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (C * ∑ j ∈ t, ‖bStar j‖ ^ 2) := by
    calc
      (∑ j ∈ t, ‖bStar j‖ ^ 2) = ‖∑ i ∈ s, b i * star (AAb i)‖ := hsquare
      _ ≤
          Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖AAb i‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (C * ∑ j ∈ t, ‖bStar j‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            exact Real.sqrt_le_sqrt hnorm
  by_cases hD0 : (∑ j ∈ t, ‖bStar j‖ ^ 2) = 0
  · rw [hD0]
    exact mul_nonneg hC (Finset.sum_nonneg (fun i hi => sq_nonneg _))
  · have hDpos : 0 < (∑ j ∈ t, ‖bStar j‖ ^ 2) :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun j hj => sq_nonneg _)) (Ne.symm hD0)
    have hS : 0 ≤ ∑ i ∈ s, ‖b i‖ ^ 2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
    have hCD : 0 ≤ C * ∑ j ∈ t, ‖bStar j‖ ^ 2 :=
      mul_nonneg hC (Finset.sum_nonneg (fun j hj => sq_nonneg _))

    have hsq2 := pow_le_pow_left₀ hDpos.le hchain 2
    rw [mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hCD] at hsq2
    nlinarith

theorem largeSieveDuality {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (A : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    (∀ a : κ → ℂ, ∑ i ∈ s, ‖∑ j ∈ t, A i j * a j‖ ^ 2 ≤ C * ∑ j ∈ t, ‖a j‖ ^ 2) ↔
      (∀ b : ι → ℂ, ∑ j ∈ t, ‖∑ i ∈ s, star (A i j) * b i‖ ^ 2 ≤ C * ∑ i ∈ s, ‖b i‖ ^ 2) := by
  constructor
  · exact largeSieveDuality_primalToDual s t A hC
  · intro hDual a
    have hPrim := largeSieveDuality_primalToDual (s := t) (t := s)
      (A := fun j i => star (A i j)) hC hDual
    simpa [star_star] using hPrim a

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: AnalyticNumberTheory.LargeSieve.GeomSum

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

noncomputable section

theorem fract_nonneg (x : ℝ) : 0 ≤ Int.fract x :=
  Int.fract_nonneg x

theorem fract_lt_one (x : ℝ) : Int.fract x < 1 :=
  Int.fract_lt_one x

noncomputable def distToInt (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  dsimp [distToInt]
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · have h' : 1 - Int.fract x ≤ 1 / 2 := by linarith
    exact le_trans (min_le_right _ _) h'

noncomputable def charReal (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (x : ℂ)) * Complex.I)

private lemma wu17_norm_charReal (x : ℝ) : ‖charReal x‖ = 1 := by
  dsimp [charReal]
  simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

theorem charReal_nat_mul (n : ℕ) (x : ℝ) : charReal (n * x) = (charReal x) ^ n := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((n * x : ℝ) : ℂ)) * Complex.I =
      n • ((2 * Real.pi * (x : ℂ)) * Complex.I) by
        rw [nsmul_eq_mul]
        norm_num [Complex.ofReal_mul]
        ring]
  rw [Complex.exp_nsmul]

theorem charReal_add (a b : ℝ) : charReal (a + b) = charReal a * charReal b := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((a + b : ℝ) : ℂ)) * Complex.I =
      (2 * Real.pi * (a : ℂ)) * Complex.I + (2 * Real.pi * (b : ℂ)) * Complex.I by
        rw [Complex.ofReal_add]
        ring]
  rw [Complex.exp_add]

theorem mul_charReal_arg (c : ℂ) :
    (2 * Real.pi * c) * Complex.I = c * (2 * Real.pi * Complex.I) := by
  ring

theorem charReal_eq_charReal_fract (x : ℝ) : charReal x = charReal (Int.fract x) := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  conv_lhs => rw [hx]
  rw [charReal_add]
  have he : charReal ((⌊x⌋ : ℝ)) = 1 := by
    dsimp [charReal]
    rw [show (2 * Real.pi * (⌊x⌋ : ℂ)) * Complex.I =
        (⌊x⌋ : ℂ) * (2 * Real.pi * Complex.I) by
          exact mul_charReal_arg (⌊x⌋ : ℂ)]
    rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [he, mul_one]

theorem geomSum_exp_eq_geomSeries (N : ℕ) {x : ℝ} (hz : charReal x ≠ 1) :
    (∑ n ∈ Finset.range N, charReal (n * x)) = (charReal (N * x) - 1) / (charReal x - 1) := by
  rw [Finset.sum_congr rfl (fun n hn => charReal_nat_mul n x)]
  rw [charReal_nat_mul N x]
  exact geom_sum_eq hz N

theorem geomSum_exp_bound_trivial (N : ℕ) (x : ℝ) :
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ N := by
  calc
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ ∑ n ∈ Finset.range N, ‖charReal (n * x)‖ :=
      norm_sum_le _ _
    _ = N := by simp only [wu17_norm_charReal, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

theorem abs_charReal_sub_one (x : ℝ) :
    ‖charReal x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h1 : charReal x = (Complex.exp (Real.pi * (x : ℂ) * Complex.I)) ^ 2 := by
    dsimp [charReal]
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  have h2 : (1 : ℂ) = Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
      Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    simp
  have hsq : charReal x - 1 = Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
      (Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
        Complex.exp (-(Real.pi * (x : ℂ) * Complex.I))) := by
    rw [h1, h2]
    ring
  have hsub : Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
      Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)) =
      2 * Complex.I * Complex.sin (Real.pi * (x : ℂ)) := by
    rw [Complex.exp_mul_I]
    rw [show -(Real.pi * (x : ℂ) * Complex.I) = -(Real.pi * (x : ℂ)) * Complex.I by ring]
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  calc
    ‖charReal x - 1‖ = ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
        (Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
          Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)))‖ := by rw [hsq]
    _ = ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I)‖ *
          ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
            Complex.exp (-(Real.pi * (x : ℂ) * Complex.I))‖ := by rw [norm_mul]
    _ = 1 * ‖2 * Complex.I * Complex.sin (Real.pi * (x : ℂ))‖ := by
          rw [hsub]
          congr 1
          simpa using Complex.norm_exp_ofReal_mul_I (Real.pi * x)
    _ = 2 * |Real.sin (Real.pi * x)| := by
          have hsin : Complex.sin (Real.pi * (x : ℂ)) = (Real.sin (Real.pi * x) : ℂ) := by
            have harg : Real.pi * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul]
            rw [harg, ← Complex.ofReal_sin]
          rw [norm_mul, norm_mul, Complex.norm_I, hsin, Complex.norm_real]
          norm_num

theorem abs_sin_pi_mul_ge_two_min (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * min t (1 - t) ≤ |Real.sin (Real.pi * t)| := by

  have hsmall (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
      2 * u ≤ Real.sin (Real.pi * u) := by
    have hangle0 : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0
    have hangle1 : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin hangle0 hangle1
    field_simp [Real.pi_ne_zero] at hsin ⊢
    exact hsin
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith : t ≤ 1 - t)]
    exact (hsmall t ht0 ht).trans (le_abs_self _)
  · rw [min_eq_right (by linarith : 1 - t ≤ t)]
    have hreflect : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
      rw [show Real.pi * t = Real.pi - Real.pi * (1 - t) by ring, Real.sin_pi_sub]
    rw [hreflect]
    exact (hsmall (1 - t) (sub_nonneg.mpr ht1) (by linarith)).trans (le_abs_self _)

theorem charReal_ne_one_of_not_int {x : ℝ} (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    charReal x ≠ 1 := by
  have hx' : Int.fract x ≠ 0 := Int.fract_ne_zero_iff.mpr hx
  have hpos : 0 < ‖charReal x - 1‖ := by
    rw [charReal_eq_charReal_fract, abs_charReal_sub_one]
    have ht0 : 0 < Int.fract x := lt_of_le_of_ne (fract_nonneg x) (Ne.symm hx')
    have hs : 0 < Real.sin (Real.pi * Int.fract x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
        (by nlinarith [fract_lt_one x, Real.pi_pos])
    have hsinabs : 0 < |Real.sin (Real.pi * Int.fract x)| := abs_pos.mpr (ne_of_gt hs)
    nlinarith [hsinabs]
  intro h
  have hzero : ‖charReal x - 1‖ = 0 := by simp [h]
  exact (ne_of_gt hpos) hzero

theorem geomSum_exp_bound_far (N : ℕ) {x : ℝ} (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ 1 / (2 * distToInt x) := by
  have hz : charReal x ≠ 1 := charReal_ne_one_of_not_int hx
  have hx' : Int.fract x ≠ 0 := Int.fract_ne_zero_iff.mpr hx
  have hd : 0 < 2 * distToInt x := by
    have hd0 : 0 < distToInt x := by
      dsimp [distToInt]
      exact lt_min (lt_of_le_of_ne (fract_nonneg x) (Ne.symm hx'))
        (by linarith [fract_lt_one x])
    nlinarith
  have hsin : 2 * distToInt x ≤ |Real.sin (Real.pi * Int.fract x)| := by
    dsimp [distToInt]
    exact abs_sin_pi_mul_ge_two_min (Int.fract x) (fract_nonneg x) (le_of_lt (fract_lt_one x))
  have hs : 0 < |Real.sin (Real.pi * Int.fract x)| := hd.trans_le hsin
  calc
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖
        = ‖(charReal (N * x) - 1) / (charReal x - 1)‖ := by
          rw [geomSum_exp_eq_geomSeries N hz]
    _ = ‖charReal (N * x) - 1‖ / ‖charReal x - 1‖ := by rw [norm_div]
    _ ≤ 2 / ‖charReal x - 1‖ := by
          have htop : ‖charReal (N * x) - 1‖ ≤ 2 := by
            simpa only [wu17_norm_charReal, norm_one, one_add_one_eq_two] using
              norm_sub_le (charReal (N * x)) (1 : ℂ)
          exact div_le_div_of_nonneg_right htop (norm_nonneg _)
    _ = 1 / |Real.sin (Real.pi * Int.fract x)| := by
          have hz1' : ‖charReal x - 1‖ = 2 * |Real.sin (Real.pi * Int.fract x)| := by
            rw [charReal_eq_charReal_fract x, abs_charReal_sub_one]
          rw [hz1']
          field_simp [hs]
    _ ≤ 1 / (2 * distToInt x) := by
          exact one_div_le_one_div_of_le hd hsin

theorem charReal_neg (x : ℝ) : charReal (-x) = star (charReal x) := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((-x : ℝ) : ℂ)) * Complex.I =
      -((2 * Real.pi * (x : ℂ)) * Complex.I) by
        rw [Complex.ofReal_neg]
        ring]
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul (starRingEnd ℂ)]
  rw [map_mul (starRingEnd ℂ)]
  rw [map_mul (starRingEnd ℂ)]
  rw [Complex.conj_ofNat]
  rw [Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem charReal_sub (a b : ℝ) : charReal (a - b) = charReal a * star (charReal b) := by
  rw [sub_eq_add_neg, charReal_add, charReal_neg]

noncomputable def charRealSubIcc (M : ℤ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N), charReal ((n : ℝ) * x)

lemma charRealSubIcc_succ (M : ℤ) (N : ℕ) (x : ℝ) :
    charRealSubIcc M (N + 1) x =
      charRealSubIcc M N x + charReal (((M + N + 1 : ℤ) : ℝ) * x) := by
  dsimp [charRealSubIcc]
  have hIcc : Finset.Icc (M + 1) (M + (N + 1) : ℤ) =
      insert (M + N + 1) (Finset.Icc (M + 1) (M + N)) := by
    ext n
    simp [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hmem : M + N + 1 ∉ Finset.Icc (M + 1) (M + N) := by
    rw [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hmem]
  simp [add_comm]

theorem charRealSubIcc_eq_shift (M : ℤ) (N : ℕ) (x : ℝ) :
    charRealSubIcc M N x =
      charReal (((M + 1 : ℤ) : ℝ) * x) * ∑ k ∈ Finset.range N, charReal ((k : ℝ) * x) := by
  induction N with
  | zero =>
      dsimp [charRealSubIcc]
      simp
  | succ N ih =>
      rw [charRealSubIcc_succ, ih]
      rw [Finset.sum_range_succ]
      have htop : charReal (((M + N + 1 : ℤ) : ℝ) * x) =
          charReal (((M + 1 : ℤ) : ℝ) * x) * charReal ((N : ℝ) * x) := by
        have hz : (((M + N + 1 : ℤ) : ℝ) * x) =
            (((M + 1 : ℤ) : ℝ) * x) + ((N : ℝ) * x) := by
          have hzℤ : (M + N + 1 : ℤ) = (M + 1) + (N : ℤ) := by omega
          rw [hzℤ]
          push_cast
          ring
        rw [hz, charReal_add]
      rw [htop]
      ring

theorem geomSum_exp_bound_Icc_trivial (M : ℤ) (N : ℕ) (x : ℝ) :
    ‖charRealSubIcc M N x‖ ≤ N := by
  rw [charRealSubIcc_eq_shift, norm_mul, wu17_norm_charReal, one_mul]
  exact geomSum_exp_bound_trivial N x

theorem geomSum_exp_bound_Icc_far (M : ℤ) (N : ℕ) {x : ℝ}
    (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    ‖charRealSubIcc M N x‖ ≤ 1 / (2 * distToInt x) := by
  rw [charRealSubIcc_eq_shift, norm_mul, wu17_norm_charReal, one_mul]
  exact geomSum_exp_bound_far N hx

theorem geomSum_exp_bound_Icc (M : ℤ) (N : ℕ) (x : ℝ) :
    ‖charRealSubIcc M N x‖ ≤ N ∧
      ((¬ ∃ k : ℤ, (k : ℝ) = x) →
        ‖charRealSubIcc M N x‖ ≤ 1 / (2 * distToInt x)) := by
  constructor
  · exact geomSum_exp_bound_Icc_trivial M N x
  · intro hx
    exact geomSum_exp_bound_Icc_far M N hx

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: AnalyticNumberTheory.LargeSieve.Duality

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

noncomputable section

theorem normSq_sum_eq_sum_mul_star {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    (‖∑ x ∈ s, c x‖ : ℂ) ^ 2 = ∑ x ∈ s, ∑ y ∈ s, c x * star (c y) := by
  have hcast : (‖∑ x ∈ s, c x‖ : ℂ) ^ 2 = ((‖∑ x ∈ s, c x‖ ^ 2 : ℝ) : ℂ) :=
    (map_pow (algebraMap ℝ ℂ) (‖∑ x ∈ s, c x‖) 2).symm
  rw [hcast]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  change (∑ x ∈ s, c x) * star (∑ x ∈ s, c x) = _
  rw [star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem dualExpansion {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (φ : ι → κ → ℂ) (b : κ → ℂ) :
    (∑ n ∈ s, ‖∑ x ∈ t, star (φ n x) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) * (∑ n ∈ s, star (φ n x) * φ n y) := by
  let f : ι → κ → κ → ℂ := fun n x y => b x * star (b y) * (star (φ n x) * φ n y)
  calc
    (∑ n ∈ s, ‖∑ x ∈ t, star (φ n x) * b x‖ ^ 2)
        = ∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, (star (φ n x) * b x) * star (star (φ n y) * b y) := by
          push_cast
          apply Finset.sum_congr rfl
          intro n hn
          rw [normSq_sum_eq_sum_mul_star]
    _ = ∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, f n x y := by
          apply Finset.sum_congr rfl; intro n hn
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          have hst : star (star (φ n y) * b y) = star (b y) * φ n y := by
            rw [star_mul, star_star]
          rw [hst]
          simp [f]
          ring
    _ = ∑ x ∈ t, ∑ y ∈ t, ∑ n ∈ s, f n x y := by
          calc
            (∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, f n x y)
                = ∑ x ∈ t, ∑ n ∈ s, ∑ y ∈ t, f n x y := by
                  rw [Finset.sum_comm]
            _ = ∑ x ∈ t, ∑ y ∈ t, ∑ n ∈ s, f n x y := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [Finset.sum_comm]
    _ = ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) * (∑ n ∈ s, star (φ n x) * φ n y) := by
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          simp [f]
          rw [← Finset.mul_sum]

theorem charReal_cross (n : ℤ) (x y : ℝ) :
    star (charReal ((n : ℝ) * x)) * charReal ((n : ℝ) * y) =
      star (charReal ((n : ℝ) * (x - y))) := by
  rw [mul_sub, charReal_sub, star_mul, star_star, mul_comm]

theorem dualQuadraticIdentity (s : Finset ℤ) (t : Finset ℝ) (b : ℝ → ℂ) :
    (∑ n ∈ s, ‖∑ x ∈ t, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) *
        (∑ n ∈ s, star (charReal ((n : ℝ) * (x - y)))) := by
  simpa only [charReal_cross] using
    dualExpansion s t (fun n x => charReal ((n : ℝ) * x)) b

theorem dualQuadraticIdentity_Icc (M : ℤ) (N : ℕ) (t : Finset ℝ) (b : ℝ → ℂ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ t, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) *
        (∑ n ∈ Finset.Icc (M + 1) (M + N), star (charReal ((n : ℝ) * (x - y)))) :=
  dualQuadraticIdentity (Finset.Icc (M + 1) (M + N)) t b

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: AnalyticNumberTheory.Mertens.MangoldtBridge

namespace AnalyticNumberTheory.Mertens

open Filter Topology Asymptotics

theorem zeta_euler_log_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    ∑' p : Nat.Primes, -Complex.log
      (1 - (1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (-s)) =
      LSeries
        (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n *
          ArithmeticFunction.vonMangoldt n / Real.log n) s :=
  DirichletCharacter.eulerProduct_log_eq_LSeries
    (χ := (1 : DirichletCharacter ℂ 1)) hs

theorem real_primeEulerLog_eq_log_riemannZeta {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-s))) =
      Real.log (riemannZeta (s : ℂ)).re := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum, log_riemannZeta_eq hs, Complex.ofReal_tsum]
  have h := zeta_euler_log_eq_LSeries (s := (s : ℂ)) (by simpa using hs)
  rw [LSeries_def₀ (by simp)] at h
  calc
    ∑' p : Nat.Primes, (↑(-Real.log (1 - (p : ℝ) ^ (-s))) : ℂ) =
        ∑' p : Nat.Primes, -Complex.log
          (1 - (1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (-(s : ℂ))) := by
      apply tsum_congr
      intro p
      have hp0 : (0 : ℝ) ≤ p := by positivity
      have hp1 : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
      have hpow : (p : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      rw [Complex.ofReal_neg, Complex.ofReal_log (by linarith),
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow hp0]
      rw [MulChar.one_apply (isUnit_of_subsingleton _)]
      simp
    _ = ∑' n : ℕ,
        (1 : DirichletCharacter ℂ 1) n * ArithmeticFunction.vonMangoldt n /
          Real.log n / (n : ℂ) ^ (s : ℂ) := h
    _ = ∑' n : ℕ,
        (↑(ArithmeticFunction.vonMangoldt n /
          ((n : ℝ) ^ s * Real.log n)) : ℂ) := by
      apply tsum_congr
      intro n
      rw [Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_cpow (Nat.cast_nonneg n)]
      rw [MulChar.one_apply (isUnit_of_subsingleton _)]
      simp
      ring

end AnalyticNumberTheory.Mertens

end

section

-- Source: AnalyticNumberTheory.Mertens.ConstantIdentity

namespace AnalyticNumberTheory.Mertens

open Filter Topology Real

theorem mertensConstant_eq_eulerMascheroni_of_primeFinitePart
    (hfinite : Tendsto
      (fun ε : ℝ =>
        (∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + ε))) + Real.log ε)
      (𝓝[>] 0)
      (𝓝 (mertensSecondConstant - Real.eulerMascheroniConstant))) :
    mertensSecondConstant + logarithmicCorrectionLimit =
      Real.eulerMascheroniConstant := by
  have hadd : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) :=
        tendsto_const_nhds
      have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hc.add hi
    · filter_upwards [eventually_mem_nhdsWithin] with ε hε
      exact Set.mem_Ioi.mpr (by simpa using hε)
  have hzero : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa using
      ((tendsto_id.sub (tendsto_const_nhds (x := (1 : ℝ)))).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 1))
  have hzeta : Tendsto
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
      (𝓝[>] 1) (𝓝 0) :=
    log_riemannZeta_add_log_sub_isBigO_ofReal.trans_tendsto hzero
  have hzetaε : Tendsto
      (fun ε : ℝ => Real.log (riemannZeta ((1 + ε : ℝ) : ℂ)).re + Real.log ε)
      (𝓝[>] 0) (𝓝 0) := by
    convert hzeta.comp hadd using 1; simp [Function.comp_def]
  have hcorrection : Tendsto
      (fun ε : ℝ => ∑' p : Nat.Primes, primeEulerCorrection (1 + ε) p)
      (𝓝[>] 0) (𝓝 logarithmicCorrectionLimit) :=
    tendsto_tsum_primeEulerCorrection_limit.comp hadd
  have hsum := hfinite.add hcorrection
  have heq : (fun ε : ℝ =>
      ((∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + ε))) + Real.log ε) +
        ∑' p : Nat.Primes, primeEulerCorrection (1 + ε) p) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ =>
        Real.log (riemannZeta ((1 + ε : ℝ) : ℂ)).re + Real.log ε) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    rw [← real_primeEulerLog_eq_log_riemannZeta (by linarith : 1 < 1 + ε),
      real_primeEulerLog_decomposition (by linarith : 1 < 1 + ε)]
    ring
  have hsumzero : Tendsto
      (fun ε : ℝ =>
        ((∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + ε))) + Real.log ε) +
          ∑' p : Nat.Primes, primeEulerCorrection (1 + ε) p)
      (𝓝[>] 0) (𝓝 0) := (tendsto_congr' heq).mpr hzetaε
  have hlimit : mertensSecondConstant - Real.eulerMascheroniConstant +
      logarithmicCorrectionLimit = 0 :=
    tendsto_nhds_unique hsum hsumzero
  linarith

end AnalyticNumberTheory.Mertens

end

section

-- Source: AnalyticNumberTheory.Sieve.BombieriVinogradov

namespace AnalyticNumberTheory.Sieve

open Real Finset

open scoped Classical

open scoped ArithmeticFunction.Moebius

def primesInAP (x q l : ℕ) : ℕ :=
  ((range (x + 1)).filter (fun p => p.Prime ∧ p ≡ l [MOD q])).card

noncomputable def logarithmicIntegral (x : ℝ) : ℝ :=
  x / log x

end AnalyticNumberTheory.Sieve

end

section

-- Source: AnalyticNumberTheory.Sieve.WeightedPan

namespace AnalyticNumberTheory.Sieve

open Finset Real

open scoped Classical

open scoped ArithmeticFunction.Moebius

open scoped ArithmeticFunction.omega

def unitResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun l => l.Coprime q)

end AnalyticNumberTheory.Sieve

end

section

-- Source: AnalyticNumberTheory.Sieve.LinearSieve

namespace AnalyticNumberTheory.Sieve

open Real BoundingSieve

open scoped Classical

noncomputable def sieveProductPrimeFactors (S : BoundingSieve) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)

end AnalyticNumberTheory.Sieve

end

section

-- Source: MathlibNt.SieveTheory.Selberg.TruncatedOptimalWeights

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

open Finset

namespace AnalyticNumberTheory.Sieve

lemma sum_moebius_eq_one {n : ℕ} :
    (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then (1 : ℝ) else 0 := by
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] using
    congrArg (fun f : ArithmeticFunction ℝ => f n)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))

lemma dvd_iff_div_dvd {e l d : ℕ} (he : e ≠ 0) (hd : d ∣ e) (hl : l ∣ e) :
    l ∣ d ↔ e / d ∣ e / l := by
  constructor
  · exact Nat.div_dvd_div_left hd
  · intro hdl
    have h := Nat.div_dvd_div_left (Nat.div_dvd_of_dvd hl) hdl
    simpa only [Nat.div_div_self hl he, Nat.div_div_self hd he] using h

lemma sum_moebius_quotient_of_dvd {e l : ℕ} (he : e ≠ 0) (hle : l ∣ e) :
    (∑ d ∈ e.divisors, if l ∣ d then (μ (e / d) : ℝ) else 0) =
      if e = l then (1 : ℝ) else 0 := by

  have hbij :
      (∑ d ∈ e.divisors, if l ∣ d then (μ (e / d) : ℝ) else 0) =
        ∑ d ∈ e.divisors, if d ∣ e / l then (μ d : ℝ) else 0 := by
    calc
      (∑ d ∈ e.divisors, if l ∣ d then (μ (e / d) : ℝ) else 0)
          = ∑ d ∈ e.divisors, if e / d ∣ e / l then (μ (e / d) : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun d hd => ?_
              simp only [dvd_iff_div_dvd he (Nat.mem_divisors.mp hd).1 hle]
      _ = ∑ d ∈ e.divisors, if d ∣ e / l then (μ d : ℝ) else 0 :=
        Nat.sum_div_divisors e (fun d => if d ∣ e / l then (μ d : ℝ) else 0)
  rw [hbij]

  have hfilter : e.divisors.filter (fun d => d ∣ e / l) = (e / l).divisors :=
    Nat.divisors_filter_dvd_of_dvd he (Nat.div_dvd_of_dvd hle)
  rw [← Finset.sum_filter]
  rw [hfilter]
  rw [sum_moebius_eq_one]
  by_cases hel : e = l
  · have hl0 : 0 < l := Nat.pos_of_dvd_of_pos hle (Nat.pos_of_ne_zero he)
    simp [hel]
    exact Nat.div_self hl0
  · have hdiv_ne : e / l ≠ 1 := by
      intro h
      apply hel
      calc
        e = l * (e / l) := by rw [mul_comm, Nat.div_mul_cancel hle]
        _ = l * 1 := by rw [h]
        _ = l := by rw [mul_one]
    simp [hdiv_ne, hel]

end AnalyticNumberTheory.Sieve

namespace MathlibNt.SieveTheory.LiuWeight

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: AnalyticNumberTheory.Sieve.GoldbachDensity

namespace AnalyticNumberTheory.Sieve

open Finset Real

noncomputable def goldbachNu : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun r => 1 / ((r : ℝ) - 1))

theorem goldbachNu_apply_prime {p : ℕ} (hp : p.Prime) :
    goldbachNu p = 1 / ((p : ℝ) - 1) := by
  simp [goldbachNu, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,
    Nat.Prime.primeFactors hp]

theorem goldbachNu_isMultiplicative : goldbachNu.IsMultiplicative := by
  exact ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem goldbachNu_pos_of_prime {p : ℕ} (hp : p.Prime) : 0 < goldbachNu p := by
  rw [goldbachNu_apply_prime hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden : 0 < (p : ℝ) - 1 := by linarith
  exact one_div_pos.mpr hden

theorem goldbachNu_lt_one_of_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    goldbachNu p < 1 := by
  rw [goldbachNu_apply_prime hp]
  have hp2r : (2 : ℝ) < p := by exact_mod_cast hp2
  have hden_pos : 0 < (p : ℝ) - 1 := by linarith
  rw [div_lt_iff₀ hden_pos, one_mul]
  linarith

theorem totient_eq_prod_primeFactors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hn,
    Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero), one_mul]

theorem goldbachNu_squarefree_eq_inv_totient {d : ℕ} (hd : Squarefree d) :
    goldbachNu d = (1 : ℝ) / (Nat.totient d : ℝ) := by
  have hnu : goldbachNu d = ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
    unfold goldbachNu
    rw [ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero]
  rw [hnu]
  have htot_nat : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) :=
    totient_eq_prod_primeFactors_of_squarefree hd
  rw [htot_nat]
  simp_rw [Nat.cast_prod]
  simp_rw [one_div]
  rw [Finset.prod_inv_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp1 : (1 : ℕ) ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  rw [Nat.cast_sub hp1]
  norm_num

end AnalyticNumberTheory.Sieve

end

section

-- Source: MathlibNt.SieveTheory.Arithmetic.SingularSeries

namespace MathlibNt.SieveTheory.SingularSeries

open Nat Real Finset

noncomputable def localFactor (p N : ℕ) : ℝ :=
  if p = 2 then
    if 2 ∣ N then 2 else 1
  else
    if p ∣ N then
      (p : ℝ) / (p - 1)
    else
      (p : ℝ) * (p - 2) / ((p - 1) ^ 2)

theorem localFactor_two {N : ℕ} (hN : Even N) : localFactor 2 N = 2 := by
  unfold localFactor
  rw [ite_eq_left rfl]
  obtain ⟨k, hk⟩ := hN
  rw [ite_eq_left ⟨k, by omega⟩]

theorem localFactor_of_dvd {p N : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpdvd : p ∣ N) :
    localFactor p N = (p : ℝ) / (p - 1) := by
  have _ := hp
  simp [localFactor, ne_of_gt hp2, hpdvd]

theorem localFactor_of_not_dvd {p N : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpn : ¬ p ∣ N) :
    localFactor p N = (p : ℝ) * (p - 2) / ((p - 1) ^ 2) := by
  have _ := hp
  simp [localFactor, ne_of_gt hp2, hpn]

theorem localFactor_pos {p N : ℕ} (hp : p.Prime) : 0 < localFactor p N := by
  by_cases h2 : p = 2
  · simp [localFactor, h2]; split_ifs <;> linarith
  · have hp2 : 2 < p := by
      rcases hp.eq_two_or_odd' with h | h
      · omega
      · have : 2 ≤ p := hp.two_le; omega
    by_cases hpdvd : p ∣ N
    · rw [localFactor_of_dvd hp hp2 hpdvd]
      have hp2le : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      exact div_pos (by exact_mod_cast hp.pos) (by linarith)
    · rw [localFactor_of_not_dvd hp hp2 hpdvd]
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hp2_pos : (0 : ℝ) < p - 2 := by
        have : (2 : ℝ) < p := by exact_mod_cast hp2
        linarith
      have hp1_pos : (0 : ℝ) < p - 1 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        linarith
      exact div_pos (mul_pos hp_pos hp2_pos) (sq_pos_of_pos hp1_pos)

noncomputable def singularSeriesTruncated (N z : ℕ) : ℝ :=
  ((range (z + 1)).filter Nat.Prime).prod (fun p => localFactor p N)

theorem singularSeriesTruncated_pos (N z : ℕ) (hz : 1 ≤ z) :
    0 < singularSeriesTruncated N z := by
  have _ := hz
  unfold singularSeriesTruncated
  apply Finset.prod_pos
  intro p hp
  have hp_prime : p.Prime := by simp_all
  exact localFactor_pos hp_prime

end MathlibNt.SieveTheory.SingularSeries

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMainTermNormalization

open MeasureTheory Set

open scoped Interval

namespace MathlibNt.SieveTheory.SuzukiMainTermNormalization

theorem hasDerivAt_log_div_log {D x : ℝ} (hx : x ≠ 0) (hlogx : Real.log x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log D / Real.log y)
      (- Real.log D / (x * (Real.log x) ^ 2)) x := by
  convert ((hasDerivAt_const x (Real.log D)).div
    (Real.hasDerivAt_log hx) hlogx) using 1
  ring

theorem stieltjesMainTerm_changeOfVariables
    {D w z s σ : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hH : Continuous H) :
    (∫ x in w..z,
      H (Real.log D / Real.log x) *
        (Real.log z / (x * (Real.log x) ^ 2))) =
      (1 / s) * ∫ t in s..σ, H t := by
  have hσ : 0 < σ := hs.trans_le hsσ
  have hD0 : 0 < D := lt_trans (by norm_num) hD
  have hlogD : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
  have hzpos : 0 < z := by rw [hz]; positivity
  have hwpos : 0 < w := by rw [hw]; positivity
  have hlogz : Real.log z = Real.log D / s := by
    rw [hz, Real.log_rpow hD0]
    ring
  have hlogw : Real.log w = Real.log D / σ := by
    rw [hw, Real.log_rpow hD0]
    ring
  have hz1 : 1 < z := by
    rw [hz]
    exact Real.one_lt_rpow hD (by positivity)
  have hw1 : 1 < w := by
    rw [hw]
    exact Real.one_lt_rpow hD (by positivity)
  have hwz : w ≤ z := by
    rw [hw, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le
      (one_div_le_one_div_of_le hs hsσ)
  let f : ℝ → ℝ := fun x => Real.log D / Real.log x
  let f' : ℝ → ℝ := fun x => - Real.log D / (x * (Real.log x) ^ 2)
  have hf : ∀ x ∈ [[w, z]], HasDerivAt f (f' x) x := by
    intro x hx
    have hxIcc : x ∈ Icc w z := by simpa [uIcc_of_le hwz] using hx
    have hx1 : 1 < x := hw1.trans_le hxIcc.1
    exact hasDerivAt_log_div_log (ne_of_gt (lt_trans (by norm_num) hx1))
      (ne_of_gt (Real.log_pos hx1))
  have hf' : ContinuousOn f' [[w, z]] := by
    intro x hx
    have hxIcc : x ∈ Icc w z := by simpa [uIcc_of_le hwz] using hx
    have hx1 : 1 < x := hw1.trans_le hxIcc.1
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans (by norm_num) hx1)
    have hlogx : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
    apply ContinuousAt.continuousWithinAt
    dsimp [f']
    exact continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log hx0).pow 2))
      (mul_ne_zero hx0 (pow_ne_zero 2 hlogx))
  have hsubst := intervalIntegral.integral_comp_mul_deriv hf hf' hH
  have hfw : f w = σ := by
    dsimp [f]
    rw [hlogw]
    field_simp
  have hfz : f z = s := by
    dsimp [f]
    rw [hlogz]
    field_simp
  rw [hfw, hfz] at hsubst
  calc
    (∫ x in w..z,
        H (Real.log D / Real.log x) *
          (Real.log z / (x * (Real.log x) ^ 2))) =
        (-1 / s) * ∫ x in w..z, (H ∘ f) x * f' x := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x hx
          dsimp [f, f']
          rw [hlogz]
          field_simp
    _ = (-1 / s) * ∫ t in σ..s, H t := by rw [hsubst]
    _ = (1 / s) * ∫ t in s..σ, H t := by
      rw [intervalIntegral.integral_symm]
      ring

end MathlibNt.SieveTheory.SuzukiMainTermNormalization

end
