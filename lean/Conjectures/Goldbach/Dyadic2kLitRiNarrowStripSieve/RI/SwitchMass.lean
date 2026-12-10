import Conjectures.Goldbach.Dyadic2kLitP3starUpperSieveGrh.Proof2

/-! Partial summation on exponent bands for the two switched sieve masses. -/

open scoped BigOperators
open Filter MeasureTheory

namespace Dyadic2k.RI

open Dyadic2k.P3star (primeInterval)

private theorem finite_weighted_partialSum {ι : Type*} (P : Finset ι) {a b : ℝ} (hab : a ≤ b)
    (v w : ι → ℝ) (hv : ∀ i ∈ P, v i ∈ Set.Ioc a b)
    {g D : ℝ → ℝ} (hd : ∀ x ∈ Set.uIcc a b, HasDerivAt g (D x) x)
    (hD : IntervalIntegrable D volume a b) :
    IntervalIntegrable (fun x => D x * ∑ i ∈ P, (if v i ≤ x then w i else 0)) volume a b ∧
    (∑ i ∈ P, w i * g (v i)) =
      (∑ i ∈ P, w i) * g b -
        ∫ x in a..b, D x * ∑ i ∈ P, (if v i ≤ x then w i else 0) := by
  let F (i : ι) := (Set.Ici (v i)).indicator (fun x : ℝ => w i * D x)
  have hi (i : ι) (_ : i ∈ P) : IntegrableOn (F i) (Set.Ioc a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hD.const_mul _)).indicator measurableSet_Ici
  have heq (x : ℝ) : D x * (∑ i ∈ P, if v i ≤ x then w i else 0) = ∑ i ∈ P, F i x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : v i ≤ x <;> simp [F, h, mul_comm]
  refine ⟨?_, ?_⟩
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    have hsum : IntegrableOn (fun x => ∑ i ∈ P, F i x) (Set.Ioc a b) := integrable_finsetSum P hi
    exact hsum.congr_fun (fun x _ => (heq x).symm) measurableSet_Ioc
  have hsum :
      (∫ x in a..b, D x * ∑ i ∈ P, (if v i ≤ x then w i else 0)) =
        ∑ i ∈ P, w i * (g b - g (v i)) := by
    rw [intervalIntegral.integral_of_le hab]
    calc
      _ = ∫ x in Set.Ioc a b, ∑ i ∈ P, F i x := setIntegral_congr_fun measurableSet_Ioc fun x _ => heq x
      _ = ∑ i ∈ P, ∫ x in Set.Ioc a b, F i x := integral_finsetSum _ hi
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hiP
        obtain ⟨ha, hb⟩ := hv i hiP
        have he : Set.Ioc a b ∩ Set.Ici (v i) = Set.Icc (v i) b := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc, Set.mem_Ici]
          constructor
          · rintro ⟨⟨_, hu⟩, hl⟩
            exact ⟨hl, hu⟩
          · rintro ⟨hl, hu⟩
            exact ⟨⟨ha.trans_le hl, hu⟩, hl⟩
        dsimp only [F]
        rw [setIntegral_indicator measurableSet_Ici, he, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul]
        have hD' := hD.mono_set (by
          rw [Set.uIcc_of_le hb, Set.uIcc_of_le hab]
          exact Set.Icc_subset_Icc_left ha.le)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x ?_) hD']
        rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb] at *
        exact ⟨ha.le.trans hx.1, hx.2⟩
  rw [hsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

noncomputable def exponentPrimeWeight (H a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ p ∈ primeInterval ⌊H ^ a⌋₊ ⌊H ^ b⌋₊, (p : ℝ)⁻¹ * g (Real.log p / Real.log H)

noncomputable def exponentPrimeMass (H a b : ℝ) : ℝ :=
  ∑ p ∈ primeInterval ⌊H ^ a⌋₊ ⌊H ^ b⌋₊, (p : ℝ)⁻¹

noncomputable def reciprocalPrimePrefix (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹

theorem exponentPrimeMass_eq_prefix_sub {H a b : ℝ} (hH : 1 ≤ H) (hab : a ≤ b) :
    exponentPrimeMass H a b = reciprocalPrimePrefix (H ^ b) - reciprocalPrimePrefix (H ^ a) := by
  have hfloor := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH hab)
  have hsub : Nat.primesLE ⌊H ^ a⌋₊ ⊆ Nat.primesLE ⌊H ^ b⌋₊ := by
    intro p hp
    obtain ⟨hp₀, hp₁⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp₀.trans hfloor, hp₁⟩
  have heq : primeInterval ⌊H ^ a⌋₊ ⌊H ^ b⌋₊ =
      Nat.primesLE ⌊H ^ b⌋₊ \ Nat.primesLE ⌊H ^ a⌋₊ := by
    ext p
    simp only [primeInterval, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp, and_comm]
  rw [exponentPrimeMass, reciprocalPrimePrefix, reciprocalPrimePrefix, heq]
  exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)

/-- A Mertens remainder on prefixes gives a uniform approximation for all upper
endpoints in a fixed exponent band. -/
theorem exponentPrimeMass_uniform_of_prefix {a b C M : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hprefix : ∀ x : ℝ, 2 ≤ x →
      |reciprocalPrimePrefix x - (Real.log (Real.log x) + M)| ≤ C / Real.log x)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ H : ℝ in atTop, ∀ t ∈ Set.Icc a b,
      |exponentPrimeMass H a t - (Real.log t - Real.log a)| ≤ ε := by
  have haPow := (tendsto_rpow_atTop ha).eventually_ge_atTop 2
  have hlog := Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), haPow,
    hlog.eventually_ge_atTop ((2 * C) / (ε * a))] with H hH hHa hlarge t ht
  have hH₀ : 0 < H := by linarith
  have hell := Real.log_pos hH
  have ht₀ := ha.trans_le ht.1
  let E (x : ℝ) := reciprocalPrimePrefix (H ^ x) - (Real.log (Real.log (H ^ x)) + M)
  have hEt : |E t| ≤ C / (a * Real.log H) := by
    have hHt := hHa.trans (Real.rpow_le_rpow_of_exponent_le hH.le ht.1)
    exact (hprefix _ hHt).trans (div_le_div_of_nonneg_left hC (mul_pos ha hell) (by
      rw [Real.log_rpow hH₀]; exact mul_le_mul_of_nonneg_right ht.1 hell.le))
  have hEa : |E a| ≤ C / (a * Real.log H) := by
    simpa only [E, Real.log_rpow hH₀] using hprefix _ hHa
  have heq : exponentPrimeMass H a t - (Real.log t - Real.log a) = E t - E a := by
    rw [exponentPrimeMass_eq_prefix_sub hH.le ht.1]
    dsimp only [E]
    rw [Real.log_rpow hH₀, Real.log_rpow hH₀, Real.log_mul ht₀.ne' hell.ne', Real.log_mul ha.ne' hell.ne']
    ring
  have hfinal : 2 * C / (a * Real.log H) ≤ ε := by
    have hmul := (div_le_iff₀ (mul_pos hε ha)).mp hlarge
    exact (div_le_iff₀ (mul_pos ha hell)).mpr (by nlinarith only [hmul])
  rw [heq]
  calc
    _ ≤ |E t| + |E a| := abs_sub _ _
    _ ≤ C / (a * Real.log H) + C / (a * Real.log H) := add_le_add hEt hEa
    _ = 2 * C / (a * Real.log H) := by ring
    _ ≤ ε := hfinal

theorem exponentPrimeWeight_partialSum {H a b : ℝ} (hH : 1 < H) (hab : a ≤ b)
    {g D : ℝ → ℝ} (hd : ∀ x ∈ Set.uIcc a b, HasDerivAt g (D x) x)
    (hD : IntervalIntegrable D volume a b) :
    IntervalIntegrable (fun t => D t * exponentPrimeMass H a t) volume a b ∧
    exponentPrimeWeight H a b g = exponentPrimeMass H a b * g b -
      ∫ t in a..b, D t * exponentPrimeMass H a t := by
  classical
  let v (p : ℕ) := Real.log p / Real.log H
  let P (t : ℝ) := primeInterval ⌊H ^ a⌋₊ ⌊H ^ t⌋₊
  have hH₀ : 0 < H := by linarith
  have hlog := Real.log_pos hH
  have hlow {p : ℕ} (hp : p.Prime) : ⌊H ^ a⌋₊ < p ↔ a < v p := by
    change ⌊H ^ a⌋₊ < p ↔ a < Real.log p / Real.log H
    rw [Nat.floor_lt' hp.ne_zero, lt_div_iff₀ hlog]
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
    constructor
    · intro hh
      have hh' := Real.log_lt_log (Real.rpow_pos_of_pos hH₀ a) hh
      rwa [Real.log_rpow hH₀] at hh'
    · intro hh
      by_contra! hbad
      have hh' := Real.log_le_log hp₀ hbad
      rw [Real.log_rpow hH₀] at hh'
      exact not_lt_of_ge hh' hh
  have hupp {p : ℕ} (hp : p.Prime) (t : ℝ) : p ≤ ⌊H ^ t⌋₊ ↔ v p ≤ t := by
    change p ≤ ⌊H ^ t⌋₊ ↔ Real.log p / Real.log H ≤ t
    rw [Nat.le_floor_iff' hp.ne_zero, div_le_iff₀ hlog]
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
    constructor
    · intro hh
      have hh' := Real.log_le_log hp₀ hh
      rwa [Real.log_rpow hH₀] at hh'
    · intro hh
      by_contra! hbad
      have hh' := Real.log_lt_log (Real.rpow_pos_of_pos hH₀ t) hbad
      rw [Real.log_rpow hH₀] at hh'
      exact not_lt_of_ge hh hh'
  have hv (p : ℕ) (hp : p ∈ P b) : v p ∈ Set.Ioc a b := by
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    exact ⟨(hlow hpP).mp (Finset.mem_Ioc.mp hpI).1, (hupp hpP b).mp (Finset.mem_Ioc.mp hpI).2⟩
  have hbody (t : ℝ) (ht : t ∈ Set.Icc a b) :
      D t * (∑ p ∈ P b, (if v p ≤ t then (p : ℝ)⁻¹ else 0)) = D t * exponentPrimeMass H a t := by
    have heq : (P b).filter (fun p => v p ≤ t) = P t := by
      ext p
      simp only [P, primeInterval, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hp₀, _⟩, hpP⟩, hpt⟩
        exact ⟨⟨hp₀, (hupp hpP t).mpr hpt⟩, hpP⟩
      · rintro ⟨⟨hp₀, hpt⟩, hpP⟩
        have hpt' := (hupp hpP t).mp hpt
        exact ⟨⟨⟨hp₀, (hupp hpP b).mpr (hpt'.trans ht.2)⟩, hpP⟩, hpt'⟩
    change D t * (∑ p ∈ P b, (if v p ≤ t then (p : ℝ)⁻¹ else 0)) = D t * ∑ p ∈ P t, (p : ℝ)⁻¹
    rw [← Finset.sum_filter, heq]
  obtain ⟨hi, hsum⟩ := finite_weighted_partialSum (P b) hab v (fun p => (p : ℝ)⁻¹) hv hd hD
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hi ⊢
    exact hi.congr_fun (fun t ht => hbody t (Set.Ioc_subset_Icc_self ht)) measurableSet_Ioc
  · rw [exponentPrimeWeight, hsum]
    apply congrArg (exponentPrimeMass H a b * g b - ·)
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    exact hbody

/-- A uniform reciprocal band limit transports any continuously differentiable weight. -/
theorem exponentPrimeWeight_tendsto_of_mass {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g D : ℝ → ℝ} (hd : ∀ x ∈ Set.uIcc a b, HasDerivAt g (D x) x)
    (hD : ContinuousOn D (Set.Icc a b))
    (hmass : ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop, ∀ t ∈ Set.Icc a b,
      |exponentPrimeMass H a t - (Real.log t - Real.log a)| ≤ ε) :
    Tendsto (fun H : ℝ => exponentPrimeWeight H a b g) atTop
      (nhds (∫ t in a..b, g t / t)) := by
  let M (t : ℝ) := Real.log t - Real.log a
  let K := |g b| + ∫ t in a..b, |D t|
  have hD' : IntervalIntegrable D volume a b := hD.intervalIntegrable_of_Icc hab
  have hM : ContinuousOn M (Set.Icc a b) := by
    have hlog : ContinuousOn Real.log (Set.Icc a b) := fun x hx =>
      (Real.continuousAt_log (ha.trans_le hx.1).ne').continuousWithinAt
    exact hlog.sub continuousOn_const
  have hdM (x : ℝ) (hx : x ∈ Set.uIcc a b) : HasDerivAt M x⁻¹ x := by
    rw [Set.uIcc_of_le hab] at hx
    exact (Real.hasDerivAt_log (ha.trans_le hx.1).ne').sub_const _
  have hInv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc a b) :=
    continuousOn_id.inv₀ fun _ hx => (ha.trans_le hx.1).ne'
  have hI : (∫ t in a..b, g t / t) = M b * g b - ∫ t in a..b, D t * M t := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd hdM hD'
      (hInv.intervalIntegrable_of_Icc hab)
    simpa [M, div_eq_mul_inv, mul_comm] using h
  have hK : 0 ≤ K := add_nonneg (abs_nonneg _)
    (intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (K + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hmass δ hδ] with H hH hclose
  have hb : |exponentPrimeMass H a b - M b| ≤ δ := hclose b ⟨hab, le_rfl⟩
  obtain ⟨hGI, hsum⟩ := exponentPrimeWeight_partialSum hH hab hd hD'
  have hMI : IntervalIntegrable (fun t => D t * M t) volume a b :=
    (hD.mul hM).intervalIntegrable_of_Icc hab
  have hDelta : IntervalIntegrable (fun t => D t * (exponentPrimeMass H a t - M t)) volume a b := by
    simpa only [mul_sub] using hGI.sub hMI
  have hE : |∫ t in a..b, D t * (exponentPrimeMass H a t - M t)| ≤ δ * ∫ t in a..b, |D t| := by
    calc
      _ ≤ ∫ t in a..b, |D t * (exponentPrimeMass H a t - M t)| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
          (f := fun t => D t * (exponentPrimeMass H a t - M t)) hab
      _ ≤ ∫ t in a..b, δ * |D t| := by
        apply intervalIntegral.integral_mono_on hab hDelta.abs (hD'.abs.const_mul δ)
        intro t ht
        rw [abs_mul, mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hclose t ht) (abs_nonneg _)
      _ = _ := intervalIntegral.integral_const_mul ..
  have hdiff : exponentPrimeWeight H a b g - (∫ t in a..b, g t / t) =
      (exponentPrimeMass H a b - M b) * g b -
        ∫ t in a..b, D t * (exponentPrimeMass H a t - M t) := by
    rw [hsum, hI]
    simp only [mul_sub, intervalIntegral.integral_sub hGI hMI]
    ring
  rw [Real.dist_eq, hdiff]
  calc
    _ ≤ |(exponentPrimeMass H a b - M b) * g b| +
        |∫ t in a..b, D t * (exponentPrimeMass H a t - M t)| := abs_sub _ _
    _ ≤ δ * |g b| + δ * ∫ t in a..b, |D t| := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) hE
    _ = δ * K := by rw [mul_add]
    _ < ε := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)

end Dyadic2k.RI
