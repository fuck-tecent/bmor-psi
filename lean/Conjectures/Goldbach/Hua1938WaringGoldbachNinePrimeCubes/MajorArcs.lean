import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.HardyLittlewood1922WaringAsymptoticMajorMinor.WaringSingularIntegral
import Conjectures.Goldbach.Hua1938WaringGoldbachNinePrimeCubes.Local

open Finset Set MeasureTheory
open scoped BigOperators Interval

namespace NinePrimeCubes

noncomputable section

private def primeClass (q r n : ℕ) : ℝ :=
  if Nat.mod n q = r then primeWeight n else 0

private def classLog (q P : ℕ) : ℝ :=
  Real.log (2 * (q : ℝ) * (P : ℝ)) + 1

private def primePowerWeight (n : ℕ) : ℝ :=
  if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

private lemma prime_power_class_error (D : ℝ)
    (hD : ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x ≤ D * Real.sqrt x)
    (q r X : ℕ) :
    ‖(∑ n ∈ (Finset.range (X + 1)).filter (fun n => Nat.mod n q = r),
        ArithmeticFunction.vonMangoldt n) -
      ∑ n ∈ Finset.range (X + 1), primeClass q r n‖ ≤ D * Real.sqrt (X : ℝ) := by
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  have hsum : (∑ n ∈ Finset.range (X + 1), primePowerWeight n) =
      Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
    have hsplit : Finset.range (X + 1) = insert 0 (Finset.Ioc 0 X) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp [primePowerWeight]
  calc
    _ ≤ ∑ n ∈ Finset.range (X + 1), primePowerWeight n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      by_cases hr : Nat.mod n q = r <;> by_cases hn' : n.Prime <;>
        simp [primeClass, primeWeight, primePowerWeight, hr, hn', ArithmeticFunction.vonMangoldt_apply_prime,
          Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          ArithmeticFunction.vonMangoldt_nonneg]
    _ ≤ _ := hsum ▸ hD (X : ℝ)

private lemma one_le_classLog {q P : ℕ} (hq : 0 < q) (hP : 1 ≤ P) :
    1 ≤ classLog q P := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hPR : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have harg : (1 : ℝ) ≤ 2 * (q : ℝ) * (P : ℝ) := by nlinarith
  unfold classLog
  linarith [Real.log_nonneg harg]

private lemma one_le_error_scale {q P : ℕ} (hq : 0 < q) (hP : 1 ≤ P) :
    1 ≤ Real.sqrt (P : ℝ) * classLog q P ^ 2 := by
  have h₁ : (1 : ℝ) ≤ Real.sqrt (P : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hP)
  have h₂ : 1 ≤ classLog q P ^ 2 := by
    nlinarith [one_le_classLog hq hP]
  exact one_le_mul_of_one_le_of_one_le h₁ h₂

private theorem prime_class_error
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ q r P : ℕ, 0 < q → r < q → Nat.Coprime r q → 2 ≤ P →
      ∀ t ∈ Set.Icc (0 : ℝ) P,
      ‖(∑ n ∈ Finset.range (⌊t⌋₊ + 1), primeClass q r n) -
        t / (Nat.totient q : ℝ)‖ ≤ C * Real.sqrt (P : ℝ) * classLog q P ^ 2 := by
  obtain ⟨A, hA, hAP⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  obtain ⟨D, hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C := A + |D| + 3
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro q r P hq hr hrc hP t ht
  have ht' : t ≤ (P : ℝ) := ht.2
  let X := ⌊t⌋₊
  have hXP : X ≤ P := by simpa [X] using Nat.floor_mono ht'
  have hXRt : (X : ℝ) ≤ t := Nat.floor_le ht.1
  have htX : t < (X : ℝ) + 1 := Nat.lt_floor_add_one t
  have hphi : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hq)
  let E := Real.sqrt (P : ℝ) * classLog q P ^ 2
  have hE : 1 ≤ E := one_le_error_scale hq (by omega)
  have hround : ‖(X : ℝ) / (Nat.totient q : ℝ) - t / (Nat.totient q : ℝ)‖ ≤ 1 := by
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_nonpos (sub_nonpos.mpr hXRt),
      abs_of_nonneg (zero_le_one.trans hphi), div_le_iff₀ (zero_lt_one.trans_le hphi), one_mul]
    linarith
  have hCE : 2 ≤ C * E := by
    calc
      2 ≤ C := by dsimp [C]; linarith [abs_nonneg D]
      _ = C * 1 := (mul_one _).symm
      _ ≤ C * E := mul_le_mul_of_nonneg_left hE hC.le
  by_cases hX : 2 ≤ X
  · let B := ∑ n ∈ (Finset.range (X + 1)).filter (fun n => Nat.mod n q = r),
      ArithmeticFunction.vonMangoldt n
    have hlogP : 0 ≤ Real.log (2 * (q : ℝ) * (P : ℝ)) := by
      have := one_le_classLog hq (by omega : 1 ≤ P)
      unfold classLog at this
      linarith
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
    have hqR' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hXP' : (X : ℝ) ≤ P := by exact_mod_cast hXP
    have hlogX : 0 ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) :=
      Real.log_nonneg (by nlinarith)
    have hlogXP : Real.log (2 * (q : ℝ) * (X : ℝ)) ≤ classLog q P := by
      have hlog := Real.log_le_log (show 0 < 2 * (q : ℝ) * (X : ℝ) by positivity)
        (mul_le_mul_of_nonneg_left hXP' (by positivity : 0 ≤ 2 * (q : ℝ)))
      unfold classLog
      linarith
    have hsqrt : Real.sqrt (X : ℝ) ≤ Real.sqrt (P : ℝ) := Real.sqrt_le_sqrt hXP'
    have hAP' : ‖B - (X : ℝ) / (Nat.totient q : ℝ)‖ ≤ A * E := by
      have h := hAP q r X hq hrc hX
      rw [Nat.mod_eq_of_lt hr] at h
      rw [Real.norm_eq_abs]
      refine h.trans ?_
      dsimp only [E]
      rw [← mul_assoc]
      gcongr
    have hpow : ‖(∑ n ∈ Finset.range (X + 1), primeClass q r n) - B‖ ≤ |D| * E := by
      rw [norm_sub_rev]
      refine (prime_power_class_error D hD q r X).trans ?_
      have hbase : Real.sqrt (X : ℝ) ≤ E := by
        calc
          _ ≤ Real.sqrt (P : ℝ) := hsqrt
          _ = Real.sqrt (P : ℝ) * 1 := (mul_one _).symm
          _ ≤ E := mul_le_mul_of_nonneg_left
            (by nlinarith [one_le_classLog hq (by omega : 1 ≤ P)]) (Real.sqrt_nonneg _)
      exact (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hbase (abs_nonneg _))
    change ‖(∑ n ∈ Finset.range (X + 1), primeClass q r n) -
      t / (Nat.totient q : ℝ)‖ ≤ C * Real.sqrt (P : ℝ) * classLog q P ^ 2
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (∑ n ∈ Finset.range (X + 1), primeClass q r n) B (t / (Nat.totient q : ℝ))
    have htri' := norm_sub_le_norm_sub_add_norm_sub B
      ((X : ℝ) / (Nat.totient q : ℝ)) (t / (Nat.totient q : ℝ))
    calc
      _ ≤ |D| * E + (A * E + 1) := by linarith
      _ ≤ C * E := by
        dsimp [C]
        linarith
      _ = _ := (mul_assoc _ _ _).symm
  · have hzero : (∑ n ∈ Finset.range (X + 1), primeClass q r n) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn' : n ≤ X := by simpa using Finset.mem_range.mp hn
      have hnp : ¬ n.Prime := fun hp => by
        have := hp.two_le
        omega
      simp [primeClass, primeWeight, hnp]
    have ht2 : t ≤ 2 := by
      have hX' : (X : ℝ) ≤ 1 := by exact_mod_cast (show X ≤ 1 by omega)
      linarith
    have hdiv : (0 : ℝ) ≤ t / (Nat.totient q : ℝ) :=
      div_nonneg ht.1 (zero_le_one.trans hphi)
    change ‖(∑ n ∈ Finset.range (X + 1), primeClass q r n) -
      t / (Nat.totient q : ℝ)‖ ≤ C * Real.sqrt (P : ℝ) * classLog q P ^ 2
    rw [hzero, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg hdiv, mul_assoc]
    exact (div_le_self ht.1 hphi).trans (ht2.trans hCE)


def cubicIntegral (P : ℕ) (β : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(P : ℝ), phase (β * t ^ 3)

private lemma hasDerivAt_cubicPhase (β t : ℝ) :
    HasDerivAt (fun x : ℝ => phase (β * x ^ 3))
      (6 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (t : ℂ) ^ 2 * phase (β * t ^ 3)) t := by
  have hd := ((hasDerivAt_pow 3 t).const_mul β).ofReal_comp
  have hd' := (hd.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  convert hd' using 1
  · rfl
  · simp only [phase, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring

private lemma cubic_summation_by_parts (P : ℕ) (β E : ℝ) (c : ℕ → ℂ) (d : ℂ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) (P : ℝ),
      ‖(∑ n ∈ Finset.range (⌊t⌋₊ + 1), c n) - d * (t : ℂ)‖ ≤ E) :
    ‖(∑ n ∈ Finset.range (P + 1), phase (β * (n : ℝ) ^ 3) * c n) -
      d * cubicIntegral P β‖ ≤ E * (1 + 6 * Real.pi * |β| * (P : ℝ) ^ 3) := by
  let f : ℝ → ℂ := fun t => phase (β * t ^ 3)
  let A : ℝ → ℂ := fun t => ∑ n ∈ Finset.range (⌊t⌋₊ + 1), c n
  let L : ℝ → ℂ := fun t => d * (t : ℂ)
  let g : ℝ → ℂ := fun t => deriv f t
  let K : ℝ := 6 * Real.pi * |β| * (P : ℝ) ^ 2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf : Continuous f := by
    dsimp [f]
    exact continuous_phase.comp (by fun_prop)
  have hdf : ∀ t : ℝ, HasDerivAt f
      (6 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (t : ℂ) ^ 2 * f t) t :=
    fun t => hasDerivAt_cubicPhase β t
  have hg : Continuous g := by
    have hgg : g = fun t : ℝ =>
        6 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (t : ℂ) ^ 2 * f t :=
      funext fun t => (hdf t).deriv
    rw [hgg]
    fun_prop
  have hL : Continuous L := by
    dsimp [L]
    fun_prop
  have hLg : Continuous fun t => g t * L t := hg.mul hL
  have hg_bound : ∀ t ∈ Set.Icc (0 : ℝ) (P : ℝ), ‖g t‖ ≤ K := by
    intro t ht
    change ‖deriv f t‖ ≤ K
    rw [(hdf t).deriv]
    have ht0 : 0 ≤ t := ht.1
    have htP : t ≤ (P : ℝ) := ht.2
    have hp0 : 0 ≤ Real.pi := Real.pi_pos.le
    have hnorm : ‖f t‖ = 1 := norm_phase _
    simp only [norm_mul, Complex.norm_I, mul_one, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_nonneg hp0, hnorm,
      show ‖(6 : ℂ)‖ = 6 by norm_num]
    dsimp only [K]
    gcongr
  have hAg : IntervalIntegrable (fun t => g t * A t) volume 0 (P : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hP0]
    have hmeas : Measurable A := (measurable_of_countable
      (fun j : ℕ => ∑ n ∈ Finset.range (j + 1), c n)).comp Nat.measurable_floor
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (hg.measurable.mul hmeas).aestronglyMeasurable (K * (E + ‖d‖ * (P : ℝ))) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht' : t ∈ Set.Icc (0 : ℝ) (P : ℝ) := ⟨ht.1.le, ht.2⟩
    have hAt : ‖A t‖ ≤ E + ‖d‖ * (P : ℝ) := by
      calc
        ‖A t‖ = ‖(A t - L t) + L t‖ := by rw [sub_add_cancel]
        _ ≤ ‖A t - L t‖ + ‖L t‖ := norm_add_le _ _
        _ ≤ E + ‖d‖ * (P : ℝ) := by
          have hLt : ‖L t‖ ≤ ‖d‖ * (P : ℝ) := by
            rw [show L t = d * (t : ℂ) by rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ht'.1]
            exact mul_le_mul_of_nonneg_left ht'.2 (norm_nonneg _)
          have hAt := h t ht'
          gcongr
    rw [norm_mul]
    exact mul_le_mul (hg_bound t ht') hAt (norm_nonneg _) hK
  have hRange (N : ℕ) : Finset.Icc 0 N = Finset.range (N + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and]
    omega
  have hab : (∑ n ∈ Finset.range (P + 1), f (n : ℝ) * c n) =
      f P * A P - ∫ t in (0 : ℝ)..(P : ℝ), g t * A t := by
    rw [intervalIntegral.integral_of_le hP0]
    simpa only [hRange, A, g, Nat.floor_natCast] using
      (sum_mul_eq_sub_integral_mul' c P (fun t _ => (hdf t).differentiableAt)
        (ContinuousOn.integrableOn_compact isCompact_Icc hg.continuousOn))
  have hd (t : ℝ) : HasDerivAt L d t := by
    simpa [L] using ((hasDerivAt_id t).ofReal_comp.const_mul d)
  have hparts : d * cubicIntegral P β =
      f P * L P - ∫ t in (0 : ℝ)..(P : ℝ), g t * L t := by
    have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := f) (v := L) (u' := g) (v' := fun _ => d) (a := (0 : ℝ)) (b := (P : ℝ))
      (fun t _ => by
        change HasDerivAt f (deriv f t) t
        rw [(hdf t).deriv]
        exact hdf t)
      (fun t _ => hd t)
      (hg.intervalIntegrable 0 (P : ℝ))
      (continuous_const.intervalIntegrable 0 (P : ℝ))
    have hL0 : L 0 = 0 := by simp [L]
    rw [hL0, mul_zero, sub_zero, intervalIntegral.integral_mul_const, mul_comm _ d] at hb
    exact hb
  have hend : ‖f P * (A P - L P)‖ ≤ E := by
    simpa only [norm_mul, show ‖f P‖ = 1 from norm_phase _, one_mul] using
      h (P : ℝ) (Set.mem_Icc.mpr ⟨hP0, le_rfl⟩)
  have hint : ‖∫ t in (0 : ℝ)..(P : ℝ), g t * (A t - L t)‖ ≤ K * E * (P : ℝ) := by
    have hh : ∀ t ∈ Set.uIoc (0 : ℝ) (P : ℝ), ‖g t * (A t - L t)‖ ≤ K * E := by
      intro t ht
      rw [Set.uIoc_of_le hP0] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) (P : ℝ) := ⟨ht.1.le, ht.2⟩
      rw [norm_mul]
      exact mul_le_mul (hg_bound t ht') (h t ht') (norm_nonneg _) hK
    simpa only [sub_zero, abs_of_nonneg hP0] using intervalIntegral.norm_integral_le_of_norm_le_const hh
  change ‖(∑ n ∈ Finset.range (P + 1), f (n : ℝ) * c n) - d * cubicIntegral P β‖ ≤ _
  rw [hab, hparts]
  have hsplit :
      f P * A P - (∫ t in (0 : ℝ)..(P : ℝ), g t * A t) -
        (f P * L P - ∫ t in (0 : ℝ)..(P : ℝ), g t * L t) =
      f P * (A P - L P) - ∫ t in (0 : ℝ)..(P : ℝ), g t * (A t - L t) := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub hAg (hLg.intervalIntegrable _ _)]
    ring
  rw [hsplit]
  calc
    _ ≤ ‖f P * (A P - L P)‖ + ‖∫ t in (0 : ℝ)..(P : ℝ), g t * (A t - L t)‖ :=
      norm_sub_le _ _
    _ ≤ E + K * E * (P : ℝ) := by gcongr
    _ = _ := by dsimp [K]; ring


private def reducedResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun r => Nat.Coprime r q)

private lemma phase_split_residue (q a n r : ℕ) (hq : 0 < q)
    (hn : Nat.mod n q = r) (β : ℝ) :
    phase (((a : ℝ) / (q : ℝ) + β) * (n : ℝ) ^ 3) =
      phase ((a : ℝ) / (q : ℝ) * (r : ℝ) ^ 3) * phase (β * (n : ℝ) ^ 3) := by
  let k := n / q
  have hNat : n = r + q * k := by
    have h := Nat.mod_add_div n q
    change Nat.mod n q + q * (n / q) = n at h
    rwa [hn, eq_comm] at h
  have hReal : (n : ℝ) = (r : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hNat
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  let m : ℕ := a * (3 * r ^ 2 * k + 3 * r * q * k ^ 2 + q ^ 2 * k ^ 3)
  have hshift : ((a : ℝ) / (q : ℝ) + β) * (n : ℝ) ^ 3 =
      ((a : ℝ) / (q : ℝ) * (r : ℝ) ^ 3 + β * (n : ℝ) ^ 3) + (m : ℝ) := by
    rw [hReal]
    dsimp only [m]
    push_cast
    field_simp [hqR]
    ring
  rw [hshift, phase_add, phase_add, show phase (m : ℝ) = 1 by
    exact_mod_cast phase_int (m : ℤ), mul_one]

private lemma coprime_remainder_iff (n q : ℕ) :
    Nat.Coprime (Nat.mod n q) q ↔ Nat.Coprime n q := by
  rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm n q, Nat.gcd_rec q n]
  rfl

private def classTwist (q r P : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (P + 1), phase (β * (n : ℝ) ^ 3) * (primeClass q r n : ℂ)

private lemma sum_non_coprime (q P : ℕ) (hq : 0 < q) (α : ℝ) :
    ‖∑ n ∈ (Finset.Icc 1 P).filter (fun n => ¬ Nat.Coprime n q),
        (primeWeight n : ℂ) * phase (α * (n : ℝ) ^ 3)‖ ≤ Real.log 4 * (q : ℝ) := by
  let S := (Finset.Icc 1 P).filter (fun n => ¬ Nat.Coprime n q)
  have hlog (n : ℕ) (hp : Nat.Prime n) : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hweight (n : ℕ) : 0 ≤ primeWeight n := by
    unfold primeWeight
    split_ifs with hp
    · exact hlog n hp
    · exact le_rfl
  have hsub : S.filter Nat.Prime ⊆ (Finset.Ioc 0 q).filter Nat.Prime := by
    intro n hn
    obtain ⟨hn, hp⟩ := Finset.mem_filter.mp hn
    have hcop := (Finset.mem_filter.mp hn).2
    have hdiv : n ∣ q := by
      by_contra hnd
      exact hcop (hp.coprime_iff_not_dvd.mpr hnd)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos, Nat.le_of_dvd hq hdiv⟩, hp⟩
  calc
    _ ≤ ∑ n ∈ S, ‖(primeWeight n : ℂ) * phase (α * (n : ℝ) ^ 3)‖ :=
      norm_sum_le _ _
    _ = ∑ n ∈ S, primeWeight n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight n)]
    _ = ∑ n ∈ S.filter Nat.Prime, Real.log (n : ℝ) := by
      conv_rhs => rw [Finset.sum_filter]
      rfl
    _ ≤ ∑ n ∈ (Finset.Ioc 0 q).filter Nat.Prime, Real.log (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n hn _ => hlog n (Finset.mem_filter.mp hn).2)
    _ = Chebyshev.theta (q : ℝ) := by simp [Chebyshev.theta]
    _ ≤ _ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg q)

private lemma primeSum_decompose (q a P : ℕ) (hq : 0 < q) (β : ℝ) :
    primeSum P ((a : ℝ) / (q : ℝ) + β) =
      (∑ r ∈ reducedResidues q,
        phase ((a : ℝ) / (q : ℝ) * (r : ℝ) ^ 3) * classTwist q r P β) +
      ∑ n ∈ (Finset.Icc 1 P).filter (fun n => ¬ Nat.Coprime n q),
        (primeWeight n : ℂ) * phase (((a : ℝ) / (q : ℝ) + β) * (n : ℝ) ^ 3) := by
  let α : ℝ := (a : ℝ) / (q : ℝ) + β
  let S := (Finset.Icc 1 P).filter (fun n => Nat.Coprime n q)
  have hmaps : ∀ n ∈ S, Nat.mod n q ∈ reducedResidues q := by
    intro n hn
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt n hq), (coprime_remainder_iff n q).mpr
        (Finset.mem_filter.mp hn).2⟩
  have hfiber (r : ℕ) (hr : r ∈ reducedResidues q) :
      S.filter (fun n => Nat.mod n q = r) = (Finset.Icc 1 P).filter (fun n => Nat.mod n q = r) := by
    ext n
    simp only [S, Finset.mem_filter]
    constructor
    · exact fun ⟨⟨hn, _⟩, hm⟩ => ⟨hn, hm⟩
    · rintro ⟨hn, hm⟩
      refine ⟨⟨hn, (coprime_remainder_iff n q).mp ?_⟩, hm⟩
      rw [hm]
      exact (Finset.mem_filter.mp hr).2
  have hsum (r : ℕ) : classTwist q r P β =
      ∑ n ∈ (Finset.Icc 1 P).filter (fun n => Nat.mod n q = r),
        phase (β * (n : ℝ) ^ 3) * (primeWeight n : ℂ) := by
    have hRange : Finset.range (P + 1) = insert 0 (Finset.Icc 1 P) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [classTwist, hRange, Finset.sum_insert (by simp)]
    have hzero : primeClass q r 0 = 0 := by simp [primeClass, primeWeight]
    rw [hzero, Complex.ofReal_zero, mul_zero, zero_add, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hh : Nat.mod n q = r <;> simp [primeClass, hh]
  have hcop :
      (∑ n ∈ S, (primeWeight n : ℂ) * phase (α * (n : ℝ) ^ 3)) =
      ∑ r ∈ reducedResidues q,
        phase ((a : ℝ) / (q : ℝ) * (r : ℝ) ^ 3) * classTwist q r P β := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hfiber r hr, hsum r, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [phase_split_residue q a n r hq (Finset.mem_filter.mp hn).2 β]
    ring
  unfold primeSum weightedSum
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 P) (fun n => Nat.Coprime n q)]
  exact congrArg (fun x => x + _) hcop

theorem majorArcEstimate
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a P : ℕ), 0 < q → 2 ≤ P → ∀ β : ℝ,
      ‖primeSum P ((a : ℝ) / (q : ℝ) + β) -
        (unitGauss q a / (Nat.totient q : ℂ)) * cubicIntegral P β‖ ≤
        C * (q : ℝ) * Real.sqrt (P : ℝ) * (Real.log (2 * (q : ℝ) * (P : ℝ)) + 1) ^ 2 *
          (1 + 6 * Real.pi * |β| * (P : ℝ) ^ 3) := by
  obtain ⟨C, hC, hAP⟩ := prime_class_error hGRH
  refine ⟨C + Real.log 4, by positivity, ?_⟩
  intro q a P hq hP β
  let d : ℂ := (Nat.totient q : ℂ)⁻¹
  let B : ℝ := 1 + 6 * Real.pi * |β| * (P : ℝ) ^ 3
  let E : ℝ := C * Real.sqrt (P : ℝ) * classLog q P ^ 2
  have hd (t : ℝ) : d * (t : ℂ) = Complex.ofReal (t / (Nat.totient q : ℝ)) := by
    simp [d, div_eq_mul_inv, mul_comm]
  have herr (r : ℕ) (hr : r ∈ reducedResidues q) :
      ‖classTwist q r P β - d * cubicIntegral P β‖ ≤ E * B := by
    obtain ⟨hr', hrc⟩ := Finset.mem_filter.mp hr
    refine cubic_summation_by_parts P β E (fun n => (primeClass q r n : ℂ)) d
      (fun t ht => ?_)
    rw [hd t, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real]
    exact hAP q r P hq (Finset.mem_range.mp hr') hrc hP t ht
  have hmain :
      (unitGauss q a / (Nat.totient q : ℂ)) * cubicIntegral P β =
        ∑ r ∈ reducedResidues q, phase ((a : ℝ) / (q : ℝ) * (r : ℝ) ^ 3) *
          (d * cubicIntegral P β) := by
    rw [← Finset.sum_mul]
    unfold unitGauss reducedResidues d
    ring
  rw [primeSum_decompose q a P hq β, hmain]
  have htri (u v w : ℂ) : ‖u + v - w‖ ≤ ‖u - w‖ + ‖v‖ := by
    rw [show u + v - w = (u - w) + v by ring]
    exact norm_add_le _ _
  refine (htri _ _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have hsum :
      (∑ r ∈ reducedResidues q, ‖phase ((a : ℝ) / (q : ℝ) * (r : ℝ) ^ 3) *
        (classTwist q r P β - d * cubicIntegral P β)‖) ≤ (q : ℝ) * (E * B) := by
    calc
      _ ≤ ∑ _r ∈ reducedResidues q, E * B := by
        apply Finset.sum_le_sum
        intro r hr
        rw [norm_mul, norm_phase, one_mul]
        exact herr r hr
      _ = ((reducedResidues q).card : ℝ) * (E * B) := by simp
      _ ≤ (q : ℝ) * (E * B) := by
        have hle : (reducedResidues q).card ≤ q := by
          simpa [reducedResidues] using Finset.card_filter_le (s := Finset.range q)
            (p := fun r => Nat.Coprime r q)
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
        dsimp [E, B]
        positivity
  have hnoncop := sum_non_coprime q P hq ((a : ℝ) / (q : ℝ) + β)
  have hscale : 1 ≤ Real.sqrt (P : ℝ) * classLog q P ^ 2 * B := by
    have hB : 1 ≤ B := by
      have : 0 ≤ 6 * Real.pi * |β| * (P : ℝ) ^ 3 := by positivity
      dsimp [B]
      linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_error_scale hq (by omega)) hB
  refine le_trans (b := (q : ℝ) * (E * B) + Real.log 4 * (q : ℝ)) ?_ ?_
  · gcongr
    exact (norm_sum_le _ _).trans hsum
  have hscale' : Real.log 4 * (q : ℝ) ≤ Real.log 4 * (q : ℝ) *
      (Real.sqrt (P : ℝ) * classLog q P ^ 2 * B) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale
      (show 0 ≤ Real.log 4 * (q : ℝ) by positivity)
  calc
    _ ≤ (q : ℝ) * (E * B) + Real.log 4 * (q : ℝ) *
        (Real.sqrt (P : ℝ) * classLog q P ^ 2 * B) := by linarith
    _ = _ := by dsimp [E, classLog, B]; ring


private theorem norm_cubicIntegral_le (P : ℕ) (β : ℝ) :
    ‖cubicIntegral P β‖ ≤ (P : ℝ) := by
  unfold cubicIntegral
  simpa [abs_of_nonneg (Nat.cast_nonneg P : (0 : ℝ) ≤ P)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (P : ℝ)) (fun t _ => le_of_eq (norm_phase (β * t ^ 3))))

private theorem continuous_cubicIntegral (P : ℕ) : Continuous (cubicIntegral P) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_phase.comp (by change Continuous (fun p : ℝ × ℝ => p.1 * p.2 ^ 3); fun_prop)

private theorem norm_unitGauss_div_totient_le (q a : ℕ) (hq : 0 < q) :
    ‖unitGauss q a / (Nat.totient q : ℂ)‖ ≤ 1 := by
  have hphi : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  rw [norm_div, Complex.norm_natCast, div_le_one hphi]
  unfold unitGauss
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_phase, sum_const, nsmul_eq_mul, mul_one]
  have heq : (Finset.range q).filter (fun r => Nat.Coprime r q) =
      (Finset.range q).filter (fun r => Nat.Coprime q r) := by
    ext r
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => Nat.coprime_comm
  rw [heq, ← Nat.totient_eq_card_coprime]

private lemma norm_primeSum_le_three_mul (P : ℕ) (α : ℝ) :
    ‖primeSum P α‖ ≤ 3 * (P : ℝ) := by
  have hp (n : ℕ) : 0 ≤ primeWeight n := by
    by_cases hn : n.Prime
    · simp only [primeWeight, ite_eq_left hn]
      exact Real.log_nonneg (by exact_mod_cast hn.one_le)
    · simp [primeWeight, hn]
  have hIcc : Finset.Ioc 0 P = Finset.Icc 1 P := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  calc
    ‖primeSum P α‖ ≤
        ∑ n ∈ Finset.Icc 1 P, ‖(primeWeight n : ℂ) * phase (α * (n : ℝ) ^ 3)‖ :=
      (show ‖∑ n ∈ Finset.Icc 1 P,
        (primeWeight n : ℂ) * phase (α * (n : ℝ) ^ 3)‖ ≤ _ from norm_sum_le _ _)
    _ = ∑ n ∈ Finset.Icc 1 P, primeWeight n := by
      simp only [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hp _)]
    _ = Chebyshev.theta (P : ℝ) := by
      simp [Chebyshev.theta, Finset.sum_filter, primeWeight, hIcc]
    _ ≤ Real.log 4 * (P : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg P)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (show 0 < (4 : ℝ) by norm_num)])
      (Nat.cast_nonneg P)

private lemma norm_ninth_power_sub_le {x y : ℂ} {R : ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖x ^ 9 - y ^ 9‖ ≤ 9 * R ^ 8 * ‖x - y‖ := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  rw [← geom_sum₂_mul x y 9, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range 9, R ^ 8 := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow, norm_pow]
      have he : i + (9 - 1 - i) = 8 := by
        have := Finset.mem_range.mp hi
        omega
      rw [← he, pow_add]
      gcongr
    _ = _ := by norm_num [Finset.sum_const]

open AnalyticNumberTheory.AdditiveNumberTheory

/-- The archimedean factor restricted to the width of one major arc. -/
def truncatedSingularIntegral (P N : ℕ) (H : ℝ) : ℂ :=
  ∫ β in (-(1 / H))..(1 / H), cubicIntegral P β ^ 9 * phase (-(N : ℝ) * β)

set_option maxHeartbeats 1500000 in
/-- Integrating the pointwise approximation across the disjoint major arcs. -/
theorem majorArcIntegralEstimate
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P N : ℕ) (Q H : ℝ), 2 ≤ P → 1 ≤ Q → 2 * Q ^ 2 < H →
      ‖majorArcIntegralFixed (fun α => primeSum P α ^ 9 * phase (-(N : ℝ) * α)) Q H -
        (∑ q ∈ majorArcDenoms Q, singularTerm q N) * truncatedSingularIntegral P N H‖ ≤
        C * Q ^ 3 * (P : ℝ) ^ 8 * Real.sqrt (P : ℝ) * (Real.log (2 * Q * (P : ℝ)) + 1) ^ 2 *
          (1 + 6 * Real.pi * ((P : ℝ) ^ 3 / H)) / H := by
  obtain ⟨C, hC, hpoint⟩ := majorArcEstimate hGRH
  refine ⟨18 * 3 ^ 8 * C, by positivity, ?_⟩
  intro P N Q H hP hQ hsep
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hH : 0 < H := (by positivity : 0 ≤ 2 * Q ^ 2).trans_lt hsep
  have hQ0 := zero_lt_one.trans_le hQ
  let L := Real.log (2 * Q * (P : ℝ)) + 1
  let W := 1 + 6 * Real.pi * ((P : ℝ) ^ 3 / H)
  let B := C * Q * Real.sqrt (P : ℝ) * L ^ 2 * W
  let E := 9 * (3 * (P : ℝ)) ^ 8 * B
  let F : ℝ → ℂ := fun α => primeSum P α ^ 9 * phase (-(N : ℝ) * α)
  let J : ℝ → ℂ := fun β => cubicIntegral P β ^ 9 * phase (-(N : ℝ) * β)
  have hF : Continuous F := (continuous_primeSum P |>.pow 9).mul
    (continuous_phase.comp (by fun_prop))
  have hJ : Continuous J := (continuous_cubicIntegral P |>.pow 9).mul
    (continuous_phase.comp (by fun_prop))
  have hlo : -(1 / H) ≤ 1 / H := (neg_nonpos.mpr (by positivity)).trans (by positivity)
  have hL1 : 1 ≤ L := by
    have harg : 1 ≤ 2 * Q * (P : ℝ) := by nlinarith
    dsimp [L]
    linarith [Real.log_nonneg harg]
  have hq1 (q : ℕ) (hq : q ∈ majorArcDenoms Q) : 1 ≤ q :=
    (Finset.mem_Icc.mp hq).1
  have hqQ (q : ℕ) (hq : q ∈ majorArcDenoms Q) : (q : ℝ) ≤ Q := by
    exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le hQ0.le)
  have hshift (q a : ℕ) (hq : q ∈ majorArcDenoms Q) :
      (∫ α in majorArcFixed q (a : ℤ) H, F α) =
        ∫ β in (-(1 / H))..(1 / H), F ((a : ℝ) / (q : ℝ) + β) := by
    simpa only [Int.cast_natCast] using
      (setIntegral_majorArcFixed_eq F (hq1 q hq) (a : ℤ) hH)
  have hmod (q a : ℕ) (β : ℝ) :
      ((unitGauss q a / (q.totient : ℂ)) * cubicIntegral P β) ^ 9 *
        phase (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)) = normalizedFrequency q N a * J β := by
    have he : -(N : ℝ) * ((a : ℝ) / (q : ℝ) + β) =
        -(a : ℝ) * (N : ℝ) / (q : ℝ) + -(N : ℝ) * β := by ring
    rw [he, phase_add, mul_pow]
    unfold normalizedFrequency J
    ring
  have herr (q a : ℕ) (hq : q ∈ majorArcDenoms Q) (β : ℝ) (hβ : |β| ≤ 1 / H) :
      ‖F ((a : ℝ) / (q : ℝ) + β) - normalizedFrequency q N a * J β‖ ≤ E := by
    have hq0 : 0 < q := hq1 q hq
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    have hP0 : (0 : ℝ) < P := zero_lt_one.trans_le hP1
    have hlog : 0 ≤ Real.log (2 * (q : ℝ) * (P : ℝ)) + 1 :=
      zero_le_one.trans (one_le_classLog hq0 (by omega))
    have hlogQ : Real.log (2 * (q : ℝ) * (P : ℝ)) + 1 ≤ L := by
      unfold L
      gcongr
      exact hqQ q hq
    let x := primeSum P ((a : ℝ) / (q : ℝ) + β)
    let y := (unitGauss q a / (q.totient : ℂ)) * cubicIntegral P β
    have hxy : ‖x - y‖ ≤ B := by
      refine (hpoint q a P hq0 hP β).trans ?_
      have hW : 1 + 6 * Real.pi * |β| * (P : ℝ) ^ 3 ≤ W := by
        have hβ' : |β| * (P : ℝ) ^ 3 ≤ (P : ℝ) ^ 3 / H := by
          calc
            _ ≤ (1 / H) * (P : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hβ (by positivity)
            _ = _ := by ring
        have := mul_le_mul_of_nonneg_left hβ' (show 0 ≤ 6 * Real.pi by positivity)
        dsimp only [W]
        linarith
      dsimp only [B]
      gcongr
      exact hqQ q hq
    have hx : ‖x‖ ≤ 3 * (P : ℝ) := norm_primeSum_le_three_mul _ _
    have hy : ‖y‖ ≤ 3 * (P : ℝ) := by
      dsimp only [y]
      rw [norm_mul]
      calc
        _ ≤ 1 * (P : ℝ) := mul_le_mul (norm_unitGauss_div_totient_le q a hq0)
          (norm_cubicIntegral_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ _ := by simp only [one_mul]; linarith
    rw [← hmod q a β]
    change ‖x ^ 9 * _ - y ^ 9 * _‖ ≤ _
    rw [← sub_mul, norm_mul, norm_phase, mul_one]
    exact (norm_ninth_power_sub_le hx hy).trans
      (mul_le_mul_of_nonneg_left hxy (by positivity))
  have harc (q a : ℕ) (hq : q ∈ majorArcDenoms Q) :
      ‖(∫ α in majorArcFixed q (a : ℤ) H, F α) -
        normalizedFrequency q N a * truncatedSingularIntegral P N H‖ ≤ E * (2 / H) := by
    have hF' : Continuous fun β : ℝ => F ((a : ℝ) / (q : ℝ) + β) :=
      hF.comp (continuous_const.add continuous_id)
    have hJ' : Continuous fun β : ℝ => normalizedFrequency q N a * J β :=
      continuous_const.mul hJ
    change ‖(∫ α in majorArcFixed q (a : ℤ) H, F α) -
      normalizedFrequency q N a * (∫ β in -(1 / H)..(1 / H), J β)‖ ≤ _
    rw [hshift q a hq, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hF'.intervalIntegrable _ _) (hJ'.intervalIntegrable _ _)]
    have hh : ∀ β ∈ Set.uIoc (-(1 / H)) (1 / H),
        ‖F ((a : ℝ) / (q : ℝ) + β) - normalizedFrequency q N a * J β‖ ≤ E := by
      intro β hβ
      rw [Set.uIoc_of_le hlo] at hβ
      exact herr q a hq β (abs_le.mpr ⟨hβ.1.le, hβ.2⟩)
    have hw : |1 / H - -(1 / H)| = 2 / H := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      ring
    simpa only [hw] using intervalIntegral.norm_integral_le_of_norm_le_const hh
  have hseries : (∑ q ∈ majorArcDenoms Q, singularTerm q N) *
      truncatedSingularIntegral P N H =
      ∑ q ∈ majorArcDenoms Q, ∑ a ∈ coprimeResidues q,
        normalizedFrequency q N a * truncatedSingularIntegral P N H := by
    simp only [singularTerm, coprimeResidues, Finset.sum_mul]
  have hE : 0 ≤ E := by dsimp [E, B, W]; positivity
  have hwidth : 0 ≤ (2 : ℝ) / H := by positivity
  have hdenoms : ((majorArcDenoms Q).card : ℝ) ≤ Q := by
    rw [majorArcDenoms, Nat.card_Icc, show ⌊Q⌋₊ + 1 - 1 = ⌊Q⌋₊ by omega]
    exact Nat.floor_le hQ0.le
  have hint : IntegrableOn F (majorArcsFixed Q H) :=
    hF.integrableOn_Icc.mono_set (majorArcsFixed_subset_Icc hQ hsep)
  change ‖majorArcIntegralFixed F Q H -
      (∑ q ∈ majorArcDenoms Q, singularTerm q N) * truncatedSingularIntegral P N H‖ ≤ _
  rw [majorArcIntegralFixed_eq_sum hsep hint, hseries, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ majorArcDenoms Q,
        ‖∑ a ∈ coprimeResidues q, ((∫ α in majorArcFixed q (a : ℤ) H, F α) -
          normalizedFrequency q N a * truncatedSingularIntegral P N H)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _q ∈ majorArcDenoms Q, Q * (E * (2 / H)) := by
      refine Finset.sum_le_sum fun q hq => (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ coprimeResidues q, E * (2 / H) := Finset.sum_le_sum fun a _ => harc q a hq
        _ = ((coprimeResidues q).card : ℝ) * (E * (2 / H)) := by simp
        _ ≤ _ := by
          have hcard : (coprimeResidues q).card ≤ q := by
            simpa [coprimeResidues] using (Finset.card_filter_le (s := Finset.range q)
              (p := fun r => Nat.Coprime r q))
          refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans (hqQ q hq))
            (mul_nonneg hE hwidth)
    _ = ((majorArcDenoms Q).card : ℝ) * (Q * (E * (2 / H))) := by simp
    _ ≤ Q * (Q * (E * (2 / H))) :=
      mul_le_mul_of_nonneg_right hdenoms (by positivity)
    _ = _ := by dsimp [E, B, L, W]; ring


set_option maxHeartbeats 1000000 in
/-- A uniform power saving for the integrated error at the cubic major-arc scales. -/
theorem majorArcIntegralPowerSaving
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P N : ℕ), 2 ≤ P →
      let Q := (P : ℝ) ^ ((1 : ℝ) / 20)
      let H := (P : ℝ) ^ ((59 : ℝ) / 20)
      ‖majorArcIntegralFixed (fun α => primeSum P α ^ 9 * phase (-(N : ℝ) * α)) Q H -
        (∑ q ∈ majorArcDenoms Q, singularTerm q N) * truncatedSingularIntegral P N H‖ ≤
        C * (P : ℝ) ^ ((47 : ℝ) / 8) := by
  obtain ⟨C, hC, hmajor⟩ := majorArcIntegralEstimate hGRH
  refine ⟨C * 34 ^ 2 * (1 + 6 * Real.pi), by positivity, ?_⟩
  intro P N hP
  let x : ℝ := P
  let Q := x ^ ((1 : ℝ) / 20)
  let H := x ^ ((59 : ℝ) / 20)
  have hx2 : 2 ≤ x := show (2 : ℝ) ≤ (P : ℝ) by exact_mod_cast hP
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by positivity
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hx1.le (by norm_num)
  have hH : 0 < H := Real.rpow_pos_of_pos hx0 _
  have hsep : 2 * Q ^ 2 < H := by
    have hQ2 : Q ^ 2 = x ^ ((1 : ℝ) / 10) := by
      dsimp only [Q]
      rw [← Real.rpow_mul_natCast hx0.le]
      norm_num
    have hg : x < x ^ ((57 : ℝ) / 20) := by
      calc
        x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num)
    calc
      _ = 2 * x ^ ((1 : ℝ) / 10) := by rw [hQ2]
      _ < x ^ ((57 : ℝ) / 20) * x ^ ((1 : ℝ) / 10) :=
        mul_lt_mul_of_pos_right (hx2.trans_lt hg) (Real.rpow_pos_of_pos hx0 _)
      _ = H := by
        rw [← Real.rpow_add hx0]
        norm_num [H]
  have hQx : Q ≤ x := by
    calc
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
      _ = _ := Real.rpow_one x
  let L := Real.log (2 * Q * x) + 1
  let T := x ^ ((1 : ℝ) / 16)
  have hT : 1 ≤ T := Real.one_le_rpow hx1.le (by norm_num)
  have hL0 : 0 ≤ L := by
    have harg : 1 ≤ 2 * Q * x := by nlinarith
    dsimp only [L]
    linarith [Real.log_nonneg harg]
  have hL : L ≤ 34 * T := by
    have hlog := Real.log_le_log (show 0 < 2 * Q * x by positivity)
      (by gcongr : 2 * Q * x ≤ 2 * x * x)
    have hlogs : Real.log (2 * x * x) = Real.log 2 + Real.log x + Real.log x := by
      rw [Real.log_mul (mul_ne_zero (by norm_num) hx0.ne') hx0.ne',
        Real.log_mul (by norm_num) hx0.ne']
    rw [hlogs] at hlog
    have hlog2 := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    have hlogx : Real.log x ≤ 16 * T := by
      have h := Real.log_le_rpow_div (ε := (1 : ℝ) / 16) hx0.le (by norm_num)
      dsimp only [T]
      linarith
    dsimp only [L]
    linarith
  have hL2 : L ^ 2 ≤ 34 ^ 2 * x ^ ((1 : ℝ) / 8) := by
    calc
      _ ≤ (34 * T) ^ 2 := by gcongr
      _ = _ := by
        dsimp only [T]
        rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
        norm_num
  have h3Q : x ^ 3 / H = Q := by
    dsimp only [H, Q]
    rw [← Real.rpow_natCast x 3, ← Real.rpow_sub hx0]
    norm_num
  have hW : 1 + 6 * Real.pi * (x ^ 3 / H) ≤ (1 + 6 * Real.pi) * Q := by
    rw [h3Q]
    linarith
  change ‖majorArcIntegralFixed (fun α => primeSum P α ^ 9 * phase (-(N : ℝ) * α)) Q H -
      (∑ q ∈ majorArcDenoms Q, singularTerm q N) * truncatedSingularIntegral P N H‖ ≤
      C * 34 ^ 2 * (1 + 6 * Real.pi) * x ^ ((47 : ℝ) / 8)
  refine (hmajor P N Q H hP hQ1 hsep).trans ?_
  change C * Q ^ 3 * x ^ 8 * Real.sqrt x * L ^ 2 * (1 + 6 * Real.pi * (x ^ 3 / H)) / H ≤ _
  calc
    _ ≤ C * Q ^ 3 * x ^ 8 * Real.sqrt x * (34 ^ 2 * x ^ ((1 : ℝ) / 8)) *
        ((1 + 6 * Real.pi) * Q) / H := by gcongr
    _ = _ := by
      have hQ3 : Q ^ 3 = x ^ ((3 : ℝ) / 20) := by
        dsimp only [Q]
        rw [← Real.rpow_mul_natCast hx0.le]
        norm_num
      rw [hQ3, Real.sqrt_eq_rpow, ← Real.rpow_natCast x 8]
      dsimp only [Q, H]
      calc
        _ = C * 34 ^ 2 * (1 + 6 * Real.pi) *
            (x ^ ((3 : ℝ) / 20) * x ^ ((8 : ℕ) : ℝ) * x ^ ((1 : ℝ) / 2) *
              x ^ ((1 : ℝ) / 8) * x ^ ((1 : ℝ) / 20) / x ^ ((59 : ℝ) / 20)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
            ← Real.rpow_add hx0, ← Real.rpow_sub hx0]
          norm_num

/-- On the cubic scales the integrated major-arc error is uniformly little-oh of the main scale. -/
theorem majorArcIntegralEventuallySmall
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P : ℕ in Filter.atTop, ∀ N : ℕ,
      let Q := (P : ℝ) ^ ((1 : ℝ) / 20)
      let H := (P : ℝ) ^ ((59 : ℝ) / 20)
      ‖majorArcIntegralFixed (fun α => primeSum P α ^ 9 * phase (-(N : ℝ) * α)) Q H -
        (∑ q ∈ majorArcDenoms Q, singularTerm q N) * truncatedSingularIntegral P N H‖ ≤
        ε * (P : ℝ) ^ 6 := by
  obtain ⟨C, _, hC⟩ := majorArcIntegralPowerSaving hGRH
  have hlim : Filter.Tendsto (fun P : ℕ => C * (P : ℝ) ^ (-((1 : ℝ) / 8)))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ) / 8)).comp
        tendsto_natCast_atTop_atTop).const_mul C
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hlim.eventually_lt_const hε] with P hP hsmall
  intro N
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hexp : (P : ℝ) ^ ((47 : ℝ) / 8) =
      (P : ℝ) ^ (-((1 : ℝ) / 8)) * (P : ℝ) ^ 6 := by
    rw [← Real.rpow_natCast (P : ℝ) 6, ← Real.rpow_add hP0]
    norm_num
  refine (hC P N hP).trans ?_
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall.le (by positivity)


theorem cubicIntegral_rescale (P : ℕ) (β : ℝ) :
    cubicIntegral P β = (P : ℂ) * waringOscillatoryIntegral 3 (β * (P : ℝ) ^ 3) := by
  have h := intervalIntegral.smul_integral_comp_mul_right
    (a := (0 : ℝ)) (b := 1) (fun t : ℝ => phase (β * t ^ 3)) (P : ℝ)
  simpa [cubicIntegral, waringOscillatoryIntegral, phase_eq_e, mul_pow, mul_assoc,
    mul_left_comm, mul_comm, Algebra.smul_def] using h.symm

theorem truncatedSingularIntegral_rescale {P : ℕ} (hP : 0 < P) (N : ℕ) (H : ℝ) :
    truncatedSingularIntegral P N H =
      (P : ℂ) ^ 6 * ∫ u in (-((P : ℝ) ^ 3 / H))..((P : ℝ) ^ 3 / H),
        waringOscillatoryIntegral 3 u ^ 9 * phase (-u * ((N : ℝ) / (P : ℝ) ^ 3)) := by
  let x : ℝ := P
  have hx : x ≠ 0 := by
    have : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
    exact this.ne'
  let F : ℝ → ℂ := fun u =>
    waringOscillatoryIntegral 3 u ^ 9 * phase (-u * ((N : ℝ) / x ^ 3))
  have hphase (β : ℝ) : phase (-(N : ℝ) * β) =
      phase (-(β * x ^ 3) * ((N : ℝ) / x ^ 3)) := by
    congr 1
    field_simp [hx]
  have he (β : ℝ) : cubicIntegral P β ^ 9 * phase (-(N : ℝ) * β) =
      (P : ℂ) ^ 9 * F (β * x ^ 3) := by
    rw [cubicIntegral_rescale, hphase, mul_pow, mul_assoc]
  unfold truncatedSingularIntegral
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right F (pow_ne_zero 3 hx)]
  have hleft : -(1 / H) * x ^ 3 = -(x ^ 3 / H) := by ring
  have hright : 1 / H * x ^ 3 = x ^ 3 / H := by ring
  rw [hleft, hright, Algebra.smul_def]
  have hcoeff : (P : ℂ) ^ 9 * algebraMap ℝ ℂ ((x ^ 3)⁻¹) = (P : ℂ) ^ 6 := by
    have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    simp only [Complex.coe_algebraMap, Complex.ofReal_inv, Complex.ofReal_pow, x,
      Complex.ofReal_natCast]
    field_simp [hPc]
  rw [← mul_assoc, hcoeff]

private theorem star_interval_integral (f : ℝ → ℂ) (a b : ℝ) :
    star (∫ t in a..b, f t) = ∫ t in a..b, star (f t) :=
  (Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm f).symm

private theorem star_cubicIntegral (P : ℕ) (β : ℝ) :
    star (cubicIntegral P β) = cubicIntegral P (-β) := by
  simp only [cubicIntegral, star_interval_integral, star_phase, neg_mul]

theorem star_truncatedSingularIntegral (P N : ℕ) (H : ℝ) :
    star (truncatedSingularIntegral P N H) = truncatedSingularIntegral P N H := by
  let F : ℝ → ℂ := fun β => cubicIntegral P β ^ 9 * phase (-(N : ℝ) * β)
  have hF (β : ℝ) : star (F β) = F (-β) := by
    dsimp only [F]
    rw [star_mul, star_pow, star_cubicIntegral, star_phase, mul_comm, neg_mul_eq_mul_neg]
  calc
    _ = ∫ β in -(1 / H)..(1 / H), star (F β) := star_interval_integral F _ _
    _ = ∫ β in -(1 / H)..(1 / H), F (-β) := by simp only [hF]
    _ = _ := by simpa [truncatedSingularIntegral, F] using
      (intervalIntegral.integral_comp_neg F (a := -(1 / H)) (b := 1 / H))

theorem truncatedSingularIntegral_im_eq_zero (P N : ℕ) (H : ℝ) :
    (truncatedSingularIntegral P N H).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_truncatedSingularIntegral P N H)

end

end NinePrimeCubes
