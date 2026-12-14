import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart001
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart003
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart004
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart005

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticSiegelFiniteExceptions

open Complex

namespace DirichletCharacter

theorem exists_fixed_conductor_quadratic_LFunction_one_lower
    (q : ℕ) [NeZero q] (η : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
          c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re := by
  classical
  let ratio : DirichletCharacter ℂ q → ℝ := fun χ =>
    if χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ ≠ 1 then
      (q : ℝ) ^ (-η) / (χ.LFunction 1).re
    else 0
  obtain ⟨M, hM⟩ := Finite.exists_le ratio
  let B : ℝ := max 0 M
  let c : ℝ := 1 / (B + 1)
  have hB0 : 0 ≤ B := le_max_left 0 M
  have hden : 0 < B + 1 := by linarith
  refine ⟨c, one_div_pos.mpr hden, ?_⟩
  intro χ hprimitive hquad hnonprincipal
  have hL : 0 < (χ.LFunction 1).re :=
    LFunction_apply_one_re_pos_of_sq_eq_one hquad hnonprincipal
  have hratio : (q : ℝ) ^ (-η) / (χ.LFunction 1).re ≤ B := by
    calc
      (q : ℝ) ^ (-η) / (χ.LFunction 1).re = ratio χ := by
        simp [ratio, hprimitive, hquad, hnonprincipal]
      _ ≤ M := hM χ
      _ ≤ B := le_max_right 0 M
  have hpow_le : (q : ℝ) ^ (-η) ≤ B * (χ.LFunction 1).re :=
    (div_le_iff₀ hL).mp hratio
  have hpow_le' : (q : ℝ) ^ (-η) ≤ (B + 1) * (χ.LFunction 1).re := by
    nlinarith
  change (1 / (B + 1)) * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re
  rw [one_div, inv_mul_eq_div]
  exact (div_le_iff₀ hden).mpr (by simpa [mul_comm] using hpow_le')

theorem exists_below_conductor_quadratic_LFunction_one_lower
    (Q : ℕ) (η : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        q < Q → χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
          c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re := by
  induction Q with
  | zero =>
      refine ⟨1, zero_lt_one, ?_⟩
      intro q _ χ hq
      exact (Nat.not_lt_zero q hq).elim
  | succ Q ih =>
      obtain ⟨c₀, hc₀, h₀⟩ := ih
      by_cases hQ : Q = 0
      · subst Q
        refine ⟨c₀, hc₀, ?_⟩
        intro q _ χ hq
        have : q = 0 := Nat.lt_one_iff.mp hq
        exact (NeZero.ne q this).elim
      · let _ : NeZero Q := ⟨hQ⟩
        obtain ⟨c₁, hc₁, h₁⟩ :=
          exists_fixed_conductor_quadratic_LFunction_one_lower Q η
        refine ⟨min c₀ c₁, lt_min hc₀ hc₁, ?_⟩
        intro q _ χ hq hprimitive hquad hnonprincipal
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
        · exact (mul_le_mul_of_nonneg_right (min_le_left c₀ c₁)
              (Real.rpow_nonneg (Nat.cast_nonneg q) (-η))).trans
            (h₀ q χ hlt hprimitive hquad hnonprincipal)
        · exact (mul_le_mul_of_nonneg_right (min_le_right c₀ c₁)
              (Real.rpow_nonneg (Nat.cast_nonneg q) (-η))).trans
            (h₁ χ hprimitive hquad hnonprincipal)

theorem exists_quadratic_LFunction_one_lower_of_eventual
    (η : ℝ) (_hη : 0 < η)
    (hlarge : ∃ (Q : ℕ) (c : ℝ), 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        Q ≤ q → χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
          c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
          c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re := by
  obtain ⟨Q, cLarge, hcLarge, hLarge⟩ := hlarge
  obtain ⟨c₀, hc₀, h₀⟩ :=
    exists_below_conductor_quadratic_LFunction_one_lower Q η
  refine ⟨min c₀ cLarge, lt_min hc₀ hcLarge, ?_⟩
  intro q _ χ hprimitive hquad hnonprincipal
  by_cases hq : q < Q
  · exact (mul_le_mul_of_nonneg_right (min_le_left c₀ cLarge)
        (Real.rpow_nonneg (Nat.cast_nonneg q) (-η))).trans
      (h₀ q χ hq hprimitive hquad hnonprincipal)
  · exact (mul_le_mul_of_nonneg_right (min_le_right c₀ cLarge)
        (Real.rpow_nonneg (Nat.cast_nonneg q) (-η))).trans
      (hLarge q χ (Nat.le_of_not_gt hq) hprimitive hquad hnonprincipal)

end DirichletCharacter

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeOrderedQuadrature

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory LiLiuPrereqBuchstab

open AnalyticNumberTheory.Mertens (primeReciprocalSum primesUpTo mem_primesUpTo
  primesUpTo_mono mertensSecond_eventually mertensSecondConstant)

open scoped Classical Topology Interval

noncomputable def primeOrderedMertensConstant : ℝ :=
  mertensSecond_eventually.choose

theorem primeOrderedMertensConstant_pos : 0 < primeOrderedMertensConstant :=
  mertensSecond_eventually.choose_spec.1

noncomputable def primeOrderedMertensStart : ℝ :=
  max 2 (eventually_atTop.mp mertensSecond_eventually.choose_spec.2).choose

theorem primeOrderedMertensStart_spec :
    1 < primeOrderedMertensStart ∧
      ∀ x : ℝ, primeOrderedMertensStart ≤ x →
        |primeReciprocalSum ⌊x⌋₊ - (log (log x) + mertensSecondConstant)| ≤
          primeOrderedMertensConstant / log x := by
  refine ⟨lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _), ?_⟩
  intro x hx
  exact (eventually_atTop.mp mertensSecond_eventually.choose_spec.2).choose_spec x
    ((le_max_right _ _).trans hx)

theorem primeOrdered_reciprocal_prefix_sub {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ primesIoc a b, 1 / (p : ℝ)) =
      primeReciprocalSum ⌊b⌋₊ - primeReciprocalSum ⌊a⌋₊ := by
  have he : primesIoc a b = primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊ := by
    apply Finset.ext
    intro p
    simp only [mem_primesIoc (ha.trans hab), Finset.mem_sdiff, mem_primesUpTo,
      Nat.le_floor_iff ha, Nat.le_floor_iff (ha.trans hab)]
    constructor
    · rintro ⟨hp, hpa, hpb⟩
      exact ⟨⟨hp, hpb⟩, fun h => (not_le_of_gt hpa) h.2⟩
    · rintro ⟨⟨hp, hpb⟩, hpa⟩
      exact ⟨hp, lt_of_not_ge (fun h => hpa ⟨hp, h⟩), hpb⟩
  rw [he, primeReciprocalSum, primeReciprocalSum, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff (primesUpTo_mono (Nat.floor_mono hab))

theorem primeOrdered_log_density_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / (t * log t)) = log (log b) - log (log a) := by
  simpa only [one_div, div_eq_mul_inv, mul_inv, one_mul] using
    (integral_inv_div_log ha (ha.trans_le hab))

theorem primeOrdered_reciprocal_discrepancy {a b : ℝ}
    (ha : primeOrderedMertensStart ≤ a) (hab : a ≤ b) :
    |(∑ p ∈ primesIoc a b, 1 / (p : ℝ)) -
      ∫ t in a..b, 1 / (t * log t)| ≤
      2 * primeOrderedMertensConstant / log a := by
  have ha1 := primeOrderedMertensStart_spec.1.trans_le ha
  have ha0 : 0 < a := lt_trans zero_lt_one ha1
  rw [primeOrdered_reciprocal_prefix_sub ha0.le hab,
    primeOrdered_log_density_integral ha1 hab]
  have heq :
      primeReciprocalSum ⌊b⌋₊ - primeReciprocalSum ⌊a⌋₊ -
        (log (log b) - log (log a)) =
      (primeReciprocalSum ⌊b⌋₊ - (log (log b) + mertensSecondConstant)) -
        (primeReciprocalSum ⌊a⌋₊ - (log (log a) + mertensSecondConstant)) := by ring
  rw [heq]
  calc
    _ ≤ |primeReciprocalSum ⌊b⌋₊ - (log (log b) + mertensSecondConstant)| +
        |primeReciprocalSum ⌊a⌋₊ - (log (log a) + mertensSecondConstant)| :=
      abs_sub _ _
    _ ≤ primeOrderedMertensConstant / log b + primeOrderedMertensConstant / log a := by
      exact add_le_add (primeOrderedMertensStart_spec.2 b (ha.trans hab))
        (primeOrderedMertensStart_spec.2 a ha)
    _ ≤ primeOrderedMertensConstant / log a + primeOrderedMertensConstant / log a := by
      exact add_le_add (div_le_div_of_nonneg_left primeOrderedMertensConstant_pos.le
        (log_pos ha1) (log_le_log ha0 hab)) le_rfl
    _ = _ := by ring

theorem primeOrdered_exponent_density_integral {R A B : ℝ}
    (hR : 1 < R) (hA : 0 < A) (hAB : A ≤ B) :
    (∫ t in R ^ A..R ^ B, 1 / (t * log t)) =
      ∫ t in A..B, 1 / t := by
  have hR0 : 0 < R := lt_trans zero_lt_one hR
  have hlR : 0 < log R := log_pos hR
  have hB : 0 < B := hA.trans_le hAB
  rw [primeOrdered_log_density_integral (one_lt_rpow hR hA)
    (rpow_le_rpow_of_exponent_le hR.le hAB),
    log_rpow hR0, log_rpow hR0, log_mul hB.ne' hlR.ne',
    log_mul hA.ne' hlR.ne']
  rw [integral_one_div_of_pos hA hB, log_div hB.ne' hA.ne']
  ring

theorem primeOrdered_exponent_density_bounds {A B : ℝ}
    (hA : 1 / 10 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1 / 2) :
    0 ≤ (∫ t in A..B, 1 / t) ∧ (∫ t in A..B, 1 / t) ≤ 4 := by
  have ha : 0 < A := by linarith
  have hc : ContinuousOn (fun t : ℝ => 1 / t) (uIcc A B) :=
    continuousOn_const.div continuousOn_id
      (fun t ht => ne_of_gt (ha.trans_le ((uIcc_of_le hAB ▸ ht).1)))
  constructor
  · apply intervalIntegral.integral_nonneg hAB
    intro t ht
    exact one_div_nonneg.mpr (ha.le.trans ht.1)
  · have h := intervalIntegral.integral_mono_on (μ := volume) hAB hc.intervalIntegrable
      (intervalIntegrable_const (c := (10 : ℝ)))
      (fun t ht => (div_le_iff₀ (ha.trans_le ht.1)).2 (by linarith [ht.1]))
    rw [intervalIntegral.integral_const] at h
    simp only [smul_eq_mul] at h
    linarith

noncomputable def primeOrderedDiscrepancy (R : ℝ) : ℝ :=
  20 * primeOrderedMertensConstant / log R + 1 / R ^ (1 / 10 : ℝ)

theorem primeOrderedDiscrepancy_nonneg {R : ℝ} (hR : 1 < R) :
    0 ≤ primeOrderedDiscrepancy R := by
  have := log_pos hR
  have := primeOrderedMertensConstant_pos
  unfold primeOrderedDiscrepancy
  positivity

theorem primeOrdered_reciprocal_Ioc_uniform_bound {R A B : ℝ}
    (hR : 1 < R) (hstart : primeOrderedMertensStart ≤ R ^ (1 / 10 : ℝ))
    (hA : 1 / 10 ≤ A) (hAB : A ≤ B) (_hB : B ≤ 1 / 2) :
    |(∑ p ∈ primesIoc (R ^ A) (R ^ B), 1 / (p : ℝ)) -
      ∫ t in A..B, 1 / t| ≤
      20 * primeOrderedMertensConstant / log R := by
  have hlR := log_pos hR
  have hlow := rpow_le_rpow_of_exponent_le hR.le hA
  have ha := hstart.trans hlow
  have hab := rpow_le_rpow_of_exponent_le hR.le hAB
  have h := primeOrdered_reciprocal_discrepancy ha hab
  rw [primeOrdered_exponent_density_integral hR (by linarith) hAB] at h
  have hlog : log (R ^ A) = A * log R := log_rpow (by linarith) A
  apply h.trans
  show 2 * primeOrderedMertensConstant / log (R ^ A) ≤
    20 * primeOrderedMertensConstant / log R
  calc
    _ ≤ 2 * primeOrderedMertensConstant / ((1 / 10) * log R) := by
      rw [hlog]
      exact div_le_div_of_nonneg_left (by positivity [primeOrderedMertensConstant_pos])
        (by positivity) (mul_le_mul_of_nonneg_right hA hlR.le)
    _ = _ := by ring

theorem primeOrdered_reciprocal_Icc_uniform_bound {R A B : ℝ}
    (hR : 1 < R) (hstart : primeOrderedMertensStart ≤ R ^ (1 / 10 : ℝ))
    (hA : 1 / 10 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1 / 2) :
    |(∑ p ∈ primesIcc (R ^ A) (R ^ B), 1 / (p : ℝ)) -
      ∫ t in A..B, 1 / t| ≤ primeOrderedDiscrepancy R := by
  rw [sum_primesIcc_eq_sum_primesIoc_add (rpow_nonneg (by linarith) _)
    (fun t : ℝ => 1 / t)]
  have h := primeOrdered_reciprocal_Ioc_uniform_bound hR hstart hA hAB hB
  have ha0 : 0 < R ^ A := rpow_pos_of_pos (by linarith) _
  have hlow : 0 < R ^ (1 / 10 : ℝ) := rpow_pos_of_pos (by linarith) _
  have hatom : |if ∃ p ∈ primesIcc (R ^ A) (R ^ B), (p : ℝ) = R ^ A
      then 1 / R ^ A else 0| ≤ 1 / R ^ (1 / 10 : ℝ) := by
    split_ifs
    · rw [abs_of_pos (one_div_pos.mpr ha0)]
      exact one_div_le_one_div_of_le hlow
        (rpow_le_rpow_of_exponent_le hR.le hA)
    · simp only [abs_zero]
      positivity
  have hh := abs_add_le
    ((∑ p ∈ primesIoc (R ^ A) (R ^ B), 1 / (p : ℝ)) - ∫ t in A..B, 1 / t)
    (if ∃ p ∈ primesIcc (R ^ A) (R ^ B), (p : ℝ) = R ^ A then 1 / R ^ A else 0)
  rw [show (∑ p ∈ primesIoc (R ^ A) (R ^ B), 1 / (p : ℝ)) +
      (if ∃ p ∈ primesIcc (R ^ A) (R ^ B), (p : ℝ) = R ^ A then 1 / R ^ A else 0) -
      (∫ t in A..B, 1 / t) =
      ((∑ p ∈ primesIoc (R ^ A) (R ^ B), 1 / (p : ℝ)) - ∫ t in A..B, 1 / t) +
      (if ∃ p ∈ primesIcc (R ^ A) (R ^ B), (p : ℝ) = R ^ A then 1 / R ^ A else 0)
      by ring]
  unfold primeOrderedDiscrepancy
  linarith

theorem primeOrderedDiscrepancy_tendsto :
    Tendsto primeOrderedDiscrepancy atTop (𝓝 0) := by
  have hl : Tendsto (fun R : ℝ => 20 * primeOrderedMertensConstant / log R)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have ha : Tendsto (fun R : ℝ => 1 / R ^ (1 / 10 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  change Tendsto (fun R : ℝ => 20 * primeOrderedMertensConstant / log R +
    1 / R ^ (1 / 10 : ℝ)) atTop (𝓝 0)
  simpa only [add_zero] using hl.add ha

theorem primeOrdered_reciprocal_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ A B : ℝ,
      1 / 10 ≤ A → A ≤ B → B ≤ 1 / 2 →
      |(∑ p ∈ primesIcc (R ^ A) (R ^ B), 1 / (p : ℝ)) -
        ∫ t in A..B, 1 / t| < ε := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually
      (eventually_ge_atTop primeOrderedMertensStart),
    primeOrderedDiscrepancy_tendsto.eventually (gt_mem_nhds hε)] with R hR hs he
  intro A B hA hAB hB
  exact (primeOrdered_reciprocal_Icc_uniform_bound hR hs hA hAB hB).trans_lt he

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeOrderedQuadratureWeighted

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

noncomputable def primeOrderedSum (R A B : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ primesIoc (R ^ A) (R ^ B), f (log p / log R) / p

theorem primeOrdered_coordinate_mem {R A B : ℝ} (hR : 1 < R)
    {p : ℕ} (hp : p ∈ primesIoc (R ^ A) (R ^ B)) :
    log p / log R ∈ Ioc A B := by
  have hR0 : 0 < R := by linarith
  have h := (mem_primesIoc (rpow_nonneg hR0.le _) ).mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast h.1.pos
  have hl := log_lt_log (rpow_pos_of_pos hR0 _) h.2.1
  have hu := log_le_log hp0 h.2.2
  rw [log_rpow hR0] at hl hu
  exact ⟨(lt_div_iff₀ (log_pos hR)).2 hl,
    (div_le_iff₀ (log_pos hR)).2 hu⟩

theorem primeOrderedSum_add {R A B C : ℝ} (hR : 1 < R)
    (hAB : A ≤ B) (hBC : B ≤ C) (f : ℝ → ℝ) :
    primeOrderedSum R A C f =
      primeOrderedSum R A B f + primeOrderedSum R B C f := by
  have hR0 : 0 < R := by linarith
  have hpowAB := rpow_le_rpow_of_exponent_le hR.le hAB
  have hpowBC := rpow_le_rpow_of_exponent_le hR.le hBC
  have hs : primesIoc (R ^ A) (R ^ C) =
      primesIoc (R ^ A) (R ^ B) ∪ primesIoc (R ^ B) (R ^ C) := by
    ext p
    simp only [Finset.mem_union, mem_primesIoc (rpow_nonneg hR0.le _)]
    constructor
    · intro hp
      by_cases h : (p : ℝ) ≤ R ^ B
      · exact Or.inl ⟨hp.1, hp.2.1, h⟩
      · exact Or.inr ⟨hp.1, lt_of_not_ge h, hp.2.2⟩
    · rintro (hp | hp)
      · exact ⟨hp.1, hp.2.1, hp.2.2.trans hpowBC⟩
      · exact ⟨hp.1, hpowAB.trans_lt hp.2.1, hp.2.2⟩
  have hd : Disjoint (primesIoc (R ^ A) (R ^ B)) (primesIoc (R ^ B) (R ^ C)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' := (mem_primesIoc (rpow_nonneg hR0.le _)).mp hp
    have hq' := (mem_primesIoc (rpow_nonneg hR0.le _)).mp hq
    exact (not_lt_of_ge hp'.2.2) hq'.2.1
  simp only [primeOrderedSum, hs, Finset.sum_union hd]

theorem primeOrderedSum_self {R : ℝ} (hR : 1 < R) (A : ℝ) (f : ℝ → ℝ) :
    primeOrderedSum R A A f = 0 := by
  unfold primeOrderedSum
  apply sum_eq_zero
  intro p hp
  have hp' := (mem_primesIoc (rpow_nonneg (by linarith : 0 ≤ R) A)).mp hp
  exact False.elim (lt_irrefl _ (hp'.2.1.trans_le hp'.2.2))

private theorem wu571_weighted_integrable {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (1 / 10 : ℝ) (1 / 2)))
    {A B : ℝ} (hA : 1 / 10 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1 / 2) :
    IntervalIntegrable (fun t => f t / t) volume A B := by
  have hs : uIcc A B ⊆ Icc (1 / 10 : ℝ) (1 / 2) := by
    rw [uIcc_of_le hAB]
    exact Icc_subset_Icc hA hB
  exact ((hf.mono hs).div continuousOn_id
    (fun t ht => ne_of_gt (by change 0 < t; have := (hs ht).1; linarith))).intervalIntegrable

theorem primeOrdered_weighted_cell {R A B M K : ℝ} {f : ℝ → ℝ}
    (hR : 1 < R) (hstart : primeOrderedMertensStart ≤ R ^ (1 / 10 : ℝ))
    (hA : 1 / 10 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1 / 2)
    (hf : ContinuousOn f (Icc (1 / 10 : ℝ) (1 / 2)))
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |f t| ≤ M)
    (hlip : ∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ y ∈ Icc (1 / 10 : ℝ) (1 / 2), |f x - f y| ≤ K * |x - y|) :
    |primeOrderedSum R A B f - ∫ t in A..B, f t / t| ≤
      K * (B - A) *
        ((∑ p ∈ primesIoc (R ^ A) (R ^ B), 1 / (p : ℝ)) +
          ∫ t in A..B, 1 / t) + M * primeOrderedDiscrepancy R := by
  have hAmem : A ∈ Icc (1 / 10 : ℝ) (1 / 2) := ⟨hA, hAB.trans hB⟩
  have hsub : Icc A B ⊆ Icc (1 / 10 : ℝ) (1 / 2) := Icc_subset_Icc hA hB
  have hv (t : ℝ) (ht : t ∈ Icc A B) : |f t - f A| ≤ K * (B - A) := by
    have h := hlip t (hsub ht) A hAmem
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK)
  let P := ∑ p ∈ primesIoc (R ^ A) (R ^ B), 1 / (p : ℝ)
  let I := ∫ t in A..B, 1 / t
  have hP0 : 0 ≤ P := sum_nonneg (fun p _ => by positivity)
  have hI0 : 0 ≤ I := (primeOrdered_exponent_density_bounds hA hAB hB).1
  have hp : |primeOrderedSum R A B f - f A * P| ≤ K * (B - A) * P := by
    dsimp [primeOrderedSum, P]
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p hp
    have ht := primeOrdered_coordinate_mem hR hp
    have he : f (log p / log R) / p - f A * (1 / (p : ℝ)) =
        (f (log p / log R) - f A) / p := by ring
    rw [he, abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    simpa only [div_eq_mul_inv, one_mul] using
      div_le_div_of_nonneg_right (hv _ ⟨ht.1.le, ht.2⟩) (Nat.cast_nonneg p)
  have hi : |(∫ t in A..B, f t / t) - f A * I| ≤ K * (B - A) * I := by
    have hj : IntervalIntegrable (fun t : ℝ => 1 / t) volume A B :=
      wu571_weighted_integrable continuousOn_const hA hAB hB
    dsimp [I]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (wu571_weighted_integrable hf hA hAB hB) (hj.const_mul (f A)),
      ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hAB
    · apply Eventually.of_forall
      intro t ht
      rw [Real.norm_eq_abs, show f t / t - f A * (1 / t) = (f t - f A) / t by ring,
        abs_div, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)]
      simpa only [div_eq_mul_inv, one_mul] using
        div_le_div_of_nonneg_right (hv t ⟨ht.1.le, ht.2⟩)
          (by linarith [ht.1] : 0 ≤ t)
    · exact hj.const_mul _
  have he : |f A * P - f A * I| ≤ M * primeOrderedDiscrepancy R := by
    rw [← mul_sub, abs_mul]
    apply mul_le_mul (hbound A hAmem) _ (abs_nonneg _) hM
    have h := primeOrdered_reciprocal_Ioc_uniform_bound hR hstart hA hAB hB
    exact h.trans (by
      unfold primeOrderedDiscrepancy
      have : 0 ≤ 1 / R ^ (1 / 10 : ℝ) := by positivity
      linarith)
  have hh := abs_sub_le (primeOrderedSum R A B f) (f A * P) (∫ t in A..B, f t / t)
  have hh' := abs_sub_le (f A * P) (f A * I) (∫ t in A..B, f t / t)
  rw [abs_sub_comm (f A * I)] at hh'
  dsimp [P, I] at hp hi he hh hh' ⊢
  nlinarith only [hp, hi, he, hh, hh']

private theorem wu571_additive_partition_sum (J : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ)
    (hzero : J (x 0) (x 0) = 0)
    (hadd : ∀ i < n, J (x 0) (x (i + 1)) = J (x 0) (x i) + J (x i) (x (i + 1))) :
    ∑ i ∈ range n, J (x i) (x (i + 1)) = J (x 0) (x n) := by
  induction n with
  | zero => simpa using hzero.symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => hadd i (by omega)), hadd n (by omega)]

theorem primeOrdered_weighted_partition_bound {R A B M K : ℝ} {f : ℝ → ℝ}
    (n : ℕ) (hn : 0 < n)
    (hR : 1 < R) (hstart : primeOrderedMertensStart ≤ R ^ (1 / 10 : ℝ))
    (hD : primeOrderedDiscrepancy R ≤ 1)
    (hA : 1 / 10 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1 / 2)
    (hf : ContinuousOn f (Icc (1 / 10 : ℝ) (1 / 2)))
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |f t| ≤ M)
    (hlip : ∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ y ∈ Icc (1 / 10 : ℝ) (1 / 2), |f x - f y| ≤ K * |x - y|) :
    |primeOrderedSum R A B f - ∫ t in A..B, f t / t| ≤
      9 * K / n + n * M * primeOrderedDiscrepancy R := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let x : ℕ → ℝ := fun i => A + (B - A) * i / n
  have hx0 : x 0 = A := by simp [x]
  have hxn : x n = B := by dsimp [x]; field_simp; ring
  have hmono : Monotone x := by
    intro i j hij
    dsimp [x]
    gcongr
  have hxmin (i : ℕ) : A ≤ x i := hx0 ▸ hmono (Nat.zero_le i)
  have hxmax (i : ℕ) (hi : i ≤ n) : x i ≤ B := hxn ▸ hmono hi
  have hxstep (i : ℕ) : x (i + 1) - x i = (B - A) / n := by
    dsimp [x]
    push_cast
    ring
  have hsumP (g : ℝ → ℝ) :
      ∑ i ∈ range n, primeOrderedSum R (x i) (x (i + 1)) g =
        primeOrderedSum R A B g := by
    have h := wu571_additive_partition_sum (fun a b => primeOrderedSum R a b g) x n
      (primeOrderedSum_self hR _ _)
      (fun i _ => primeOrderedSum_add hR (hmono (Nat.zero_le i)) (hmono (by omega)) g)
    simpa only [hx0, hxn] using h
  have hsumI (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (1 / 10 : ℝ) (1 / 2))) :
      ∑ i ∈ range n, (∫ t in x i..x (i + 1), g t / t) =
        ∫ t in A..B, g t / t := by
    have h := wu571_additive_partition_sum (fun a b => ∫ t in a..b, g t / t) x n
      (intervalIntegral.integral_same)
      (fun i hi => (intervalIntegral.integral_add_adjacent_intervals
        (wu571_weighted_integrable hg (hx0 ▸ hA) (hmono (Nat.zero_le i))
          ((hxmax i (by omega)).trans hB))
        (wu571_weighted_integrable hg (hA.trans (hxmin i)) (hmono (by omega))
          ((hxmax (i + 1) (by omega)).trans hB))).symm)
    simpa only [hx0, hxn] using h
  have hcell (i : ℕ) (hi : i ∈ range n) :=
    primeOrdered_weighted_cell hR hstart (hA.trans (hxmin i)) (hmono (by omega))
      ((hxmax (i + 1) (by have := mem_range.mp hi; omega)).trans hB)
      hf hM hK hbound hlip
  have hsum :
      |primeOrderedSum R A B f - ∫ t in A..B, f t / t| ≤
      K * ((B - A) / n) *
        (primeOrderedSum R A B (fun _ => 1) + ∫ t in A..B, 1 / t) +
        n * M * primeOrderedDiscrepancy R := by
    rw [← hsumP f, ← hsumI f hf, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ range n, (K * ((B - A) / n) *
          (primeOrderedSum R (x i) (x (i + 1)) (fun _ => 1) +
            ∫ t in x i..x (i + 1), 1 / t) + M * primeOrderedDiscrepancy R) := by
        apply sum_le_sum
        intro i hi
        simpa only [hxstep, primeOrderedSum] using hcell i hi
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_add_distrib,
          hsumP (fun _ => 1), hsumI (fun _ => 1) continuousOn_const]
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring
  have hI := primeOrdered_exponent_density_bounds hA hAB hB
  have hP := primeOrdered_reciprocal_Ioc_uniform_bound hR hstart hA hAB hB
  have hP' : primeOrderedSum R A B (fun _ => 1) ≤ 5 := by
    have hh := (le_abs_self _).trans hP
    have htail : 0 ≤ 1 / R ^ (1 / 10 : ℝ) := by positivity
    unfold primeOrderedDiscrepancy at hD
    dsimp [primeOrderedSum]
    linarith
  have hprod := mul_le_mul_of_nonneg_left
    (show primeOrderedSum R A B (fun _ => 1) + (∫ t in A..B, 1 / t) ≤ 9 by linarith)
    (show 0 ≤ K * ((B - A) / n) by positivity)
  have hwidth : (B - A) / (n : ℝ) ≤ 1 / n :=
    div_le_div_of_nonneg_right (by linarith) hnR.le
  have hprod' := mul_le_mul_of_nonneg_left hwidth (show 0 ≤ 9 * K by positivity)
  have hprod'' : K * ((B - A) / n) * 9 ≤ 9 * K / n := by
    convert! hprod' using 1 <;> ring
  linarith only [hsum, hprod, hprod'']

noncomputable def primeOrderedClosedSum (R A B : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ primesIcc (R ^ A) (R ^ B), f (log p / log R) / p

theorem primeOrdered_closed_atom_bound {R A B M : ℝ} {f : ℝ → ℝ}
    (hR : 1 < R) (hA : 1 / 10 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1 / 2)
    (hM : 0 ≤ M) (hbound : ∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |f t| ≤ M) :
    |primeOrderedClosedSum R A B f - primeOrderedSum R A B f| ≤
      M / R ^ (1 / 10 : ℝ) := by
  have hR0 : 0 < R := by linarith
  have hlR : log R ≠ 0 := (log_pos hR).ne'
  unfold primeOrderedClosedSum primeOrderedSum
  rw [sum_primesIcc_eq_sum_primesIoc_add (rpow_nonneg hR0.le _)
    (fun t : ℝ => f (log t / log R) / t), add_sub_cancel_left]
  split_ifs
  · rw [log_rpow hR0, mul_div_cancel_right₀ _ hlR, abs_div,
      abs_of_pos (rpow_pos_of_pos hR0 A)]
    exact (div_le_div_of_nonneg_right (hbound A ⟨hA, hAB.trans hB⟩)
      (rpow_nonneg hR0.le A)).trans
      (div_le_div_of_nonneg_left hM (rpow_pos_of_pos hR0 _)
        (rpow_le_rpow_of_exponent_le hR.le hA))
  · simp only [abs_zero]
    positivity

theorem primeOrdered_weighted_closed_partition_bound {R A B M K : ℝ} {f : ℝ → ℝ}
    (n : ℕ) (hn : 0 < n)
    (hR : 1 < R) (hstart : primeOrderedMertensStart ≤ R ^ (1 / 10 : ℝ))
    (hD : primeOrderedDiscrepancy R ≤ 1)
    (hA : 1 / 10 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1 / 2)
    (hf : ContinuousOn f (Icc (1 / 10 : ℝ) (1 / 2)))
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |f t| ≤ M)
    (hlip : ∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ y ∈ Icc (1 / 10 : ℝ) (1 / 2), |f x - f y| ≤ K * |x - y|) :
    |primeOrderedClosedSum R A B f - ∫ t in A..B, f t / t| ≤
      9 * K / n + (n + 1) * M * primeOrderedDiscrepancy R := by
  have hp := primeOrdered_weighted_partition_bound n hn hR hstart hD hA hAB hB
    hf hM hK hbound hlip
  have ha := primeOrdered_closed_atom_bound hR hA hAB hB hM hbound
  have hb : M / R ^ (1 / 10 : ℝ) ≤ M * primeOrderedDiscrepancy R := by
    have hl : 0 ≤ 20 * primeOrderedMertensConstant / log R := by
      have := log_pos hR
      have := primeOrderedMertensConstant_pos
      positivity
    have hh : 1 / R ^ (1 / 10 : ℝ) ≤ primeOrderedDiscrepancy R := by
      unfold primeOrderedDiscrepancy
      linarith
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hh hM
  have hh := abs_sub_le (primeOrderedClosedSum R A B f) (primeOrderedSum R A B f)
    (∫ t in A..B, f t / t)
  nlinarith only [hp, ha, hb, hh]

theorem primeOrdered_weighted_uniform (M K ε : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (f : ℝ → ℝ) (A B : ℝ),
      ContinuousOn f (Icc (1 / 10 : ℝ) (1 / 2)) →
      (∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |f t| ≤ M) →
      (∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2),
        ∀ y ∈ Icc (1 / 10 : ℝ) (1 / 2), |f x - f y| ≤ K * |x - y|) →
      1 / 10 ≤ A → A ≤ B → B ≤ 1 / 2 →
      |primeOrderedClosedSum R A B f - ∫ t in A..B, f t / t| < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (18 * K / ε))
  have hn0 : 0 < n := by
    have : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
    exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnerr : 9 * K / n < ε / 2 := by
    have hn' := (le_max_right _ _).trans_lt hn
    have hh := (div_lt_iff₀ hε).mp hn'
    apply (div_lt_iff₀ hnR).2
    nlinarith
  have hlim : Tendsto (fun R : ℝ => 9 * K / n +
      ((n : ℝ) + 1) * M * primeOrderedDiscrepancy R) atTop (𝓝 (9 * K / n)) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (primeOrderedDiscrepancy_tendsto.const_mul (((n : ℝ) + 1) * M))
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually
      (eventually_ge_atTop primeOrderedMertensStart),
    primeOrderedDiscrepancy_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hlim.eventually (gt_mem_nhds (hnerr.trans (half_lt_self hε)))] with R hR hs hD herr
  intro f A B hf hb hl hA hAB hB
  exact (primeOrdered_weighted_closed_partition_bound n hn0 hR hs hD.le hA hAB hB
    hf hM hK hb hl).trans_lt herr

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeOrderedQuadratureIntegral

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

theorem primeOrdered_continuous_of_lipschitz {f : ℝ → ℝ} {K : ℝ}
    (h : ∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ y ∈ Icc (1 / 10 : ℝ) (1 / 2), |f x - f y| ≤ K * |x - y|) :
    ContinuousOn f (Icc (1 / 10 : ℝ) (1 / 2)) :=
  (LipschitzOnWith.of_dist_le' (by simpa only [Real.dist_eq] using h)).continuousOn

private theorem wu572_segment_subset {a b : ℝ}
    (ha : a ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hb : b ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    uIcc a b ⊆ Icc (1 / 10 : ℝ) (1 / 2) := by
  intro t ht
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at ht
    exact ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  · rw [uIcc_of_ge hab] at ht
    exact ⟨hb.1.trans ht.1, ht.2.trans ha.2⟩

theorem primeOrdered_integrable {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (1 / 10 : ℝ) (1 / 2)))
    {a b : ℝ} (ha : a ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hb : b ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    IntervalIntegrable (fun t => f t / t) volume a b :=
  ((hf.mono (wu572_segment_subset ha hb)).div continuousOn_id
    (fun t ht => ne_of_gt (by
      change 0 < t
      have := (wu572_segment_subset ha hb ht).1
      linarith))).intervalIntegrable

theorem primeOrdered_integral_norm_le {f : ℝ → ℝ} {M a b : ℝ}
    (ha : a ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hb : b ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hbound : ∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |f t| ≤ M) :
    |∫ t in a..b, f t / t| ≤ 10 * M * |b - a| := by
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have ht' := wu572_segment_subset ha hb (uIoc_subset_uIcc ht)
  have ht0 : 0 < t := by linarith [ht'.1]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
  apply (div_le_div_of_nonneg_right (hbound t ht') ht0.le).trans
  apply (div_le_iff₀ ht0).2
  have hM := (abs_nonneg _).trans (hbound t ht')
  nlinarith [ht'.1]

theorem primeOrdered_integral_norm_le_four {f : ℝ → ℝ} {M a b : ℝ}
    (ha : a ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hb : b ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |f t| ≤ M) :
    |∫ t in a..b, f t / t| ≤ 4 * M := by
  have h := primeOrdered_integral_norm_le ha hb hbound
  have hd : |b - a| ≤ 2 / 5 := by
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 10 * M by positivity)]

theorem primeOrdered_integral_sub_bound {f g : ℝ → ℝ} {η a b : ℝ}
    (hf : ContinuousOn f (Icc (1 / 10 : ℝ) (1 / 2)))
    (hg : ContinuousOn g (Icc (1 / 10 : ℝ) (1 / 2)))
    (ha : a ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hb : b ∈ Icc (1 / 10 : ℝ) (1 / 2)) (hη : 0 ≤ η)
    (hd : ∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |f t - g t| ≤ η) :
    |(∫ t in a..b, f t / t) - ∫ t in a..b, g t / t| ≤ 4 * η := by
  rw [← intervalIntegral.integral_sub (primeOrdered_integrable hf ha hb)
    (primeOrdered_integrable hg ha hb)]
  have h := primeOrdered_integral_norm_le_four ha hb hη hd
  simpa only [sub_div] using h

theorem primeOrdered_moving_integral_lipschitz
    {H : ℝ → ℝ → ℝ} {B M K : ℝ}
    (hB : B ∈ Icc (1 / 10 : ℝ) (1 / 2)) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hc : ∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ContinuousOn (H x) (Icc (1 / 10 : ℝ) (1 / 2)))
    (hb : ∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |H x t| ≤ M)
    (hl : ∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ y ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |H x t - H y t| ≤ K * |x - y|) :
    (∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2), |∫ t in x..B, H x t / t| ≤ 4 * M) ∧
    (∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ y ∈ Icc (1 / 10 : ℝ) (1 / 2),
      |(∫ t in x..B, H x t / t) - ∫ t in y..B, H y t / t| ≤
        (4 * K + 10 * M) * |x - y|) := by
  constructor
  · intro x hx
    exact primeOrdered_integral_norm_le_four hx hB hM (hb x hx)
  · intro x hx y hy
    have h₁ := primeOrdered_integral_sub_bound (hc x hx) (hc y hy) hx hB
      (mul_nonneg hK (abs_nonneg _)) (hl x hx y hy)
    have h₂ := primeOrdered_integral_norm_le hx hy (hb y hy)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (primeOrdered_integrable (hc y hy) hx hy)
      (primeOrdered_integrable (hc y hy) hy hB)
    have he : (∫ t in x..B, H y t / t) - (∫ t in y..B, H y t / t) =
        ∫ t in x..y, H y t / t := by linarith only [hadd]
    have h₃ := abs_sub_le (∫ t in x..B, H x t / t)
      (∫ t in x..B, H y t / t) (∫ t in y..B, H y t / t)
    rw [he] at h₃
    rw [abs_sub_comm y x] at h₂
    nlinarith only [h₁, h₂, h₃]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeOrderedQuadratureTriple

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

structure PrimeOrderedWeight (M K : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop where
  bound : ∀ a ∈ Icc (1 / 10 : ℝ) (1 / 2), ∀ b ∈ Icc (1 / 10 : ℝ) (1 / 2),
    ∀ c ∈ Icc (1 / 10 : ℝ) (1 / 2), |f a b c| ≤ M
  first : ∀ a ∈ Icc (1 / 10 : ℝ) (1 / 2), ∀ a' ∈ Icc (1 / 10 : ℝ) (1 / 2),
    ∀ b ∈ Icc (1 / 10 : ℝ) (1 / 2), ∀ c ∈ Icc (1 / 10 : ℝ) (1 / 2),
    |f a b c - f a' b c| ≤ K * |a - a'|
  second : ∀ a ∈ Icc (1 / 10 : ℝ) (1 / 2), ∀ b ∈ Icc (1 / 10 : ℝ) (1 / 2),
    ∀ b' ∈ Icc (1 / 10 : ℝ) (1 / 2), ∀ c ∈ Icc (1 / 10 : ℝ) (1 / 2),
    |f a b c - f a b' c| ≤ K * |b - b'|
  third : ∀ a ∈ Icc (1 / 10 : ℝ) (1 / 2), ∀ b ∈ Icc (1 / 10 : ℝ) (1 / 2),
    ∀ c ∈ Icc (1 / 10 : ℝ) (1 / 2), ∀ c' ∈ Icc (1 / 10 : ℝ) (1 / 2),
    |f a b c - f a b c'| ≤ K * |c - c'|

noncomputable def primeOrderedInnerIntegral (B : ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (a b : ℝ) : ℝ := ∫ c in b..B, f a b c / c

noncomputable def primeOrderedMiddleIntegral (B : ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (a : ℝ) : ℝ := ∫ b in a..B, primeOrderedInnerIntegral B f a b / b

noncomputable def primeOrderedTripleIntegral (A B : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ a in A..B, primeOrderedMiddleIntegral B f a / a

theorem primeOrdered_inner_regular {f : ℝ → ℝ → ℝ → ℝ} {B M K : ℝ}
    (hw : PrimeOrderedWeight M K f) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hB : B ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    (∀ a ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ b ∈ Icc (1 / 10 : ℝ) (1 / 2), |primeOrderedInnerIntegral B f a b| ≤ 4 * M) ∧
    (∀ a ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ a' ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ b ∈ Icc (1 / 10 : ℝ) (1 / 2),
      |primeOrderedInnerIntegral B f a b - primeOrderedInnerIntegral B f a' b| ≤
        4 * K * |a - a'|) ∧
    (∀ a ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ b ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ b' ∈ Icc (1 / 10 : ℝ) (1 / 2),
      |primeOrderedInnerIntegral B f a b - primeOrderedInnerIntegral B f a b'| ≤
        (4 * K + 10 * M) * |b - b'|) := by
  have hc (a : ℝ) (ha : a ∈ Icc (1 / 10 : ℝ) (1 / 2))
      (b : ℝ) (hb : b ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
      ContinuousOn (f a b) (Icc (1 / 10 : ℝ) (1 / 2)) :=
    primeOrdered_continuous_of_lipschitz (hw.third a ha b hb)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb
    exact primeOrdered_integral_norm_le_four hb hB hM (hw.bound a ha b hb)
  · intro a ha a' ha' b hb
    have h := primeOrdered_integral_sub_bound (hc a ha b hb) (hc a' ha' b hb)
      hb hB (mul_nonneg hK (abs_nonneg _)) (hw.first a ha a' ha' b hb)
    dsimp [primeOrderedInnerIntegral]
    linarith only [h]
  · intro a ha
    exact (primeOrdered_moving_integral_lipschitz hB hM hK
      (hc a ha) (hw.bound a ha) (hw.second a ha)).2

theorem primeOrdered_middle_regular {f : ℝ → ℝ → ℝ → ℝ} {B M K : ℝ}
    (hw : PrimeOrderedWeight M K f) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hB : B ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    (∀ a ∈ Icc (1 / 10 : ℝ) (1 / 2),
      |primeOrderedMiddleIntegral B f a| ≤ 16 * M) ∧
    (∀ a ∈ Icc (1 / 10 : ℝ) (1 / 2),
      ∀ a' ∈ Icc (1 / 10 : ℝ) (1 / 2),
      |primeOrderedMiddleIntegral B f a - primeOrderedMiddleIntegral B f a'| ≤
        (16 * K + 40 * M) * |a - a'|) := by
  obtain ⟨hb, hl₁, hl₂⟩ := primeOrdered_inner_regular hw hM hK hB
  have h := primeOrdered_moving_integral_lipschitz hB
    (show 0 ≤ 4 * M by positivity) (show 0 ≤ 4 * K by positivity)
    (fun a ha => primeOrdered_continuous_of_lipschitz (hl₂ a ha)) hb hl₁
  simpa only [primeOrderedMiddleIntegral, show 4 * (4 * M) = 16 * M by ring,
    show 4 * (4 * K) + 10 * (4 * M) = 16 * K + 40 * M by ring] using h

private theorem wu574_closed_coordinate_mem {R A B : ℝ} (hR : 1 < R)
    {p : ℕ} (hp : p ∈ primesIcc (R ^ A) (R ^ B)) :
    log p / log R ∈ Icc A B := by
  have hR0 : 0 < R := by linarith
  have h := (mem_primesIcc (rpow_nonneg hR0.le _)).mp hp
  have hl := log_le_log (rpow_pos_of_pos hR0 _) h.2.1
  have hu := log_le_log (by exact_mod_cast h.1.pos : (0 : ℝ) < p) h.2.2
  rw [log_rpow hR0] at hl hu
  exact ⟨(le_div_iff₀ (log_pos hR)).2 hl, (div_le_iff₀ (log_pos hR)).2 hu⟩

private theorem wu574_sum_difference {s : Finset ℕ} {u v : ℕ → ℝ} {η : ℝ}
    (h : ∀ p ∈ s, |u p - v p| ≤ η) :
    |(∑ p ∈ s, u p / p) - ∑ p ∈ s, v p / p| ≤
      η * ∑ p ∈ s, 1 / (p : ℝ) := by
  rw [← sum_sub_distrib, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p hp
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  simpa only [mul_one_div] using div_le_div_of_nonneg_right (h p hp) (Nat.cast_nonneg p)

private theorem wu574_prime_mass_le_five {R A B : ℝ}
    (hR : 1 < R) (hs : primeOrderedMertensStart ≤ R ^ (1 / 10 : ℝ))
    (hD : primeOrderedDiscrepancy R ≤ 1)
    (hA : 1 / 10 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1 / 2) :
    (∑ p ∈ primesIcc (R ^ A) (R ^ B), 1 / (p : ℝ)) ≤ 5 ∧
    (∑ p ∈ primesIoc (R ^ A) (R ^ B), 1 / (p : ℝ)) ≤ 5 := by
  have h := (le_abs_self _).trans (primeOrdered_reciprocal_Icc_uniform_bound hR hs hA hAB hB)
  have hi := (primeOrdered_exponent_density_bounds hA hAB hB).2
  have hclosed : (∑ p ∈ primesIcc (R ^ A) (R ^ B), 1 / (p : ℝ)) ≤ 5 := by linarith
  refine ⟨hclosed, (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)).trans hclosed⟩
  intro p hp
  have hR0 : 0 ≤ R := by linarith
  rw [mem_primesIcc (rpow_nonneg hR0 _)]
  have hp' := (mem_primesIoc (rpow_nonneg hR0 _)).mp hp
  exact ⟨hp'.1, hp'.2.1.le, hp'.2.2⟩

private theorem wu574_one_dimensional_both (M K ε : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (f : ℝ → ℝ) (A B : ℝ),
      ContinuousOn f (Icc (1 / 10 : ℝ) (1 / 2)) →
      (∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |f t| ≤ M) →
      (∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2), ∀ y ∈ Icc (1 / 10 : ℝ) (1 / 2),
        |f x - f y| ≤ K * |x - y|) →
      1 / 10 ≤ A → A ≤ B → B ≤ 1 / 2 →
      |primeOrderedClosedSum R A B f - ∫ t in A..B, f t / t| ≤ ε ∧
      |primeOrderedSum R A B f - ∫ t in A..B, f t / t| ≤ ε := by
  have hlim : Tendsto (fun R : ℝ => M / R ^ (1 / 10 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  filter_upwards [primeOrdered_weighted_uniform M K (ε / 2) hM hK (half_pos hε),
    eventually_gt_atTop 1, hlim.eventually (gt_mem_nhds (half_pos hε))] with R h hR ha
  intro f A B hf hb hl hA hAB hB
  have hc := h f A B hf hb hl hA hAB hB
  have hatom := primeOrdered_closed_atom_bound hR hA hAB hB hM hb
  have hh := abs_sub_le (primeOrderedSum R A B f) (primeOrderedClosedSum R A B f)
    (∫ t in A..B, f t / t)
  rw [abs_sub_comm (primeOrderedSum R A B f) (primeOrderedClosedSum R A B f)] at hh
  constructor <;> linarith

noncomputable def primeOrderedNestedSum (R A B : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  primeOrderedClosedSum R A B (fun a =>
    primeOrderedSum R a B (fun b => primeOrderedSum R b B (f a b)))

theorem primeOrdered_nested_uniform (M K ε : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (f : ℝ → ℝ → ℝ → ℝ),
      PrimeOrderedWeight M K f → ∀ A B : ℝ,
      1 / 10 ≤ A → A ≤ B → B ≤ 1 / 2 →
      |primeOrderedNestedSum R A B f - primeOrderedTripleIntegral A B f| < ε := by
  let η := ε / 32
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually
      (eventually_ge_atTop primeOrderedMertensStart),
    primeOrderedDiscrepancy_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    wu574_one_dimensional_both M K η hM hK hη,
    wu574_one_dimensional_both (4 * M) (4 * K + 10 * M) η (by positivity) (by positivity) hη,
    wu574_one_dimensional_both (16 * M) (16 * K + 40 * M) η (by positivity) (by positivity) hη]
    with R hR hs hD h₁ h₂ h₃
  intro f hw A B hA hAB hB
  have hBm : B ∈ Icc (1 / 10 : ℝ) (1 / 2) := ⟨hA.trans hAB, hB⟩
  obtain ⟨hib, hil₁, hil₂⟩ := primeOrdered_inner_regular hw hM hK hBm
  obtain ⟨hmb, hml⟩ := primeOrdered_middle_regular hw hM hK hBm
  have hc₃ (a : ℝ) (ha : a ∈ Icc (1 / 10 : ℝ) (1 / 2))
      (b : ℝ) (hb : b ∈ Icc (1 / 10 : ℝ) (1 / 2)) :=
    primeOrdered_continuous_of_lipschitz (hw.third a ha b hb)
  have hinner (a : ℝ) (ha : a ∈ Icc (1 / 10 : ℝ) (1 / 2))
      (b : ℝ) (hb : b ∈ Icc (1 / 10 : ℝ) B) :
      |primeOrderedSum R b B (f a b) - primeOrderedInnerIntegral B f a b| ≤ η :=
    (h₁ (f a b) b B (hc₃ a ha b ⟨hb.1, hb.2.trans hB⟩)
      (hw.bound a ha b ⟨hb.1, hb.2.trans hB⟩)
      (hw.third a ha b ⟨hb.1, hb.2.trans hB⟩) hb.1 hb.2 hB).2
  have hmiddle (a : ℝ) (ha : a ∈ Icc (1 / 10 : ℝ) B) :
      |primeOrderedSum R a B (fun b => primeOrderedSum R b B (f a b)) -
        primeOrderedMiddleIntegral B f a| ≤ 6 * η := by
    have ham : a ∈ Icc (1 / 10 : ℝ) (1 / 2) := ⟨ha.1, ha.2.trans hB⟩
    have hreplace :
        |primeOrderedSum R a B (fun b => primeOrderedSum R b B (f a b)) -
          primeOrderedSum R a B (primeOrderedInnerIntegral B f a)| ≤ 5 * η := by
      refine (wu574_sum_difference (η := η) ?_).trans ?_
      · intro p hp
        have hpc := primeOrdered_coordinate_mem hR hp
        exact hinner a ham _ ⟨ha.1.trans hpc.1.le, hpc.2⟩
      · have hm := (wu574_prime_mass_le_five hR hs hD.le ha.1 ha.2 hB).2
        nlinarith [mul_le_mul_of_nonneg_left hm hη.le]
    have hquad := (h₂ (primeOrderedInnerIntegral B f a) a B
      (primeOrdered_continuous_of_lipschitz (hil₂ a ham)) (hib a ham) (hil₂ a ham)
      ha.1 ha.2 hB).2
    change |primeOrderedSum R a B (primeOrderedInnerIntegral B f a) -
      primeOrderedMiddleIntegral B f a| ≤ η at hquad
    have hh := abs_sub_le
      (primeOrderedSum R a B (fun b => primeOrderedSum R b B (f a b)))
      (primeOrderedSum R a B (primeOrderedInnerIntegral B f a))
      (primeOrderedMiddleIntegral B f a)
    linarith only [hreplace, hquad, hh]
  have houter :
      |primeOrderedNestedSum R A B f -
        primeOrderedClosedSum R A B (primeOrderedMiddleIntegral B f)| ≤ 30 * η := by
    dsimp only [primeOrderedNestedSum, primeOrderedClosedSum]
    refine (wu574_sum_difference (η := 6 * η) ?_).trans ?_
    · intro p hp
      have hpc := wu574_closed_coordinate_mem hR hp
      exact hmiddle _ ⟨hA.trans hpc.1, hpc.2⟩
    · have hm := (wu574_prime_mass_le_five hR hs hD.le hA hAB hB).1
      nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 6 * η by positivity)]
  have hquad := (h₃ (primeOrderedMiddleIntegral B f) A B
    (primeOrdered_continuous_of_lipschitz hml) hmb hml hA hAB hB).1
  have hh := abs_sub_le (primeOrderedNestedSum R A B f)
    (primeOrderedClosedSum R A B (primeOrderedMiddleIntegral B f))
    (primeOrderedTripleIntegral A B f)
  change |primeOrderedClosedSum R A B (primeOrderedMiddleIntegral B f) -
    primeOrderedTripleIntegral A B f| ≤ η at hquad
  dsimp [η] at houter hquad
  linarith

noncomputable def primeOrderedTripleSum (R A B : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∑ p₁ ∈ primesIcc (R ^ A) (R ^ B),
    ∑ p₂ ∈ primesIoc (p₁ : ℝ) (R ^ B),
      ∑ p₃ ∈ primesIoc (p₂ : ℝ) (R ^ B),
        f (log p₁ / log R) (log p₂ / log R) (log p₃ / log R) /
          ((p₁ : ℝ) * p₂ * p₃)

theorem primeOrdered_coordinate_rpow {R : ℝ} (hR : 1 < R)
    {p : ℕ} (hp : p.Prime) : R ^ (log p / log R) = (p : ℝ) := by
  rw [rpow_def_of_pos (by linarith : 0 < R)]
  have hlR : log R ≠ 0 := (log_pos hR).ne'
  rw [mul_div_cancel₀ _ hlR]
  exact exp_log (by exact_mod_cast hp.pos)

theorem primeOrderedTripleSum_eq_nested {R A B : ℝ} (hR : 1 < R)
    (f : ℝ → ℝ → ℝ → ℝ) :
    primeOrderedTripleSum R A B f = primeOrderedNestedSum R A B f := by
  unfold primeOrderedTripleSum primeOrderedNestedSum primeOrderedClosedSum
  apply sum_congr rfl
  intro p₁ hp₁
  dsimp only
  have hp₁' := ((mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ R) _)).mp hp₁).1
  rw [primeOrderedSum, primeOrdered_coordinate_rpow hR hp₁', Finset.sum_div]
  apply sum_congr rfl
  intro p₂ hp₂
  have hp₂' := ((mem_primesIoc (rpow_nonneg (by linarith : 0 ≤ R) _)).mp hp₂).1
  rw [primeOrderedSum, primeOrdered_coordinate_rpow hR hp₂', Finset.sum_div, Finset.sum_div]
  apply sum_congr rfl
  intro p₃ _
  ring

theorem primeOrderedTripleIntegral_eq (A B : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    primeOrderedTripleIntegral A B f =
      ∫ a in A..B, ∫ b in a..B, ∫ c in b..B, f a b c / (a * b * c) := by
  unfold primeOrderedTripleIntegral primeOrderedMiddleIntegral primeOrderedInnerIntegral
  apply intervalIntegral.integral_congr
  intro a _
  dsimp only
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro b _
  dsimp only
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro c _
  ring

theorem primeOrdered_triple_uniform (M K ε : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (f : ℝ → ℝ → ℝ → ℝ),
      PrimeOrderedWeight M K f → ∀ A B : ℝ,
      1 / 10 ≤ A → A ≤ B → B ≤ 1 / 2 →
      |primeOrderedTripleSum R A B f -
        ∫ a in A..B, ∫ b in a..B, ∫ c in b..B, f a b c / (a * b * c)| < ε := by
  filter_upwards [eventually_gt_atTop 1, primeOrdered_nested_uniform M K ε hM hK hε]
    with R hR h
  intro f hf A B hA hAB hB
  rw [primeOrderedTripleSum_eq_nested hR, ← primeOrderedTripleIntegral_eq]
  exact h f hf A B hA hAB hB

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPrimeSlab

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

theorem primeSlab_interval_mass {R A B : ℝ}
    (hR : 1 < R) (hs : primeOrderedMertensStart ≤ R ^ (1 / 10 : ℝ))
    (hA : 1 / 10 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1 / 2) :
    (∑ p ∈ primesIcc (R ^ A) (R ^ B), 1 / (p : ℝ)) ≤
      4 + primeOrderedDiscrepancy R := by
  have hd := (le_abs_self _).trans
    (primeOrdered_reciprocal_Icc_uniform_bound hR hs hA hAB hB)
  have hi := (primeOrdered_exponent_density_bounds hA hAB hB).2
  linarith

theorem primeSlab_density_width {A B : ℝ}
    (hA : 1 / 10 ≤ A) (hAB : A ≤ B) :
    (∫ t in A..B, 1 / t) ≤ 10 * (B - A) := by
  have ha : 0 < A := by linarith
  have hc : ContinuousOn (fun t : ℝ => 1 / t) (uIcc A B) :=
    continuousOn_const.div continuousOn_id
      (fun t ht => ne_of_gt (ha.trans_le ((uIcc_of_le hAB ▸ ht).1)))
  have h := intervalIntegral.integral_mono_on (μ := volume) hAB hc.intervalIntegrable
    (intervalIntegrable_const (c := (10 : ℝ)))
    (fun t ht => (div_le_iff₀ (ha.trans_le ht.1)).2 (by linarith [ht.1]))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

theorem primeSlab_coordinate_mem {R A B : ℝ} (hR : 1 < R)
    {p : ℕ} (hp : p ∈ primesIcc (R ^ A) (R ^ B)) :
    log p / log R ∈ Icc A B := by
  have hR0 : 0 < R := by linarith
  have h := (mem_primesIcc (rpow_nonneg hR0.le _)).mp hp
  have hl := log_le_log (rpow_pos_of_pos hR0 _) h.2.1
  have hu := log_le_log (by exact_mod_cast h.1.pos : (0 : ℝ) < p) h.2.2
  rw [log_rpow hR0] at hl hu
  exact ⟨(le_div_iff₀ (log_pos hR)).2 hl, (div_le_iff₀ (log_pos hR)).2 hu⟩

theorem primeSlab_one_coordinate {R c γ η : ℝ}
    (hR : 1 < R) (hs : primeOrderedMertensStart ≤ R ^ (1 / 10 : ℝ))
    (hc : 1 ≤ |c|) (hη : 0 ≤ η) :
    (∑ p ∈ (primesIcc (R ^ (1 / 10 : ℝ)) (R ^ (1 / 2 : ℝ))).filter
      (fun p : ℕ => |c * (log p / log R) - γ| ≤ η), 1 / (p : ℝ)) ≤
      20 * η + primeOrderedDiscrepancy R := by
  let S := (primesIcc (R ^ (1 / 10 : ℝ)) (R ^ (1 / 2 : ℝ))).filter
    (fun p : ℕ => |c * (log p / log R) - γ| ≤ η)
  change (∑ p ∈ S, 1 / (p : ℝ)) ≤ _
  by_cases hn : S.Nonempty
  · let a := S.min' hn
    let b := S.max' hn
    have ha := mem_filter.mp (S.min'_mem hn)
    have hb := mem_filter.mp (S.max'_mem hn)
    have hpa := (mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ R) _)).mp ha.1
    have hpb := (mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ R) _)).mp hb.1
    let A := log a / log R
    let B := log b / log R
    have hAc := primeSlab_coordinate_mem hR ha.1
    have hBc := primeSlab_coordinate_mem hR hb.1
    have hab : a ≤ b := S.min'_le _ (S.max'_mem hn)
    have hAB : A ≤ B := div_le_div_of_nonneg_right
      (log_le_log (by exact_mod_cast hpa.1.pos) (by exact_mod_cast hab)) (log_pos hR).le
    have hw : B - A ≤ 2 * η := by
      have hd := (abs_sub_le (c * B - γ) (0 : ℝ) (c * A - γ))
      simp only [sub_zero, zero_sub, abs_neg] at hd
      have he : c * B - γ - (c * A - γ) = c * (B - A) := by ring
      rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hAB)] at hd
      have hm := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hAB)
      dsimp [A, B, a, b] at hd hm ⊢
      linarith [ha.2, hb.2]
    have hsub : S ⊆ primesIcc (R ^ A) (R ^ B) := by
      rw [primeOrdered_coordinate_rpow hR hpa.1, primeOrdered_coordinate_rpow hR hpb.1]
      intro p hp
      rw [mem_primesIcc (Nat.cast_nonneg b)]
      refine ⟨((mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ R) _)).mp
        (mem_filter.mp hp).1).1, ?_, ?_⟩
      · exact_mod_cast S.min'_le p hp
      · exact_mod_cast S.le_max' p hp
    have hm := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity :
      ∀ p ∈ primesIcc (R ^ A) (R ^ B), p ∉ S → (0 : ℝ) ≤ 1 / p)
    have hd := (le_abs_self _).trans
      (primeOrdered_reciprocal_Icc_uniform_bound hR hs hAc.1 hAB hBc.2)
    have hi := primeSlab_density_width hAc.1 hAB
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, sum_empty]
    exact add_nonneg (mul_nonneg (by norm_num) hη) (primeOrderedDiscrepancy_nonneg hR)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqBuchstabUniformAbel

open Set MeasureTheory

open scoped BigOperators

namespace LiLiuPrereqBuchstab

theorem integral_eq_sub_of_hasDerivAt_off_one {a b c : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ≠ c → HasDerivAt f (g t) t)
    (hg : IntervalIntegrable g volume a b) :
    (∫ t in a..b, g t) = f b - f a := by
  by_cases hca : c ≤ a
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf
      (fun t ht => hd t ht (by linarith [ht.1])) hg
  by_cases hbc : b ≤ c
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf
      (fun t ht => hd t ht (by linarith [ht.2])) hg
  have hac : a ≤ c := (lt_of_not_ge hca).le
  have hcb : c ≤ b := (lt_of_not_ge hbc).le
  have hg' := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hg
  have hgac : IntervalIntegrable g volume a c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hac).2
      (hg'.mono_set (Icc_subset_Icc_right hcb))
  have hgcb : IntervalIntegrable g volume c b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcb).2
      (hg'.mono_set (Icc_subset_Icc_left hac))
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac
    (hf.mono (Icc_subset_Icc_right hcb))
    (fun t ht => hd t ⟨ht.1, ht.2.trans_le hcb⟩ (ne_of_lt ht.2)) hgac
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcb
    (hf.mono (Icc_subset_Icc_left hac))
    (fun t ht => hd t ⟨hac.trans_lt ht.1, ht.2⟩ (ne_of_gt ht.1)) hgcb
  rw [← intervalIntegral.integral_add_adjacent_intervals hgac hgcb, h₁, h₂]
  ring

private theorem wu604_sum_indicator_locally (c : ℕ → ℝ) (n : ℕ) :
    ∀ᵐ t : ℝ, t ∈ Icc (n : ℝ) (n + 1) →
      ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = ∑ k ∈ Finset.Icc 0 n, c k := by
  filter_upwards [Ico_ae_eq_Icc] with t h ht
  rw [Nat.floor_eq_on_Ico _ _ (h.mpr ht)]

private theorem wu604_integral_mul_sum_of_ftc {a b : ℝ} {f g : ℝ → ℝ}
    (c : ℕ → ℝ)
    (hftc : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      (∫ v in s..t, g v) = f t - f s)
    (s t : ℝ) (n : ℕ) (hst : s ≤ t)
    (hn : n ≤ s) (htn : t ≤ n + 1) (has : a ≤ s) (htb : t ≤ b) :
    (∫ v in s..t, g v * ∑ k ∈ Finset.Icc 0 ⌊v⌋₊, c k) =
      (f t - f s) * ∑ k ∈ Finset.Icc 0 n, c k := by
  rw [← hftc s t has hst htb, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [wu604_sum_indicator_locally c n] with v hv hv'
  have hmem : v ∈ Icc (n : ℝ) (n + 1) :=
    (Icc_subset_Icc hn htn)
      (Ioc_subset_Icc_self (uIoc_of_le hst ▸ hv'))
  rw [hv hmem]

private theorem wu604_cast_between_floors {a b : ℝ} {k : ℕ}
    (hk : k ∈ Finset.Ico (⌊a⌋₊ + 1) ⌊b⌋₊) :
    a ≤ (k : ℝ) ∧ (k : ℝ) + 1 ≤ b := by
  have h := Finset.mem_Ico.mp hk
  constructor
  · exact ((Nat.floor_lt' (by omega : k ≠ 0)).mp h.1).le
  · rw [← Nat.cast_add_one, ← Nat.le_floor_iff' (Nat.succ_ne_zero k)]
    exact h.2

theorem sum_mul_abel_of_ftc {a b : ℝ} {f g : ℝ → ℝ}
    (c : ℕ → ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : IntegrableOn g (Icc a b))
    (hftc : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      (∫ v in s..t, g v) = f t - f s) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k =
      f b * (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c k) -
      f a * (∑ k ∈ Finset.Icc 0 ⌊a⌋₊, c k) -
        ∫ t in a..b, g t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
  have aux1 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
  have aux2 : b ≤ (⌊b⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  obtain hb | hb := eq_or_lt_of_le (Nat.floor_le_floor hab)
  · rw [hb, Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, ← sub_mul,
      wu604_integral_mul_sum_of_ftc c hftc _ _ ⌊b⌋₊ hab (hb ▸ aux1) aux2 le_rfl le_rfl,
      sub_self]
  have aux3 : a ≤ (⌊a⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have aux4 : (⌊a⌋₊ : ℝ) + 1 ≤ b := by
    rwa [← Nat.cast_add_one, ← Nat.le_floor_iff (ha.trans hab)]
  have aux5 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (ha.trans hab)
  have aux6 : a ≤ (⌊b⌋₊ : ℝ) := (Nat.floor_lt ha |>.mp hb).le
  simp_rw [← smul_eq_mul, Finset.sum_Ioc_by_parts (fun k => f k) _ hb,
    Finset.range_eq_Ico, Finset.Ico_add_one_right_eq_Icc, smul_eq_mul]
  have hsum :
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ (⌊b⌋₊ - 1),
        (f ↑(k + 1) - f k) * ∑ n ∈ Finset.Icc 0 k, c n =
      ∑ k ∈ Finset.Ico (⌊a⌋₊ + 1) ⌊b⌋₊,
        ∫ t in (k : ℝ)..↑(k + 1), g t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega), Eq.comm]
    exact Finset.sum_congr rfl fun k hk =>
      wu604_integral_mul_sum_of_ftc c hftc _ _ _ (mod_cast k.le_succ)
        le_rfl (mod_cast le_rfl) (wu604_cast_between_floors hk).1
        (mod_cast (wu604_cast_between_floors hk).2)
  rw [hsum, intervalIntegral.sum_integral_adjacent_intervals_Ico hb,
    Nat.cast_add, Nat.cast_one,
    ← intervalIntegral.integral_interval_sub_left (a := a) (c := (⌊a⌋₊ : ℝ) + 1),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (⌊b⌋₊ : ℝ)) (c := b),
    wu604_integral_mul_sum_of_ftc c hftc _ _ _ aux3 aux1 le_rfl le_rfl aux4,
    wu604_integral_mul_sum_of_ftc c hftc _ _ _ aux5 le_rfl aux2 aux6 le_rfl]
  · ring
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le aux6).2
      ((integrableOn_mul_sum_Icc c ha hg).mono_set (Icc_subset_Icc_right aux5))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le aux5).2
      ((integrableOn_mul_sum_Icc c ha hg).mono_set (Icc_subset_Icc_left aux6))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le aux6).2
      ((integrableOn_mul_sum_Icc c ha hg).mono_set (Icc_subset_Icc_right aux5))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le aux3).2
      ((integrableOn_mul_sum_Icc c ha hg).mono_set (Icc_subset_Icc_right aux4))
  · intro k hk
    have hk' : k ∈ Finset.Ico (⌊a⌋₊ + 1) ⌊b⌋₊ := Finset.mem_Ico.mpr hk
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by exact_mod_cast k.le_succ)).2
      ((integrableOn_mul_sum_Icc c ha hg).mono_set
        (Icc_subset_Icc (wu604_cast_between_floors hk').1
          (by exact_mod_cast (wu604_cast_between_floors hk').2)))

theorem prime_abel_off_one {a b c : ℝ} {f g : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ≠ c → HasDerivAt f (g t) t)
    (hg : IntegrableOn g (Icc a b)) :
    ∑ p ∈ primesIoc a b, f p =
      f b * primePi b - f a * primePi a -
        ∫ t in a..b, g t * primePi t := by
  have hftc : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      (∫ v in s..t, g v) = f t - f s := by
    intro s t has hst htb
    exact integral_eq_sub_of_hasDerivAt_off_one hst
      (hf.mono (Icc_subset_Icc has htb))
      (fun v hv hvc => hd v ⟨has.trans_lt hv.1, hv.2.trans_le htb⟩ hvc)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).2
        (hg.mono_set (Icc_subset_Icc has htb)))
  have h := sum_mul_abel_of_ftc
    (fun p : ℕ => if p.Prime then (1 : ℝ) else 0) ha hab hg hftc
  simp only [← primePi_eq_sum_indicator] at h
  have hs : primesIoc a b = (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    simp only [primesIoc, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc,
      Nat.floor_lt ha]
    tauto
  rw [hs, Finset.sum_filter]
  simpa only [mul_ite, mul_one, mul_zero] using h

noncomputable def buchstabSlope (u : ℝ) : ℝ :=
  if u ≤ 2 then -(1 / u ^ 2) else (buchstab (u - 1) - buchstab u) / u

theorem measurable_buchstabSlope : Measurable buchstabSlope := by
  unfold buchstabSlope
  have hrecip : Measurable (fun u : ℝ ↦ (1 : ℝ) / u ^ 2) :=
    measurable_const.div (measurable_id.pow_const 2)
  exact Measurable.ite measurableSet_Iic hrecip.neg
    (((continuous_buchstab.measurable.comp (measurable_id.sub measurable_const)).sub
      continuous_buchstab.measurable).div measurable_id)

theorem hasDerivAt_buchstab_off_two {u : ℝ} (hu : 1 < u) (hu2 : u ≠ 2) :
    HasDerivAt buchstab (buchstabSlope u) u := by
  by_cases h : u ≤ 2
  · have hlt : u < 2 := lt_of_le_of_ne h hu2
    have hd := (hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id u) (by linarith : u ≠ 0)
    have hd' : HasDerivAt (fun v : ℝ => 1 / v) (buchstabSlope u) u := by
      convert! hd using 1
      simp [buchstabSlope, h, neg_div]
    apply hd'.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hu, eventually_lt_nhds hlt] with v hv hv2
    exact buchstab_eq_one_div hv.le hv2.le
  · simpa [buchstabSlope, h] using hasDerivAt_buchstab (lt_of_not_ge h)

theorem abs_buchstabSlope_le_one {u : ℝ} (hu : 1 ≤ u) :
    |buchstabSlope u| ≤ 1 := by
  by_cases h : u ≤ 2
  · rw [buchstabSlope, ite_eq_left h, abs_neg, abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity : 0 < u ^ 2)).2 (by nlinarith)
  · have hu2 : 2 < u := lt_of_not_ge h
    rw [buchstabSlope, ite_eq_right h, ← deriv_buchstab hu2]
    exact (abs_deriv_buchstab_le hu2).trans
      ((div_le_one (by positivity : 0 < 2 * u)).2 (by linarith))

noncomputable def buchstabPrimeKernel (x t : ℝ) : ℝ :=
  x / (t * Real.log t) * buchstab (Real.log x / Real.log t - 1)

noncomputable def buchstabPrimeKernelSlope (x t : ℝ) : ℝ :=
  -(x / (t ^ 2 * Real.log t)) *
    ((1 + 1 / Real.log t) * buchstab (Real.log x / Real.log t - 1) +
      (Real.log x / Real.log t) / Real.log t *
        buchstabSlope (Real.log x / Real.log t - 1))

theorem measurable_buchstabPrimeKernelSlope (x : ℝ) :
    Measurable (buchstabPrimeKernelSlope x) := by
  unfold buchstabPrimeKernelSlope
  have hw := continuous_buchstab.measurable
  have hs := measurable_buchstabSlope
  fun_prop

theorem continuousOn_buchstabPrimeKernel {a b : ℝ} (x : ℝ) (ha : 1 < a) :
    ContinuousOn (buchstabPrimeKernel x) (Icc a b) := by
  intro t ht
  have ht1 : 1 < t := ha.trans_le ht.1
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
  have hl0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  unfold buchstabPrimeKernel
  apply ContinuousAt.continuousWithinAt
  have hw := continuous_buchstab
  fun_prop (disch := simp_all)

theorem hasDerivAt_buchstabPrimeKernel {x t : ℝ}
    (ht : 1 < t) (hu : 1 < Real.log x / Real.log t - 1)
    (hu2 : Real.log x / Real.log t - 1 ≠ 2) :
    HasDerivAt (buchstabPrimeKernel x) (buchstabPrimeKernelSlope x t) t := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have hl0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hweight := (hasDerivAt_const t x).div
    ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)) (mul_ne_zero ht0 hl0)
  have harg := ((hasDerivAt_const t (Real.log x)).div
    (Real.hasDerivAt_log ht0) hl0).sub_const 1
  convert! hweight.mul ((hasDerivAt_buchstab_off_two hu hu2).comp t harg) using 1
  dsimp [buchstabPrimeKernelSlope]
  field_simp
  ring

private theorem wu604_kernel_range {x y t : ℝ} (hy : primeErrorStart ≤ y)
    (hxy : y ^ 2 ≤ x) (ht : t ∈ Icc y (Real.sqrt x)) :
    0 ≤ x ∧ 1 ≤ Real.log t ∧ 2 ≤ Real.log x / Real.log t := by
  have hy1 : 1 < y := by linarith [primeErrorStart_spec.1]
  have ht1 := hy1.trans_le ht.1
  have hx0 : 0 ≤ x := (sq_nonneg y).trans hxy
  refine ⟨hx0, one_le_log_of_start_le (hy.trans ht.1), ?_⟩
  apply (le_div_iff₀ (Real.log_pos ht1)).2
  have hs : t ^ 2 ≤ x := (Real.le_sqrt (by linarith) hx0).1 ht.2
  have hl := Real.log_le_log (sq_pos_of_pos (by linarith : 0 < t)) hs
  simpa only [Real.log_pow, Nat.cast_ofNat] using hl

theorem abs_buchstabPrimeKernel_le {x t : ℝ} (hx : 0 ≤ x)
    (ht : 1 < t) (hu : 1 ≤ Real.log x / Real.log t - 1) :
    |buchstabPrimeKernel x t| ≤ x / (t * Real.log t) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hl0 := Real.log_pos ht
  rw [buchstabPrimeKernel, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (buchstab_nonneg hu)]
  exact mul_le_of_le_one_right (by positivity) (buchstab_le_one hu)

theorem abs_shift_mul_buchstabSlope_le_two {u : ℝ} (hu : 1 ≤ u) :
    |(u+1)*buchstabSlope u| ≤ 2 := by
  have hu0 : 0 < u := by linarith
  rw [abs_mul, abs_of_pos (by linarith : 0 < u+1)]
  by_cases h : u ≤ 2
  · rw [buchstabSlope, ite_eq_left h, abs_neg, abs_of_pos (by positivity : 0 < 1/u^2)]
    rw [mul_one_div]
    apply (div_le_iff₀ (sq_pos_of_pos hu0)).mpr
    nlinarith [sq_nonneg (u-1)]
  · have hu2 : 2 < u := lt_of_not_ge h
    have hd : |buchstabSlope u| ≤ 1/(2*u) := by
      rw [buchstabSlope, ite_eq_right h, ← deriv_buchstab hu2]
      exact abs_deriv_buchstab_le hu2
    apply (mul_le_mul_of_nonneg_left hd (by linarith)).trans
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2*u)).mpr
    linarith

theorem abs_buchstabPrimeKernelSlope_le_unrestricted {x t : ℝ} (hx : 0 ≤ x)
    (ht : 0 < t) (hl : 1 ≤ Real.log t)
    (hu : 1 ≤ Real.log x / Real.log t - 1) :
    |buchstabPrimeKernelSlope x t| ≤ 4 * (x / (t ^ 2 * Real.log t)) := by
  have hl0 : 0 < Real.log t := by linarith
  have hi : 0 ≤ 1 / Real.log t := by positivity
  have hi1 : 1 / Real.log t ≤ 1 := (div_le_one hl0).2 hl
  have hw : |(1 + 1 / Real.log t) * buchstab (Real.log x / Real.log t - 1)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (buchstab_nonneg hu)]
    have hm := mul_le_of_le_one_right (by positivity : 0 ≤ 1 + 1 / Real.log t)
      (buchstab_le_one hu)
    linarith
  have hs : |(Real.log x / Real.log t) / Real.log t *
      buchstabSlope (Real.log x / Real.log t - 1)| ≤ 2 := by
    have he : (Real.log x / Real.log t) / Real.log t *
        buchstabSlope (Real.log x / Real.log t - 1) =
        (1/Real.log t)*((Real.log x / Real.log t - 1 + 1)*
          buchstabSlope (Real.log x / Real.log t - 1)) := by ring
    rw [he,abs_mul,abs_of_nonneg hi]
    have hh := mul_le_mul_of_nonneg_left (abs_shift_mul_buchstabSlope_le_two hu) hi
    linarith
  rw [buchstabPrimeKernelSlope, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hb := (abs_add_le
    ((1 + 1 / Real.log t) * buchstab (Real.log x / Real.log t - 1))
    ((Real.log x / Real.log t) / Real.log t *
      buchstabSlope (Real.log x / Real.log t - 1))).trans (add_le_add hw hs)
  calc
    _ ≤ (x / (t ^ 2 * Real.log t)) * (2 + 2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

private theorem wu604_abs_buchstabPrimeKernelSlope_le_coarse {x t : ℝ} (hx : 0 ≤ x)
    (ht : 0 < t) (hl : 1 ≤ Real.log t)
    (hu : 1 ≤ Real.log x / Real.log t - 1) :
    |buchstabPrimeKernelSlope x t| ≤ 102 * (x / (t ^ 2 * Real.log t)) := by
  apply (abs_buchstabPrimeKernelSlope_le_unrestricted hx ht hl hu).trans
  have hp : 0 ≤ x / (t ^ 2 * Real.log t) := by positivity
  linarith

theorem integrableOn_buchstabPrimeKernelSlope_unrestricted {x y : ℝ}
    (hy : primeErrorStart ≤ y) (hxy : y ^ 2 ≤ x) :
    IntegrableOn (buchstabPrimeKernelSlope x) (Icc y (Real.sqrt x)) := by
  have hy1 : 1 < y := by linarith [primeErrorStart_spec.1]
  have hc : ContinuousOn (fun t : ℝ => 102 * (x / (t ^ 2 * Real.log t)))
      (Icc y (Real.sqrt x)) := by
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans (hy1.trans_le ht.1)).ne'
    have hl0 : Real.log t ≠ 0 := (Real.log_pos (hy1.trans_le ht.1)).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := simp_all)
  apply hc.integrableOn_Icc.mono' (measurable_buchstabPrimeKernelSlope x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  have hr := wu604_kernel_range hy hxy ht
  exact wu604_abs_buchstabPrimeKernelSlope_le_coarse hr.1 (by linarith [ht.1]) hr.2.1
    (by linarith [hr.2.2])

private theorem wu604_kernel_hasDerivAt_on_band {x y t : ℝ}
    (hy : primeErrorStart ≤ y)
    (ht : t ∈ Ioo y (Real.sqrt x)) (htc : t ≠ Real.exp (Real.log x / 3)) :
    HasDerivAt (buchstabPrimeKernel x) (buchstabPrimeKernelSlope x t) t := by
  have hy1 : 1 < y := by linarith [primeErrorStart_spec.1]
  have ht1 : 1 < t := hy1.trans ht.1
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hl0 := Real.log_pos ht1
  have hu : 1 < Real.log x / Real.log t - 1 := by
    have hs : t ^ 2 < x := (Real.lt_sqrt ht0.le).1 ht.2
    have hl := Real.log_lt_log (sq_pos_of_pos ht0) hs
    rw [Real.log_pow] at hl
    have : 2 < Real.log x / Real.log t := (lt_div_iff₀ hl0).2 (by simpa using hl)
    linarith
  apply hasDerivAt_buchstabPrimeKernel ht1 hu
  intro heq
  have hdiv : Real.log x / Real.log t = 3 := by linarith
  have hlog : Real.log t = Real.log x / 3 := by
    have := (div_eq_iff hl0.ne').1 hdiv
    linarith
  exact htc ((Real.exp_log ht0).symm.trans (congrArg Real.exp hlog))

private theorem wu604_continuousOn_log_quotient {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ => t / Real.log t) (Icc a b) := by
  intro t ht
  have ht1 := ha.trans_le ht.1
  exact (continuousAt_id.div (Real.continuousAt_log (by linarith : t ≠ 0))
    (Real.log_pos ht1).ne').continuousWithinAt

private theorem wu604_hasDerivAt_log_quotient {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => s / Real.log s)
      (1 / Real.log t - 1 / Real.log t ^ 2) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl0 := (Real.log_pos ht).ne'
  convert! (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) hl0 using 1
  dsimp
  field_simp

theorem prime_abel_log_error_identity {a b c : ℝ} {f g : ℝ → ℝ}
    (ha : 1 < a) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ≠ c → HasDerivAt f (g t) t)
    (hg : IntegrableOn g (Icc a b)) :
    (∑ p ∈ primesIoc a b, f p) - (∫ t in a..b, f t / Real.log t) =
      f b * (primePi b - b / Real.log b) -
      f a * (primePi a - a / Real.log a) -
      (∫ t in a..b, g t * (primePi t - t / Real.log t)) -
      (∫ t in a..b, f t / Real.log t ^ 2) := by
  have hm := wu604_continuousOn_log_quotient (b := b) ha
  have hl : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Icc a b) := by
    intro t ht
    have ht1 := ha.trans_le ht.1
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith : t ≠ 0))
      (Real.log_pos ht1).ne').continuousWithinAt
  have hl2 : ContinuousOn (fun t : ℝ => 1 / Real.log t ^ 2) (Icc a b) := by
    simpa only [Pi.pow_def, one_div_pow] using hl.pow 2
  have hgM : IntervalIntegrable (fun t => g t * (t / Real.log t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (hg.mul_continuousOn hm isCompact_Icc)
  have hfL : IntervalIntegrable (fun t => f t / Real.log t) volume a b := by
    simpa only [Pi.mul_def, div_eq_mul_inv, one_div, one_mul] using
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab (μ := volume)).2
        (hf.mul hl).integrableOn_Icc
  have hfL2 : IntervalIntegrable (fun t => f t / Real.log t ^ 2) volume a b := by
    simpa only [Pi.mul_def, div_eq_mul_inv, one_div, one_mul] using
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab (μ := volume)).2
        (hf.mul hl2).integrableOn_Icc
  have hFTC := integral_eq_sub_of_hasDerivAt_off_one (c := c) hab (hf.mul hm)
    (g := fun t => g t * (t / Real.log t) + (f t / Real.log t - f t / Real.log t ^ 2))
    (fun t ht htc => by
      convert! (hd t ht htc).mul (wu604_hasDerivAt_log_quotient (ha.trans ht.1)) using 1
      ring)
    (hgM.add (hfL.sub hfL2))
  rw [intervalIntegral.integral_add hgM (hfL.sub hfL2),
    intervalIntegral.integral_sub hfL hfL2] at hFTC
  have hgPi : IntervalIntegrable (fun t => g t * primePi t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (integrableOn_mul_primePi (by linarith) hg)
  have hsplit :
      (∫ t in a..b, g t * (primePi t - t / Real.log t)) =
      (∫ t in a..b, g t * primePi t) - (∫ t in a..b, g t * (t / Real.log t)) := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hgPi hgM
  rw [prime_abel_off_one (by linarith) hab hf hd hg, hsplit]
  simp only [Pi.mul_apply] at hFTC
  nlinarith [hFTC]

private theorem wu604_continuousOn_inv_mul_log_sq {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := (zero_lt_one.trans (ha.trans_le ht.1)).ne'
  have hl0 : Real.log t ≠ 0 := (Real.log_pos (ha.trans_le ht.1)).ne'
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := simp_all)

theorem integral_inv_mul_log_sq_le {a b : ℝ}
    (ha : primeErrorStart ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / (t * Real.log t ^ 2)) ≤ 1 / Real.log a := by
  have h := integral_logTailKernel ha hab
  have he : (∫ t in a..b, 4 / (t * Real.log t ^ 2)) =
      4 * (∫ t in a..b, 1 / (t * Real.log t ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    ring
  rw [he] at h
  have hlb : 0 < Real.log b := by
    linarith [one_le_log_of_start_le (ha.trans hab)]
  have hn : 0 ≤ 4 / Real.log b := by positivity
  linarith [show 4 / Real.log a = 4 * (1 / Real.log a) by ring]

private theorem wu604_abs_integral_le_log_tail {a b K : ℝ} {g : ℝ → ℝ}
    (ha : primeErrorStart ≤ a) (hab : a ≤ b) (hK : 0 ≤ K)
    (hg : IntervalIntegrable g volume a b)
    (hb : ∀ t ∈ Icc a b, |g t| ≤ K * (1 / (t * Real.log t ^ 2))) :
    |∫ t in a..b, g t| ≤ K / Real.log a := by
  have ha1 : 1 < a := by linarith [primeErrorStart_spec.1]
  have hi : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t ^ 2)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (wu604_continuousOn_inv_mul_log_sq ha1).integrableOn_Icc
  calc
    _ ≤ ∫ t in a..b, |g t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, K * (1 / (t * Real.log t ^ 2)) :=
      intervalIntegral.integral_mono_on hab hg.abs (hi.const_mul K) hb
    _ = K * (∫ t in a..b, 1 / (t * Real.log t ^ 2)) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ K * (1 / Real.log a) :=
      mul_le_mul_of_nonneg_left (integral_inv_mul_log_sq_le ha hab) hK
    _ = _ := by ring

private theorem wu604_prime_error_endpoint_le {a t X : ℝ} {f : ℝ → ℝ}
    (ha : primeErrorStart ≤ a) (hat : a ≤ t) (hX : 0 ≤ X)
    (hf : |f t| ≤ X / (t * Real.log t)) :
    |f t * (primePi t - t / Real.log t)| ≤
      primeErrorEnvelope a * (X / Real.log a) := by
  have ha1 : 1 < a := by linarith [primeErrorStart_spec.1]
  have ht0 : 0 < t := zero_lt_one.trans (ha1.trans_le hat)
  have hla : 0 < Real.log a := Real.log_pos ha1
  have hlt : 0 < Real.log t := Real.log_pos (ha1.trans_le hat)
  have hl1 := one_le_log_of_start_le (ha.trans hat)
  have hlam := Real.log_le_log (zero_lt_one.trans ha1) hat
  have hlogs : Real.log a ≤ Real.log t ^ 2 := by nlinarith
  calc
    _ = |f t| * |primePi t - t / Real.log t| := abs_mul _ _
    _ ≤ (X / (t * Real.log t)) * (primeErrorEnvelope a * (t / Real.log t)) :=
      mul_le_mul hf (primePi_error_le ha hat) (abs_nonneg _) (by positivity)
    _ = (primeErrorEnvelope a * X) / Real.log t ^ 2 := by field_simp
    _ ≤ (primeErrorEnvelope a * X) / Real.log a :=
      div_le_div_of_nonneg_left
        (mul_nonneg (primeErrorEnvelope_nonneg a) hX) hla hlogs
    _ = _ := by ring

theorem prime_abel_log_error_le {a b c X A : ℝ} {f g : ℝ → ℝ}
    (ha : primeErrorStart ≤ a) (hab : a ≤ b) (hX : 0 ≤ X) (hA : 0 ≤ A)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ≠ c → HasDerivAt f (g t) t)
    (hg : IntegrableOn g (Icc a b))
    (hfBound : ∀ t ∈ Icc a b, |f t| ≤ X / (t * Real.log t))
    (hgBound : ∀ t ∈ Icc a b, |g t| ≤ A * (X / (t ^ 2 * Real.log t))) :
    |(∑ p ∈ primesIoc a b, f p) - (∫ t in a..b, f t / Real.log t)| ≤
      (A + 2) * primeErrorEnvelope a * (X / Real.log a) + X / Real.log a ^ 2 := by
  have ha1 : 1 < a := by linarith [primeErrorStart_spec.1]
  have hla : 0 < Real.log a := Real.log_pos ha1
  have hδ := primeErrorEnvelope_nonneg a
  have hgM := hg.mul_continuousOn (wu604_continuousOn_log_quotient ha1) isCompact_Icc
  have hgE : IntervalIntegrable (fun t => g t * (primePi t - t / Real.log t)) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    simpa only [Pi.sub_def, mul_sub] using
      (integrableOn_mul_primePi (by linarith) hg).sub hgM
  have hE : |∫ t in a..b, g t * (primePi t - t / Real.log t)| ≤
      (A * primeErrorEnvelope a * X) / Real.log a := by
    apply wu604_abs_integral_le_log_tail ha hab (by positivity) hgE
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans (ha1.trans_le ht.1)
    have hlt := Real.log_pos (ha1.trans_le ht.1)
    calc
      _ = |g t| * |primePi t - t / Real.log t| := abs_mul _ _
      _ ≤ (A * (X / (t ^ 2 * Real.log t))) *
          (primeErrorEnvelope a * (t / Real.log t)) :=
        mul_le_mul (hgBound t ht) (primePi_error_le ha ht.1)
          (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hfL2c : ContinuousOn (fun t => f t / Real.log t ^ 2) (Icc a b) := by
    apply hf.div
    · exact (Real.continuousOn_log.mono (fun t ht => by
        simp only [mem_compl_iff, mem_singleton_iff]
        linarith [ht.1])).pow 2
    · intro t ht
      exact pow_ne_zero 2 (Real.log_pos (ha1.trans_le ht.1)).ne'
  have hL2 : |∫ t in a..b, f t / Real.log t ^ 2| ≤
      (X / Real.log a) / Real.log a := by
    apply wu604_abs_integral_le_log_tail ha hab (by positivity)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hfL2c.integrableOn_Icc)
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans (ha1.trans_le ht.1)
    have hlt := Real.log_pos (ha1.trans_le ht.1)
    calc
      _ = |f t| / Real.log t ^ 2 := by
        rw [abs_div, abs_of_nonneg (sq_nonneg (Real.log t))]
      _ ≤ (X / (t * Real.log t)) / Real.log t ^ 2 :=
        div_le_div_of_nonneg_right (hfBound t ht) (sq_nonneg _)
      _ = (X / Real.log t) * (1 / (t * Real.log t ^ 2)) := by ring
      _ ≤ (X / Real.log a) * (1 / (t * Real.log t ^ 2)) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hX hla
            (Real.log_le_log (zero_lt_one.trans ha1) ht.1)) (by positivity)
  have hea := wu604_prime_error_endpoint_le ha le_rfl hX (hfBound a ⟨le_rfl, hab⟩)
  have heb := wu604_prime_error_endpoint_le ha hab hX (hfBound b ⟨hab, le_rfl⟩)
  rw [prime_abel_log_error_identity ha1 hab hf hd hg]
  apply abs_le.mpr
  constructor <;>
    nlinarith [(abs_le.mp hea).1, (abs_le.mp hea).2,
      (abs_le.mp heb).1, (abs_le.mp heb).2,
      (abs_le.mp hE).1, (abs_le.mp hE).2,
      (abs_le.mp hL2).1, (abs_le.mp hL2).2,
      show (A * primeErrorEnvelope a * X) / Real.log a =
        A * primeErrorEnvelope a * (X / Real.log a) by ring,
      show X / Real.log a / Real.log a = X / Real.log a ^ 2 by ring]

theorem buchstabPrimeKernel_sum_Ioc_error_le_unrestricted {x y : ℝ}
    (hy : primeErrorStart ≤ y) (hxy : y ^ 2 ≤ x) :
    |(∑ p ∈ primesIoc y (Real.sqrt x), buchstabPrimeKernel x p) -
      x / Real.log x *
        ((Real.log x / Real.log y) * buchstab (Real.log x / Real.log y) - 1)| ≤
      104 * (primeErrorEnvelope y + 1 / Real.log y) * (x / Real.log y) := by
  have hy1 : 1 < y := by linarith [primeErrorStart_spec.1]
  have hx0 : 0 ≤ x := (sq_nonneg y).trans hxy
  have h := prime_abel_log_error_le (c := Real.exp (Real.log x / 3))
    (X := x) (A := 102) hy (Real.le_sqrt_of_sq_le hxy) hx0 (by norm_num)
    (continuousOn_buchstabPrimeKernel x hy1)
    (fun _ ht htc => wu604_kernel_hasDerivAt_on_band hy ht htc)
    (integrableOn_buchstabPrimeKernelSlope_unrestricted hy hxy)
    (fun t ht => by
      have hr := wu604_kernel_range hy hxy ht
      exact abs_buchstabPrimeKernel_le hr.1 (hy1.trans_le ht.1) (by linarith [hr.2.2]))
    (fun t ht => by
      have hr := wu604_kernel_range hy hxy ht
      exact wu604_abs_buchstabPrimeKernelSlope_le_coarse hr.1 (by linarith [ht.1]) hr.2.1
        (by linarith [hr.2.2]))
  have he :
      (∫ t in y..Real.sqrt x, buchstabPrimeKernel x t / Real.log t) =
      x / Real.log x *
        ((Real.log x / Real.log y) * buchstab (Real.log x / Real.log y) - 1) := by
    rw [← mul_integral_buchstab_log_kernel_sqrt hy1 hxy,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [buchstabPrimeKernel]
    ring
  rw [he] at h
  calc
    _ ≤ (102 + 2) * primeErrorEnvelope y * (x / Real.log y) + x / Real.log y ^ 2 := h
    _ ≤ 104 * (primeErrorEnvelope y + 1 / Real.log y) * (x / Real.log y) := by
      have hp : 0 ≤ x / Real.log y ^ 2 := by positivity
      have heq : 104 * (primeErrorEnvelope y + 1 / Real.log y) * (x / Real.log y) =
          104 * primeErrorEnvelope y * (x / Real.log y) + 104 * (x / Real.log y ^ 2) := by ring
      rw [heq]
      nlinarith

noncomputable def primesIco (a b : ℝ) : Finset ℕ :=
  (primesIcc a b).filter (fun p => (p : ℝ) < b)

theorem mem_primesIco {a b : ℝ} (hb : 0 ≤ b) {p : ℕ} :
    p ∈ primesIco a b ↔ p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b := by
  simp only [primesIco, Finset.mem_filter, mem_primesIcc hb]
  constructor
  · rintro ⟨⟨hp, ha, _⟩, hpb⟩
    exact ⟨hp, ha, hpb⟩
  · rintro ⟨hp, ha, hpb⟩
    exact ⟨⟨hp, ha, hpb.le⟩, hpb⟩

theorem sum_primesIcc_eq_sum_primesIco_add {a b : ℝ} (hb : 0 ≤ b) (f : ℝ → ℝ) :
    ∑ p ∈ primesIcc a b, f p =
      (∑ p ∈ primesIco a b, f p) +
        if ∃ p ∈ primesIcc a b, (p : ℝ) = b then f b else 0 := by
  classical
  by_cases he : ∃ p ∈ primesIcc a b, (p : ℝ) = b
  · obtain ⟨p, hp, hpb⟩ := he
    have hs : primesIcc a b = insert p (primesIco a b) := by
      ext q
      rw [mem_primesIcc hb, Finset.mem_insert, mem_primesIco hb]
      constructor
      · intro hq
        by_cases hqp : q = p
        · exact Or.inl hqp
        · refine Or.inr ⟨hq.1, hq.2.1, lt_of_le_of_ne hq.2.2 ?_⟩
          intro hqb
          exact hqp (Nat.cast_injective (hqb.trans hpb.symm))
      · rintro (rfl | hq)
        · exact (mem_primesIcc hb).1 hp
        · exact ⟨hq.1, hq.2.1, hq.2.2.le⟩
    have hn : p ∉ primesIco a b := by
      intro h
      have hlt := ((mem_primesIco hb).1 h).2.2
      simp [hpb] at hlt
    rw [ite_eq_left ⟨p, hp, hpb⟩, hs, Finset.sum_insert hn, hpb, add_comm]
  · have hs : primesIcc a b = primesIco a b := by
      ext p
      rw [mem_primesIcc hb, mem_primesIco hb]
      constructor
      · intro hp
        refine ⟨hp.1, hp.2.1, lt_of_le_of_ne hp.2.2 ?_⟩
        intro hpb
        exact he ⟨p, (mem_primesIcc hb).2 hp, hpb⟩
      · intro hp
        exact ⟨hp.1, hp.2.1, hp.2.2.le⟩
    rw [ite_eq_right he, hs, add_zero]

private theorem wu604_kernel_endpoint_le {x y t : ℝ}
    (hy : primeErrorStart ≤ y) (hxy : y ^ 2 ≤ x) (ht : t ∈ Icc y (Real.sqrt x)) :
    |buchstabPrimeKernel x t| ≤ x / Real.log y ^ 2 := by
  have hy1 : 1 < y := by linarith [primeErrorStart_spec.1]
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have ht0 : 0 < t := hy0.trans_le ht.1
  have hly := Real.log_pos hy1
  have hlt := Real.log_pos (hy1.trans_le ht.1)
  have hr := wu604_kernel_range hy hxy ht
  have hlyt : Real.log y ≤ t :=
    (le_trans (Real.log_le_sub_one_of_pos hy0) (by linarith)).trans ht.1
  have hden : Real.log y ^ 2 ≤ t * Real.log t := by
    rw [pow_two]
    exact mul_le_mul hlyt (Real.log_le_log hy0 ht.1) hly.le ht0.le
  exact (abs_buchstabPrimeKernel_le hr.1 (hy1.trans_le ht.1) (by linarith [hr.2.2])).trans
    (div_le_div_of_nonneg_left hr.1 (sq_pos_of_pos hly) hden)

theorem buchstabPrimeKernel_sum_Ico_error_le_unrestricted {x y : ℝ}
    (hy : primeErrorStart ≤ y) (hxy : y ^ 2 ≤ x) :
    |(∑ p ∈ primesIco y (Real.sqrt x), buchstabPrimeKernel x p) -
      x / Real.log x *
        ((Real.log x / Real.log y) * buchstab (Real.log x / Real.log y) - 1)| ≤
      106 * (primeErrorEnvelope y + 1 / Real.log y) * (x / Real.log y) := by
  classical
  have hyb : y ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hxy
  have hlow := sum_primesIcc_eq_sum_primesIoc_add (Real.sqrt_nonneg x) (buchstabPrimeKernel x)
    (y := y)
  have hupp := sum_primesIcc_eq_sum_primesIco_add (Real.sqrt_nonneg x) (buchstabPrimeKernel x)
    (a := y)
  have hL :
      |if ∃ p ∈ primesIcc y (Real.sqrt x), (p : ℝ) = y then buchstabPrimeKernel x y else 0| ≤
        x / Real.log y ^ 2 := by
    split_ifs
    · exact wu604_kernel_endpoint_le hy hxy ⟨le_rfl, hyb⟩
    · have hx0 : 0 ≤ x := (sq_nonneg y).trans hxy
      simp only [abs_zero]
      positivity
  have hB :
      |if ∃ p ∈ primesIcc y (Real.sqrt x), (p : ℝ) = Real.sqrt x then
        buchstabPrimeKernel x (Real.sqrt x) else 0| ≤ x / Real.log y ^ 2 := by
    split_ifs
    · exact wu604_kernel_endpoint_le hy hxy ⟨hyb, le_rfl⟩
    · have hx0 : 0 ≤ x := (sq_nonneg y).trans hxy
      simp only [abs_zero]
      positivity
  have hH := buchstabPrimeKernel_sum_Ioc_error_le_unrestricted hy hxy
  have hsum :
      |(∑ p ∈ primesIco y (Real.sqrt x), buchstabPrimeKernel x p) -
        x / Real.log x *
          ((Real.log x / Real.log y) * buchstab (Real.log x / Real.log y) - 1)| ≤
      104 * (primeErrorEnvelope y + 1 / Real.log y) * (x / Real.log y) +
        2 * (x / Real.log y ^ 2) := by
    apply abs_le.mpr
    constructor <;>
      linarith [(abs_le.mp hL).1, (abs_le.mp hL).2,
        (abs_le.mp hB).1, (abs_le.mp hB).2,
        (abs_le.mp hH).1, (abs_le.mp hH).2]
  have hy1 : 1 < y := by linarith [primeErrorStart_spec.1]
  have hx0 : 0 ≤ x := (sq_nonneg y).trans hxy
  have hly := Real.log_pos hy1
  have hδ := primeErrorEnvelope_nonneg y
  have hnonneg : 0 ≤ primeErrorEnvelope y * (x / Real.log y) := by positivity
  refine hsum.trans ?_
  have he :
      106 * (primeErrorEnvelope y + 1 / Real.log y) * (x / Real.log y) =
      104 * (primeErrorEnvelope y + 1 / Real.log y) * (x / Real.log y) +
        2 * (x / Real.log y ^ 2) + 2 * (primeErrorEnvelope y * (x / Real.log y)) := by ring
  rw [he]
  linarith

end LiLiuPrereqBuchstab

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeOrderedQuadratureBuchstab

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

theorem primeOrdered_buchstab_lipschitz {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |buchstab u - buchstab v| ≤ |u - v| := by
  have hordered (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
      |buchstab b - buchstab a| ≤ |b - a| := by
    have hi : IntervalIntegrable buchstabSlope volume a b := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      have hc : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc a b) := continuousOn_const
      apply hc.integrableOn_Icc.mono' measurable_buchstabSlope.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa only [Real.norm_eq_abs] using abs_buchstabSlope_le_one (ha.trans ht.1)
    have he := integral_eq_sub_of_hasDerivAt_off_one (c := 2) hab
      continuous_buchstab.continuousOn
      (fun t ht ht2 => hasDerivAt_buchstab_off_two (ha.trans_lt ht.1) ht2) hi
    rw [← he, ← Real.norm_eq_abs]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := 1) (f := buchstabSlope) (fun t ht => by
        rw [Real.norm_eq_abs]
        exact abs_buchstabSlope_le_one (ha.trans (by
          rw [uIoc_of_le hab] at ht
          exact ht.1.le)))
    simpa only [one_mul] using hn
  rcases le_total u v with huv | hvu
  · simpa only [abs_sub_comm] using hordered u v hu huv
  · exact hordered v u hv hvu

private theorem wu605_div_small_lower {x b : ℝ} (hx : 0 ≤ x) (hb : 1 / 10 ≤ b) :
    x / b ≤ 10 * x := by
  apply (div_le_iff₀ (by linarith)).2
  nlinarith

private theorem wu605_quotient_difference {x y b d T : ℝ}
    (hb : 1 / 10 ≤ b) (hd : 1 / 10 ≤ d) (hy : |y| ≤ T) :
    |x / b - y / d| ≤ 10 * |x - y| + 100 * T * |b - d| := by
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < d := by linarith
  have hT : 0 ≤ T := (abs_nonneg y).trans hy
  have he : x / b - y / d = (x - y) / b + y * (d - b) / (b * d) := by
    field_simp
    ring
  rw [he]
  have h₁ := wu605_div_small_lower (abs_nonneg (x - y)) hb
  have hprod : 1 / 100 ≤ b * d := by nlinarith
  have h₂ : |y| * |d - b| / (b * d) ≤ 100 * T * |b - d| := by
    rw [abs_sub_comm d b]
    apply (div_le_iff₀ (mul_pos hb0 hd0)).2
    have hyy := mul_le_mul_of_nonneg_right hy (abs_nonneg (b - d))
    have hh := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ 100 * T * |b - d| by positivity)
    nlinarith
  have hh := abs_add_le ((x - y) / b) (y * (d - b) / (b * d))
  rw [abs_div, abs_of_pos hb0, abs_div, abs_mul, abs_of_pos (mul_pos hb0 hd0)] at hh
  linarith only [h₁, h₂, hh]

noncomputable def primeOrderedBuchstabWeight (φ a b c : ℝ) : ℝ :=
  buchstab ((φ - a - b - c) / b) / b

private theorem wu605_argument_one {φ a b c : ℝ} (hφ : 2 ≤ φ)
    (ha : a ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hb : b ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hc : c ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    1 ≤ (φ - a - b - c) / b := by
  apply (le_div_iff₀ (by linarith [hb.1])).2
  linarith [ha.2, hb.2, hc.2]

private theorem wu605_numerator_bound {φ P a b c : ℝ} (hφ : 2 ≤ φ) (hP : φ ≤ P)
    (ha : a ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hb : b ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hc : c ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    |φ - a - b - c| ≤ P := by
  rw [abs_of_nonneg (by linarith [ha.2, hb.2, hc.2])]
  linarith [ha.1, hb.1, hc.1]

private theorem wu605_buchstab_abs_le {u : ℝ} (hu : 1 ≤ u) : |buchstab u| ≤ 1 := by
  rw [abs_of_nonneg (buchstab_nonneg hu)]
  exact buchstab_le_one hu

theorem primeOrdered_buchstab_weight {P φ : ℝ} (hφ : 2 ≤ φ) (hP : φ ≤ P) :
    PrimeOrderedWeight 10 (1000 * P + 200) (primeOrderedBuchstabWeight φ) := by
  have hP0 : 0 ≤ P := by linarith
  constructor
  · intro a ha b hb c hc
    unfold primeOrderedBuchstabWeight
    rw [abs_div, abs_of_pos (by linarith [hb.1] : 0 < b)]
    have h := div_le_div_of_nonneg_right
      (wu605_buchstab_abs_le (wu605_argument_one hφ ha hb hc)) (by linarith [hb.1] : 0 ≤ b)
    exact h.trans (by simpa only [mul_one] using wu605_div_small_lower (by norm_num : (0 : ℝ) ≤ 1) hb.1)
  · intro a ha a' ha' b hb c hc
    have hu := wu605_argument_one hφ ha hb hc
    have hv := wu605_argument_one hφ ha' hb hc
    have harg := wu605_quotient_difference hb.1 hb.1 (wu605_numerator_bound hφ hP ha' hb hc)
      (x := φ - a - b - c)
    have hdiff : |(φ - a - b - c) - (φ - a' - b - c)| = |a - a'| := by
      rw [show (φ - a - b - c) - (φ - a' - b - c) = -(a - a') by ring, abs_neg]
    rw [hdiff, sub_self, abs_zero, mul_zero, add_zero] at harg
    have hω := (primeOrdered_buchstab_lipschitz hu hv).trans harg
    have hq := wu605_quotient_difference hb.1 hb.1 (wu605_buchstab_abs_le hv)
      (x := buchstab ((φ - a - b - c) / b))
    rw [sub_self, abs_zero, mul_zero, add_zero] at hq
    unfold primeOrderedBuchstabWeight
    nlinarith [mul_nonneg hP0 (abs_nonneg (a - a'))]
  · intro a ha b hb b' hb' c hc
    have hu := wu605_argument_one hφ ha hb hc
    have hv := wu605_argument_one hφ ha hb' hc
    have harg := wu605_quotient_difference hb.1 hb'.1 (wu605_numerator_bound hφ hP ha hb' hc)
      (x := φ - a - b - c)
    have hdiff : |(φ - a - b - c) - (φ - a - b' - c)| = |b - b'| := by
      rw [show (φ - a - b - c) - (φ - a - b' - c) = -(b - b') by ring, abs_neg]
    rw [hdiff] at harg
    have hω := (primeOrdered_buchstab_lipschitz hu hv).trans harg
    have hq := wu605_quotient_difference hb.1 hb'.1 (wu605_buchstab_abs_le hv)
      (x := buchstab ((φ - a - b - c) / b))
    unfold primeOrderedBuchstabWeight
    nlinarith only [hω, hq]
  · intro a ha b hb c hc c' hc'
    have hu := wu605_argument_one hφ ha hb hc
    have hv := wu605_argument_one hφ ha hb hc'
    have harg := wu605_quotient_difference hb.1 hb.1 (wu605_numerator_bound hφ hP ha hb hc')
      (x := φ - a - b - c)
    have hdiff : |(φ - a - b - c) - (φ - a - b - c')| = |c - c'| := by
      rw [show (φ - a - b - c) - (φ - a - b - c') = -(c - c') by ring, abs_neg]
    rw [hdiff, sub_self, abs_zero, mul_zero, add_zero] at harg
    have hω := (primeOrdered_buchstab_lipschitz hu hv).trans harg
    have hq := wu605_quotient_difference hb.1 hb.1 (wu605_buchstab_abs_le hv)
      (x := buchstab ((φ - a - b - c) / b))
    rw [sub_self, abs_zero, mul_zero, add_zero] at hq
    unfold primeOrderedBuchstabWeight
    nlinarith [mul_nonneg hP0 (abs_nonneg (c - c'))]

theorem primeOrdered_buchstab_uniform (P ε : ℝ) (hP : 2 ≤ P) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ φ A B : ℝ, 2 ≤ φ → φ ≤ P →
      1 / 10 ≤ A → A ≤ B → B ≤ 1 / 2 →
      |primeOrderedTripleSum R A B (primeOrderedBuchstabWeight φ) -
        ∫ a in A..B, ∫ b in a..B, ∫ c in b..B,
          buchstab ((φ - a - b - c) / b) / (a * b ^ 2 * c)| < ε := by
  filter_upwards [primeOrdered_triple_uniform 10 (1000 * P + 200) ε
    (by norm_num) (by linarith) hε] with R h
  intro φ A B hφ hφP hA hAB hB
  have hh := h (primeOrderedBuchstabWeight φ) (primeOrdered_buchstab_weight hφ hφP)
    A B hA hAB hB
  have he :
      (∫ a in A..B, ∫ b in a..B, ∫ c in b..B,
        primeOrderedBuchstabWeight φ a b c / (a * b * c)) =
      ∫ a in A..B, ∫ b in a..B, ∫ c in b..B,
        buchstab ((φ - a - b - c) / b) / (a * b ^ 2 * c) := by
    apply intervalIntegral.integral_congr
    intro a _
    apply intervalIntegral.integral_congr
    intro b _
    apply intervalIntegral.integral_congr
    intro c _
    dsimp only [primeOrderedBuchstabWeight]
    ring
  rwa [he] at hh

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPrimeSlabProduct

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

noncomputable def primeSlabPrimes (R : ℝ) :=
  primesIcc (R ^ (1 / 10 : ℝ)) (R ^ (1 / 2 : ℝ))

noncomputable def primeSlabWeight {n : ℕ} (R : ℝ)
    (p : Fin n → primeSlabPrimes R) : ℝ := ∏ i, 1 / ((p i).val : ℝ)

noncomputable def primeSlabMass {n : ℕ} (R : ℝ) (c : Fin n → ℝ) (γ η : ℝ) : ℝ :=
  ∑ p : Fin n → primeSlabPrimes R,
    if |(∑ i, c i * (log (p i).val / log R)) - γ| ≤ η
    then primeSlabWeight R p else 0

theorem primeSlab_product_mass {α : Type*} [Fintype α] [DecidableEq α] (R : ℝ) :
    (∑ p : α → primeSlabPrimes R, ∏ i, 1 / ((p i).val : ℝ)) =
      (∑ p ∈ primeSlabPrimes R, 1 / (p : ℝ)) ^ Fintype.card α := by
  classical
  rw [← Fintype.prod_sum (fun (_ : α) (p : primeSlabPrimes R) => 1 / (p.val : ℝ))]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [Finset.sum_coe_sort (primeSlabPrimes R) (fun p : ℕ => 1 / (p : ℝ))]

theorem primeSlab_slice {n : ℕ} (R : ℝ) (c : Fin n → ℝ) (γ η : ℝ) (j : Fin n) :
    primeSlabMass R c γ η =
      ∑ q : {i : Fin n // i ≠ j} → primeSlabPrimes R,
        (∏ i, 1 / ((q i).val : ℝ)) *
          ∑ p ∈ (primeSlabPrimes R).filter (fun p : ℕ =>
            |c j * (log p / log R) -
              (γ - ∑ i, c i.val * (log (q i).val / log R))| ≤ η),
            1 / (p : ℝ) := by
  classical
  let F := fun p : Fin n → primeSlabPrimes R =>
    if |(∑ i, c i * (log (p i).val / log R)) - γ| ≤ η
    then ∏ i, 1 / ((p i).val : ℝ) else 0
  let G := fun x : primeSlabPrimes R × ({i : Fin n // i ≠ j} → primeSlabPrimes R) =>
    if |c j * (log x.1.val / log R) +
      (∑ i, c i.val * (log (x.2 i).val / log R)) - γ| ≤ η
    then (1 / (x.1.val : ℝ)) * ∏ i, 1 / ((x.2 i).val : ℝ) else 0
  have he : ∑ p, F p = ∑ x, G x :=
    Fintype.sum_equiv (Equiv.piSplitAt j (fun _ => primeSlabPrimes R)) F G (by
      intro p
      dsimp [F, G, Equiv.piSplitAt_apply]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j,
        Fintype.prod_eq_mul_prod_subtype_ne _ j]
      rfl)
  change (∑ p, F p) = _
  rw [he, Fintype.sum_prod_type, Finset.sum_comm]
  apply sum_congr rfl
  intro q _
  rw [Finset.mul_sum, Finset.sum_filter]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply sum_congr rfl
  intro p _
  dsimp [G]
  have hr : c j * (log p.val / log R) +
      (∑ i, c i.val * (log (q i).val / log R)) - γ =
      c j * (log p.val / log R) -
      (γ - ∑ i, c i.val * (log (q i).val / log R)) := by ring
  rw [hr]
  split_ifs <;> ring

theorem primeSlab_uniform_bound {n : ℕ} {R : ℝ}
    (hR : 1 < R) (hs : primeOrderedMertensStart ≤ R ^ (1 / 10 : ℝ))
    (c : Fin n → ℝ) (γ η : ℝ) (hη : 0 ≤ η)
    (j : Fin n) (hc : 1 ≤ |c j|) :
    primeSlabMass R c γ η ≤
      (4 + primeOrderedDiscrepancy R) ^ (n - 1) *
        (20 * η + primeOrderedDiscrepancy R) := by
  classical
  rw [primeSlab_slice R c γ η j]
  have hm := primeSlab_interval_mass hR hs
    (by norm_num : (1 / 10 : ℝ) ≤ 1 / 10)
    (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
  have he : 0 ≤ 20 * η + primeOrderedDiscrepancy R := by
    exact add_nonneg (mul_nonneg (by norm_num) hη) (primeOrderedDiscrepancy_nonneg hR)
  calc
    _ ≤ ∑ q : {i : Fin n // i ≠ j} → primeSlabPrimes R,
        (∏ i, 1 / ((q i).val : ℝ)) * (20 * η + primeOrderedDiscrepancy R) := by
      apply sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_left (primeSlab_one_coordinate hR hs hc hη)
        (Finset.prod_nonneg (fun i _ => by positivity))
    _ = (∑ p ∈ primeSlabPrimes R, 1 / (p : ℝ)) ^ (n - 1) *
        (20 * η + primeOrderedDiscrepancy R) := by
      rw [← Finset.sum_mul]
      have hcard : Fintype.card {i : Fin n // i ≠ j} = n - 1 := by
        rw [Fintype.card_subtype_compl (fun i : Fin n => i = j)]
        simp only [Fintype.card_fin, Fintype.card_subtype_eq]
      have hmass := primeSlab_product_mass (α := {i : Fin n // i ≠ j}) R
      rw [hcard] at hmass
      exact congrArg (fun x => x * (20 * η + primeOrderedDiscrepancy R)) hmass
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun p _ => by positivity)) hm _) he

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPrimeSlabUnit

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

theorem primeSlab_eventually_uniform :
    ∀ᶠ R : ℝ in atTop, ∀ (n : ℕ) (c : Fin n → ℝ) (γ η : ℝ),
      0 ≤ η → ∀ j : Fin n, 1 ≤ |c j| →
      primeSlabMass R c γ η ≤ 5 ^ (n - 1) *
        (20 * η + primeOrderedDiscrepancy R) := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually
      (eventually_ge_atTop primeOrderedMertensStart),
    primeOrderedDiscrepancy_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with R hR hs he
  intro n c γ η hη j hc
  refine (primeSlab_uniform_bound hR hs c γ η hη j hc).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith [primeOrderedDiscrepancy_nonneg hR]) (by linarith) _)
    (add_nonneg (mul_nonneg (by norm_num) hη) (primeOrderedDiscrepancy_nonneg hR))

noncomputable def primeSlabUnitLowerCoeff (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  if i = Fin.last m then 2 else 1

noncomputable def primeSlabUnitLowerMass (m : ℕ) (R φ η : ℝ) : ℝ :=
  ∑ p : Fin (m + 1) → primeSlabPrimes R,
    if |φ - (∑ i, log (p i).val / log R) - log (p (Fin.last m)).val / log R| ≤ η
    then primeSlabWeight R p else 0

noncomputable def primeSlabUnitCapMass (m : ℕ) (R φ b η : ℝ) : ℝ :=
  ∑ p : Fin (m + 1) → primeSlabPrimes R,
    if |φ - (∑ i, log (p i).val / log R) - b| ≤ η
    then primeSlabWeight R p else 0

theorem primeSlabUnitLowerCoeff_sum (m : ℕ) (t : Fin (m + 1) → ℝ) :
    (∑ i, primeSlabUnitLowerCoeff m i * t i) =
      (∑ i, t i) + t (Fin.last m) := by
  classical
  have h (i : Fin (m + 1)) : primeSlabUnitLowerCoeff m i * t i =
      t i + if i = Fin.last m then t i else 0 := by
    unfold primeSlabUnitLowerCoeff
    split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem primeSlabUnitLowerMass_eq (m : ℕ) (R φ η : ℝ) :
    primeSlabUnitLowerMass m R φ η =
      primeSlabMass R (primeSlabUnitLowerCoeff m) φ η := by
  unfold primeSlabUnitLowerMass primeSlabMass
  apply sum_congr rfl
  intro p _
  rw [primeSlabUnitLowerCoeff_sum]
  have h : φ - (∑ i, log (p i).val / log R) - log (p (Fin.last m)).val / log R =
      -((∑ i, log (p i).val / log R) + log (p (Fin.last m)).val / log R - φ) := by ring
  rw [h, abs_neg]

theorem primeSlabUnitCapMass_eq (m : ℕ) (R φ b η : ℝ) :
    primeSlabUnitCapMass m R φ b η = primeSlabMass R (fun _ : Fin (m + 1) => 1) (φ - b) η := by
  unfold primeSlabUnitCapMass primeSlabMass
  apply sum_congr rfl
  intro p _
  simp only [one_mul]
  have h : φ - (∑ i, log (p i).val / log R) - b =
      -((∑ i, log (p i).val / log R) - (φ - b)) := by ring
  rw [h, abs_neg]

theorem primeSlab_unit_eventually_uniform :
    ∀ᶠ R : ℝ in atTop, ∀ (m : ℕ) (φ b η : ℝ), 0 ≤ η →
      primeSlabUnitLowerMass m R φ η ≤ 5 ^ m * (20 * η + primeOrderedDiscrepancy R) ∧
      primeSlabUnitCapMass m R φ b η ≤ 5 ^ m * (20 * η + primeOrderedDiscrepancy R) := by
  filter_upwards [primeSlab_eventually_uniform] with R h
  intro m φ b η hη
  rw [primeSlabUnitLowerMass_eq, primeSlabUnitCapMass_eq]
  constructor
  · simpa only [Nat.add_sub_cancel] using h (m + 1) (primeSlabUnitLowerCoeff m)
      φ η hη (Fin.last m) (by norm_num [primeSlabUnitLowerCoeff])
  · simpa only [Nat.add_sub_cancel] using h (m + 1) (fun _ => 1)
      (φ - b) η hη (Fin.last m) (by norm_num)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPrimeRectangle

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

noncomputable def primeRectangleMass {n : ℕ} (R : ℝ) (A B : Fin n → ℝ) : ℝ :=
  ∑ p : Fin n → primeSlabPrimes R,
    if ∀ i, log (p i).val / log R ∈ Icc (A i) (B i)
    then primeSlabWeight R p else 0

theorem primeRectangle_filter {R A B : ℝ} (hR : 1 < R)
    (hA : 1 / 10 ≤ A) (hB : B ≤ 1 / 2) :
    (primeSlabPrimes R).filter (fun p : ℕ => log p / log R ∈ Icc A B) =
      primesIcc (R ^ A) (R ^ B) := by
  classical
  have hR0 : 0 ≤ R := by linarith
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, ht⟩
    have hprime := ((mem_primesIcc (rpow_nonneg hR0 _)).mp hp).1
    rw [mem_primesIcc (rpow_nonneg hR0 _)]
    refine ⟨hprime, ?_, ?_⟩
    · simpa only [primeOrdered_coordinate_rpow hR hprime] using
        (rpow_le_rpow_of_exponent_le hR.le ht.1)
    · simpa only [primeOrdered_coordinate_rpow hR hprime] using
        (rpow_le_rpow_of_exponent_le hR.le ht.2)
  · intro hp
    have h := (mem_primesIcc (rpow_nonneg hR0 _)).mp hp
    refine ⟨?_, primeSlab_coordinate_mem hR hp⟩
    apply (mem_primesIcc (rpow_nonneg hR0 _)).mpr
    exact ⟨h.1, (rpow_le_rpow_of_exponent_le hR.le hA).trans h.2.1,
      h.2.2.trans (rpow_le_rpow_of_exponent_le hR.le hB)⟩

theorem primeRectangle_coordinate_sum {R A B : ℝ} (hR : 1 < R)
    (hA : 1 / 10 ≤ A) (hB : B ≤ 1 / 2) :
    (∑ p : primeSlabPrimes R,
      if log p.val / log R ∈ Icc A B then 1 / (p.val : ℝ) else 0) =
      ∑ p ∈ primesIcc (R ^ A) (R ^ B), 1 / (p : ℝ) := by
  classical
  rw [Finset.sum_coe_sort (primeSlabPrimes R) (fun p : ℕ =>
    if log p / log R ∈ Icc A B then 1 / (p : ℝ) else 0),
    ← Finset.sum_filter, primeRectangle_filter hR hA hB]

theorem primeRectangle_factorization {n : ℕ} {R : ℝ} (hR : 1 < R)
    (A B : Fin n → ℝ) (hA : ∀ i, 1 / 10 ≤ A i) (hB : ∀ i, B i ≤ 1 / 2) :
    primeRectangleMass R A B =
      ∏ i, ∑ p ∈ primesIcc (R ^ A i) (R ^ B i), 1 / (p : ℝ) := by
  classical
  unfold primeRectangleMass primeSlabWeight
  have hi (p : Fin n → primeSlabPrimes R) :
      (if ∀ i, log (p i).val / log R ∈ Icc (A i) (B i)
       then ∏ i, 1 / ((p i).val : ℝ) else 0) =
      ∏ i, if log (p i).val / log R ∈ Icc (A i) (B i)
        then 1 / ((p i).val : ℝ) else 0 := by
    rw [Fintype.prod_ite_zero]
    split_ifs <;> rfl
  simp_rw [hi]
  rw [← Fintype.prod_sum (fun i (p : primeSlabPrimes R) =>
    if log p.val / log R ∈ Icc (A i) (B i) then 1 / (p.val : ℝ) else 0)]
  exact prod_congr rfl (fun i _ => primeRectangle_coordinate_sum hR (hA i) (hB i))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPrimeRectangleProduct

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

theorem primeRectangle_product_difference (n : ℕ) (a b : Fin n → ℝ)
    (M e : ℝ) (hM : 0 ≤ M) (he : 0 ≤ e)
    (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M)
    (hd : ∀ i, |a i - b i| ≤ e) :
    |(∏ i, a i) - ∏ i, b i| ≤ (n : ℝ) * e * M ^ (n - 1) := by
  induction n with
  | zero => simp [Fin.prod_univ_zero]
  | succ k ih =>
    have hp : |∏ i : Fin k, a i.succ| ≤ M ^ k := by
      rw [Finset.abs_prod]
      simpa using (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin k)))
        (fun i _ => abs_nonneg (a i.succ)) (fun i _ => ha i.succ))
    have ht := ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) (fun i => hd i.succ)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hid : a 0 * (∏ i : Fin k, a i.succ) - b 0 * (∏ i : Fin k, b i.succ) =
        (a 0 - b 0) * (∏ i : Fin k, a i.succ) +
        b 0 * ((∏ i : Fin k, a i.succ) - ∏ i : Fin k, b i.succ) := by ring
    rw [hid]
    calc
      _ ≤ |a 0 - b 0| * |∏ i : Fin k, a i.succ| +
          |b 0| * |(∏ i : Fin k, a i.succ) - ∏ i : Fin k, b i.succ| := by
        simpa only [abs_mul] using abs_add_le
          ((a 0 - b 0) * (∏ i : Fin k, a i.succ))
          (b 0 * ((∏ i : Fin k, a i.succ) - ∏ i : Fin k, b i.succ))
      _ ≤ e * M ^ k + M * ((k : ℝ) * e * M ^ (k - 1)) := by
        exact add_le_add (mul_le_mul (hd 0) hp (abs_nonneg _) he)
          (mul_le_mul (hb 0) ht (abs_nonneg _) hM)
      _ = _ := by
        cases k with
        | zero => simp
        | succ k => simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]; ring

theorem primeRectangle_discrepancy {n : ℕ} {R : ℝ}
    (hR : 1 < R) (hs : primeOrderedMertensStart ≤ R ^ (1 / 10 : ℝ))
    (A B : Fin n → ℝ) (hA : ∀ i, 1 / 10 ≤ A i)
    (hAB : ∀ i, A i ≤ B i) (hB : ∀ i, B i ≤ 1 / 2) :
    |primeRectangleMass R A B - ∏ i, ∫ t in A i..B i, 1 / t| ≤
      (n : ℝ) * primeOrderedDiscrepancy R *
        (4 + primeOrderedDiscrepancy R) ^ (n - 1) := by
  rw [primeRectangle_factorization hR A B hA hB]
  have he := primeOrderedDiscrepancy_nonneg hR
  apply primeRectangle_product_difference n _ _ _ _ (by linarith) he
  · intro i
    rw [abs_of_nonneg (sum_nonneg (fun p _ => by positivity))]
    exact primeSlab_interval_mass hR hs (hA i) (hAB i) (hB i)
  · intro i
    have hi := primeOrdered_exponent_density_bounds (hA i) (hAB i) (hB i)
    rw [abs_of_nonneg hi.1]
    linarith [hi.2]
  · intro i
    exact primeOrdered_reciprocal_Icc_uniform_bound hR hs (hA i) (hAB i) (hB i)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPrimeRectangleUniform

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

theorem primeRectangle_error_tendsto (n : ℕ) :
    Tendsto (fun R : ℝ => (n : ℝ) * primeOrderedDiscrepancy R *
      (4 + primeOrderedDiscrepancy R) ^ (n - 1)) atTop (𝓝 0) := by
  have h := (primeOrderedDiscrepancy_tendsto.const_mul (n : ℝ)).mul
    (((tendsto_const_nhds (x := (4 : ℝ))).add primeOrderedDiscrepancy_tendsto).pow (n - 1))
  simpa only [mul_zero, zero_mul, add_zero] using h

theorem primeRectangle_uniform (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ A B : Fin n → ℝ,
      (∀ i, 1 / 10 ≤ A i) → (∀ i, A i ≤ B i) → (∀ i, B i ≤ 1 / 2) →
      |primeRectangleMass R A B - ∏ i, ∫ t in A i..B i, 1 / t| < ε := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually
      (eventually_ge_atTop primeOrderedMertensStart),
    (primeRectangle_error_tendsto n).eventually (gt_mem_nhds hε)] with R hR hs he
  intro A B hA hAB hB
  exact (primeRectangle_discrepancy hR hs A B hA hAB hB).trans_lt he

theorem primeRectangle_uniform_threshold (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R0 : ℝ, 1 < R0 ∧ ∀ R : ℝ, R0 ≤ R → ∀ A B : Fin n → ℝ,
      (∀ i, 1 / 10 ≤ A i) → (∀ i, A i ≤ B i) → (∀ i, B i ≤ 1 / 2) →
      |primeRectangleMass R A B - ∏ i, ∫ t in A i..B i, 1 / t| < ε := by
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 (primeRectangle_uniform n ε hε)
  refine ⟨max R0 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro R hR
  exact hR0 R ((le_max_left _ _).trans hR)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalContinuousCube

namespace Wu2008DoubleSieve

open Set MeasureTheory

open scoped BigOperators

noncomputable def continuousCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ => Icc (1 / 10 : ℝ) (1 / 2))

noncomputable def continuousDensity {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  ∏ i, 1 / t i

theorem continuousCube_measurable (n : ℕ) : MeasurableSet (continuousCube n) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)

theorem continuousDensity_nonneg {n : ℕ} {t : Fin n → ℝ}
    (ht : t ∈ continuousCube n) : 0 ≤ continuousDensity t := by
  apply Finset.prod_nonneg
  intro i _
  exact div_nonneg zero_le_one (le_trans (by norm_num) (ht i (Set.mem_univ i)).1)

theorem continuousDensity_pos {n : ℕ} {t : Fin n → ℝ}
    (ht : t ∈ continuousCube n) : 0 < continuousDensity t := by
  apply Finset.prod_pos
  intro i _
  apply div_pos zero_lt_one
  have hi := (ht i (Set.mem_univ i)).1
  linarith

theorem continuousReciprocal_integrable {A B : ℝ} (hA : 1 / 10 ≤ A) :
    IntegrableOn (fun t : ℝ => 1 / t) (Icc A B) := by
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (by linarith [ht.1]))

theorem continuousDensity_integrable (n : ℕ) :
    IntegrableOn (continuousDensity (n := n)) (continuousCube n) := by
  change Integrable _ ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict _)
  rw [continuousCube, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (fun _ => continuousReciprocal_integrable (le_refl _))

theorem continuousDensity_mul_integrable {n : ℕ} {g : (Fin n → ℝ) → ℝ} {K : ℝ}
    (hg : Measurable g) (hK : ∀ t ∈ continuousCube n, ‖g t‖ ≤ K) :
    IntegrableOn (fun t => g t * continuousDensity t) (continuousCube n) := by
  apply (continuousDensity_integrable n).bdd_mul hg.aestronglyMeasurable
  exact (ae_restrict_mem (continuousCube_measurable n)).mono (fun t ht => hK t ht)

end Wu2008DoubleSieve

end
