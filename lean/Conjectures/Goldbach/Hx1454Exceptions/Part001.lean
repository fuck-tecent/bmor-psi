import Conjectures.Goldbach.Hx1454Exceptions.Part000

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.RankinTail -/
section
namespace HXEX19

open GoldbachDensity Finset Filter

private theorem enlarge_support (n : ℕ) {P M : ℕ} (hPM : P ≤ M) :
    truncatedSingular n P = ∑ s ∈ (primesThrough M).powerset,
      if modulusOf s ≤ P then localProduct n s else 0 := by
  have hsub : primesThrough P ⊆ primesThrough M :=
    filter_subset_filter _ (range_mono (Nat.succ_le_succ hPM))
  unfold truncatedSingular
  apply sum_subset (powerset_mono.mpr hsub)
  intro s hs hout
  refine ite_eq_right fun hq => hout (mem_powerset.mpr ?_)
  have hprime : ∀ p ∈ s, Nat.Prime p :=
    fun _ hp => (mem_filter.mp (mem_powerset.mp hs hp)).2
  have he : (modulusOf s).primeFactors = s := Nat.primeFactors_prod hprime
  intro p hp
  have hle : p ≤ modulusOf s := Nat.le_of_mem_primeFactors (by rwa [he])
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans hq)), hprime p hp⟩

private theorem weighted_support_sum (n P : ℕ) (r : ℝ) :
    (∑ s ∈ (primesThrough P).powerset, (modulusOf s : ℝ) ^ r * |localProduct n s|) =
      ∏ p ∈ primesThrough P, (1 + (p : ℝ) ^ r * |localTerm n p|) := by
  rw [prod_one_add]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, Real.finsetProd_rpow s (fun p : ℕ => (p : ℝ))
    (fun p _ => Nat.cast_nonneg p), modulusOf, localProduct, Nat.cast_prod, abs_prod]

private theorem weighted_divisor {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p| ≤ 3 := by
  have h₂ : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  have hpow : (p : ℝ) ^ (3 / 4 : ℝ) ≤ p :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (p : ℝ))
      (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  rw [localTerm, ite_eq_left hd, abs_of_pos (one_div_pos.mpr hpos), mul_one_div]
  have hle := (div_le_iff₀ hpos).mpr (show (p : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (p - 1) by linarith)
  linarith

private theorem weighted_nondivisor {n p : ℕ} (hp : p.Prime) (hd : ¬ p ∣ n) :
    (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p| ≤ 4 * (p : ℝ) ^ (-(5 / 4) : ℝ) := by
  have h₂ : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h₀ : 0 < (p : ℝ) := by linarith
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  have hpow : (p : ℝ) ^ (-(5 / 4) : ℝ) = (p : ℝ) ^ (3 / 4 : ℝ) / (p : ℝ) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_sub h₀]
    norm_num
  rw [hpow, localTerm, ite_eq_right hd, abs_div, abs_neg, abs_one,
    abs_of_nonneg (sq_nonneg _), mul_one_div, mul_div_assoc']
  apply (div_le_div_iff₀ (sq_pos_of_pos hpos) (sq_pos_of_pos h₀)).mpr
  have hs : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (by linarith : 0 ≤ 3 * (p : ℝ) - 2)]
  rw [mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

private theorem divisor_factors {ε : ℝ} (he : 0 < ε) {K n : ℕ}
    (hK : ∀ p : ℕ, K ≤ p → 3 ≤ (p : ℝ) ^ ε) (hn : 0 < n)
    (D : Finset ℕ) (hD : D ⊆ n.primeFactors) :
    (∏ _p ∈ D, (3 : ℝ)) ≤ 3 ^ K * (n : ℝ) ^ ε := by
  let L := D.filter (fun p => ¬ p < K)
  have hL : L ⊆ n.primeFactors := (filter_subset ..).trans hD
  have hprod : (∏ p ∈ L, p) ≤ n := Nat.le_of_dvd hn
    ((prod_dvd_prod_of_subset _ _ id hL).trans (Nat.prod_primeFactors_dvd n))
  rw [← prod_filter_mul_prod_filter_not D (fun p => p < K)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    simpa using card_le_card (show D.filter (fun p => p < K) ⊆ range K from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  · calc
      _ ≤ ∏ p ∈ L, (p : ℝ) ^ ε :=
        prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => hK p (le_of_not_gt (mem_filter.mp hp).2)
      _ = ((∏ p ∈ L, p : ℕ) : ℝ) ^ ε := by
        rw [Nat.cast_prod, Real.finsetProd_rpow L (fun p : ℕ => (p : ℝ))
          (fun p _ => Nat.cast_nonneg p)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hprod) he.le

private theorem rankin_sum {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ), 0 < n →
      (∑ s ∈ (primesThrough M).powerset,
        (modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s|) ≤ C * (n : ℝ) ^ ε := by
  have htop := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htop.eventually_ge_atTop 3)
  let f := fun p : ℕ => 4 * (p : ℝ) ^ (-(5 / 4) : ℝ)
  have hf : Summable f :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)).mul_left 4
  let A := ∑' p, f p
  refine ⟨3 ^ K * Real.exp A, by positivity, ?_⟩
  intro n M hn
  let D := (primesThrough M).filter (fun p => p ∣ n)
  let U := (primesThrough M).filter (fun p => ¬ p ∣ n)
  have hD : D ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpm, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hpm).2, hd, hn.ne'⟩
  let g := fun p : ℕ => 1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p|
  have hg (p : ℕ) : 0 ≤ g p := by
    unfold g
    positivity
  have hd : (∏ p ∈ D, g p) ≤ 3 ^ K * (n : ℝ) ^ ε := by
    refine le_trans ?_ (divisor_factors he hK hn D hD)
    apply prod_le_prod₀ (fun p _ => hg p)
    intro p hp
    obtain ⟨hpm, hdiv⟩ := mem_filter.mp hp
    exact weighted_divisor (mem_filter.mp hpm).2 hdiv
  have hu : (∏ p ∈ U, g p) ≤ Real.exp A := by
    calc
      _ ≤ ∏ p ∈ U, Real.exp (f p) := by
        apply prod_le_prod₀ (fun p _ => hg p)
        intro p hp
        obtain ⟨hpm, hdiv⟩ := mem_filter.mp hp
        refine (add_le_add le_rfl (weighted_nondivisor (mem_filter.mp hpm).2 hdiv)).trans ?_
        exact (add_comm (1 : ℝ) (f p)).le.trans (Real.add_one_le_exp (f p))
      _ ≤ _ := by
        rw [← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        apply hf.sum_le_tsum U
        intro p _
        unfold f
        positivity
  rw [weighted_support_sum, ← prod_filter_mul_prod_filter_not (primesThrough M) (fun p => p ∣ n)]
  exact (mul_le_mul hd hu (prod_nonneg fun p _ => hg p) (by positivity)).trans_eq
    (mul_right_comm _ _ _)

private theorem finite_tail (n : ℕ) {P M : ℕ} (hPM : P ≤ M) :
    (P : ℝ) ^ (3 / 4 : ℝ) * |truncatedSingular n M - truncatedSingular n P| ≤
      ∑ s ∈ (primesThrough M).powerset,
        (modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s| := by
  rw [enlarge_support n hPM, truncatedSingular, ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  by_cases h : modulusOf s ≤ P
  · rw [ite_eq_left h, ite_eq_left (h.trans hPM), sub_self, abs_zero, mul_zero]
    positivity
  rw [ite_eq_right h, sub_zero]
  split_ifs
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (not_le.mp h).le) (by norm_num))
      (abs_nonneg _)
  · rw [abs_zero, mul_zero]
    positivity

theorem rankin_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ), 0 < n → 0 < P →
      |truncatedSingular n P| ≤ C * (n : ℝ) ^ (1 / 16 : ℝ) ∧
      |singularSeries n - truncatedSingular n P| ≤
        C * (n : ℝ) ^ (1 / 16 : ℝ) / (P : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := rankin_sum (by norm_num : (0 : ℝ) < 1 / 16)
  refine ⟨C, hC, ?_⟩
  intro n P hn hP
  constructor
  · unfold truncatedSingular
    refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (hbound n P hn))
    apply sum_le_sum
    intro s hs
    split_ifs
    · have hpos : 1 ≤ modulusOf s := prod_pos fun p hp =>
        (mem_filter.mp (mem_powerset.mp hs hp)).2.pos
      exact le_mul_of_one_le_left (abs_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast hpos) (by norm_num))
    · rw [abs_zero]
      positivity
  · apply le_of_tendsto ((truncatedSingular_tendsto hn).sub_const (truncatedSingular n P)).abs
    filter_upwards [eventually_ge_atTop P] with M hM
    exact (le_div_iff₀' (by positivity : 0 < (P : ℝ) ^ (3 / 4 : ℝ))).mpr
      ((finite_tail n hM).trans (hbound n M hn))

end HXEX19
end

/- Goldbach19.ModelError -/
section
namespace HXEX19

open GoldbachDensity Finset

lemma scale_square (X : ℕ) : X ≤ (⌊Real.sqrt (4 * (X : ℝ))⌋₊) ^ 2 := by
  by_cases h : X = 0
  · simp [h]
  have hX : (1 : ℝ) ≤ X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hs : 2 ≤ Real.sqrt (4 * (X : ℝ)) :=
    Real.le_sqrt_of_sq_le (by linarith only [hX])
  have hf := Nat.lt_floor_add_one (Real.sqrt (4 * (X : ℝ)))
  have hhalf : Real.sqrt (4 * (X : ℝ)) / 2 ≤ (⌊Real.sqrt (4 * (X : ℝ))⌋₊ : ℝ) := by
    linarith only [hs, hf]
  have hsq := pow_le_pow_left₀ (by positivity) hhalf 2
  rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
  exact_mod_cast (show (X : ℝ) ≤ (⌊Real.sqrt (4 * (X : ℝ))⌋₊ : ℝ) ^ 2 by
    linarith only [hsq])

private lemma model_error_pointwise {X P n : ℕ} {C : ℝ} (hC : 0 < C)
    (hX : 0 < X) (hP : 0 < P) (hXP : X ≤ P ^ 2) (hn : n ≤ 2 * X)
    (hT : |truncatedSingular n P| ≤ C * (n : ℝ) ^ (1 / 16 : ℝ))
    (hR : |singularSeries n - truncatedSingular n P| ≤
      C * (n : ℝ) ^ (1 / 16 : ℝ) / (P : ℝ) ^ (3 / 4 : ℝ)) :
    |((n : ℝ) - 1) * truncatedSingular n P - (n : ℝ) * singularSeries n| ≤
      6 * C * (X : ℝ) ^ (11 / 16 : ℝ) := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X from hX)
  have hn' : (n : ℝ) ≤ 2 * X := by exact_mod_cast hn
  have hcut : (X : ℝ) ^ (3 / 8 : ℝ) ≤ (P : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      _ ≤ ((P : ℝ) ^ 2) ^ (3 / 8 : ℝ) :=
        Real.rpow_le_rpow hx.le (by exact_mod_cast hXP) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg P)]
        congr 1
        norm_num
  have htwo : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 16 : ℝ) ≤ 1)
  have hg : C * (n : ℝ) ^ (1 / 16 : ℝ) ≤ 2 * C * (X : ℝ) ^ (1 / 16 : ℝ) := by
    calc
      _ ≤ C * (2 * (X : ℝ)) ^ (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hn'
          (by norm_num)) hC.le
      _ ≤ C * (2 * (X : ℝ) ^ (1 / 16 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hx.le]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo
          (by positivity)) hC.le
      _ = _ := by ring
  have htr : |truncatedSingular n P| ≤ 2 * C * (X : ℝ) ^ (11 / 16 : ℝ) :=
    (hT.trans hg).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity))
  have htail : (n : ℝ) * |singularSeries n - truncatedSingular n P| ≤
      4 * C * (X : ℝ) ^ (11 / 16 : ℝ) := by
    refine (mul_le_mul hn' hR (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ 2 * (X : ℝ) * (2 * C * (X : ℝ) ^ (1 / 16 : ℝ)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 4 * C * (X : ℝ) ^ (11 / 16 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) := by
        rw [mul_assoc (4 * C), ← Real.rpow_add hx,
          show (11 / 16 : ℝ) + 3 / 8 = 1 + 1 / 16 by norm_num, Real.rpow_add hx,
          Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcut (by positivity)
  calc
    _ = |(n : ℝ) * (singularSeries n - truncatedSingular n P) + truncatedSingular n P| := by
      rw [abs_sub_comm]
      congr 1
      ring
    _ ≤ |(n : ℝ) * (singularSeries n - truncatedSingular n P)| +
        |truncatedSingular n P| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      linarith only [htail, htr]

theorem model_error_of_tail
    (ht : ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ), 0 < n → 0 < P →
      |truncatedSingular n P| ≤ C * (n : ℝ) ^ (1 / 16 : ℝ) ∧
      |singularSeries n - truncatedSingular n P| ≤
        C * (n : ℝ) ^ (1 / 16 : ℝ) / (P : ℝ) ^ (3 / 4 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X P : ℕ), 0 < X → X ≤ P ^ 2 →
      ∑ n ∈ Ioc X (2 * X),
        (((n : ℝ) - 1) * truncatedSingular n P - (n : ℝ) * singularSeries n) ^ 2 ≤
            K * (X : ℝ) ^ (19 / 8 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := ht
  refine ⟨(6 * C) ^ 2, by positivity, ?_⟩
  intro X P hX hXP
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hP : 0 < P := by
    apply Nat.pos_of_ne_zero
    intro he
    have hp := hX.trans_le hXP
    simp [he] at hp
  calc
    _ ≤ ∑ _n ∈ Ioc X (2 * X), (6 * C * (X : ℝ) ^ (11 / 16 : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hnx, hn2⟩ := mem_Ioc.mp hn
      obtain ⟨hT, hR⟩ := hb n P (hX.trans hnx) hP
      have h := model_error_pointwise hC hX hP hXP hn2 hT hR
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
    _ = (X : ℝ) * (6 * C * (X : ℝ) ^ (11 / 16 : ℝ)) ^ 2 := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2 * X - X = X by omega]
    _ = _ := by
      rw [mul_pow (6 * C), ← Real.rpow_mul_natCast hx.le,
        show (19 / 8 : ℝ) = 1 + (11 / 16 : ℝ) * (↑(2 : ℕ) : ℝ) by norm_num,
        Real.rpow_add hx, Real.rpow_one]
      ring

end HXEX19
end

/- Goldbach19.FareyTransfer -/
section
namespace HXEX19.ExtendedModel

open Finset MeasureTheory AddCircle ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem coefficient_error :
    ∃ K : ℝ, 0 < K ∧ ∀ (X P : ℕ), 0 < X → X ≤ P ^ 2 → ∀ w, Flat X w →
      ∑ n ∈ Ioc X (2 * X),
        ‖fourierCoeff (model w P) (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ)‖ ^ 2 ≤
          K * (X : ℝ) ^ (19 / 8 : ℝ) := by
  obtain ⟨K, hK, hb⟩ := model_error_of_tail rankin_tail
  refine ⟨K, hK, fun X P hX hXP w hw => le_trans (le_of_eq ?_) (hb X P hX hXP)⟩
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hnx, hn2⟩ := mem_Ioc.mp hn
  rw [model_coeff hw (hX.trans hnx) hn2, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

noncomputable def order (X : ℕ) := ⌊Real.sqrt (4 * (X : ℝ))⌋₊

structure Cutoff (ψ : ℝ → ℝ) : Prop where
  one : ∀ t, 0 ≤ t → t ≤ 1 / 2 → ψ t = 1
  zero : ∀ t, 1 ≤ t → ψ t = 0

noncomputable def weights (ψ : ℝ → ℝ) (X j : ℕ) : ℂ :=
  if j = 0 then 0 else (ψ ((j : ℝ) / (4 * X)) : ℂ)

noncomputable def primeWeights (ψ : ℝ → ℝ) (X j : ℕ) : ℂ :=
  (vonMangoldt j : ℂ) * weights ψ X j

variable {ψ : ℝ → ℝ} {X : ℕ}

private theorem weights_vanish (hψ : Cutoff ψ) (hX : 0 < X) (j : ℕ)
    (hj : j ∉ range (4 * X)) : weights ψ X j = 0 := by
  have hx : 0 < (4 : ℝ) * X := by positivity
  have hh : (4 : ℝ) * X ≤ j := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hj))
  simp [weights, hψ.zero _ ((one_le_div hx).mpr hh)]

theorem weights_flat (hψ : Cutoff ψ) (hX : 0 < X) : Flat X (weights ψ X) := by
  constructor
  · apply summable_of_ne_finset_zero (s := range (4 * X))
    intro j hj
    rw [weights_vanish hψ hX j hj, norm_zero]
  · simp [weights]
  · intro j hj hj2
    have hh : (j : ℝ) ≤ 2 * X := by exact_mod_cast hj2
    have hhalf : (j : ℝ) / (4 * X) ≤ 1 / 2 :=
      (div_le_iff₀ (by positivity : 0 < (4 : ℝ) * X)).mpr (by linarith)
    simp [weights, hj.ne', hψ.one _ (by positivity) hhalf]

theorem primeWeights_summable (hψ : Cutoff ψ) (hX : 0 < X) :
    Summable fun j => ‖primeWeights ψ X j‖ := by
  apply summable_of_ne_finset_zero (s := range (4 * X))
  intro j hj
  simp [primeWeights, weights_vanish hψ hX j hj]

theorem primeWeights_flat (hψ : Cutoff ψ) (hX : 0 < X) (j : ℕ) (hj : j ≤ 2 * X) :
    primeWeights ψ X j = (vonMangoldt j : ℂ) := by
  by_cases h : j = 0
  · simp [h, primeWeights]
  · rw [primeWeights, (weights_flat hψ hX).one _ (Nat.pos_of_ne_zero h) hj, mul_one]

noncomputable def localModel (ψ : ℝ → ℝ) (X : ℕ)
    (cell : AddCircle (1 : ℝ) → ℕ × ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  (((moebius (cell t).1 : ℤ) : ℂ) / ((cell t).1.totient : ℂ)) *
    positiveFrequencySeries (weights ψ X) (t - (arcCenter (cell t) : AddCircle (1 : ℝ)))

noncomputable def discrepancy (ψ : ℝ → ℝ) (X : ℕ)
    (cell : AddCircle (1 : ℝ) → ℕ × ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  positiveFrequencySeries (primeWeights ψ X) t - localModel ψ X cell t

def ThreeMoments (ψ : ℝ → ℝ) (X : ℕ) (cell : AddCircle (1 : ℝ) → ℕ × ℕ)
    (B : ℝ) : Prop :=
  let D := discrepancy ψ X cell
  let M := localModel ψ X cell
  let G := model (weights ψ X) (order X)
  MemLp (fun t => D t ^ 2) 2 haarAddCircle ∧
  MemLp (fun t => M t * D t) 2 haarAddCircle ∧
  MemLp (fun t => M t ^ 2 - G t) 2 haarAddCircle ∧
  (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤ B ∧
  (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) ≤ B ∧
  (∫ t, ‖M t ^ 2 - G t‖ ^ 2 ∂haarAddCircle) ≤ B

theorem finite_transfer :
    ∃ K : ℝ, 0 < K ∧ ∀ (ψ : ℝ → ℝ), Cutoff ψ → ∀ X : ℕ, 0 < X →
      ∀ cell B, ThreeMoments ψ X cell B →
        ∑ n ∈ Ioc X (2 * X), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
          5 * (4 * B + K * (X : ℝ) ^ (19 / 8 : ℝ)) := by
  obtain ⟨K, hK, hcoeff⟩ := coefficient_error
  refine ⟨K, hK, ?_⟩
  intro ψ hψ X hX cell B h
  let D := discrepancy ψ X cell
  let M := localModel ψ X cell
  let G := model (weights ψ X) (order X)
  have split (t) : positiveFrequencySeries (primeWeights ψ X) t = D t + M t :=
    (sub_add_cancel _ _).symm
  obtain ⟨hD, hMix, hRest, h₁, h₂, h₃⟩ := h
  have hw := weights_flat hψ hX
  have h₄ := hcoeff X (order X) hX (scale_square X) _ hw
  apply (FourierTransfer.dyadic_fourier_bound X _ (primeWeights_summable hψ hX)
    (primeWeights_flat hψ hX) D M G split hD hMix hRest (model_integrable hw _)).trans
  dsimp only [D, M, G]
  linarith only [h₁, h₂, h₃, h₄]

def MomentInput (ψ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∃ cell,
    ThreeMoments ψ X cell (A * (X : ℝ) ^ (19 / 8 + ε))

theorem mean_square_of_three_moments (hψ : Cutoff ψ) {ε : ℝ} (hε : 0 < ε)
    (h : MomentInput ψ ε) :
    ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Ioc X (2 * X), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
        A * (X : ℝ) ^ (19 / 8 + ε) := by
  obtain ⟨K, hK, htransfer⟩ := finite_transfer
  obtain ⟨A, N, hb⟩ := h
  refine ⟨5 * (4 * A + K), max 1 N, ?_⟩
  intro X hX
  obtain ⟨hx, hn⟩ := max_le_iff.mp hX
  obtain ⟨cell, hc⟩ := hb X hn
  apply (htransfer ψ hψ X hx cell _ hc).trans
  have hp : (X : ℝ) ^ (19 / 8 : ℝ) ≤ (X : ℝ) ^ (19 / 8 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hp hK.le]

theorem exceptionalCount_of_three_moments (hψ : Cutoff ψ) {ε : ℝ} (hε : 0 < ε)
    (h : MomentInput ψ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε) :=
  exceptionalCount_of_meanSquare19_8 hε (mean_square_of_three_moments hψ hε h)

end HXEX19.ExtendedModel
end
