import Mathlib
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.SmoothNumbers
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.EfficientDifferencingPrep

/-!
# Wooley (1992) Efficient Differencing: Auxiliary Machinery and Terminal Bound

This module provides:
1. Integral Hölder, Cauchy-Schwarz, and finite-sum AM-GM / continuity / integral-sum helpers.
2. `psiVal`, `psiDerivNat`, `auxExpSum`, `auxMeanValue`, and `smoothMeanValue_le_auxMeanValue_nil`.
3. `friablePart` / `coprimePart` decomposition and `coprimeAuxExpSum` monotonicity.
4. `fixed_mu_congruence_bound`: the non-singular root congruence step modulo `m^k`.
5. `card_list_prod_eq_le_divisors_pow` and `auxMeanValue_terminal` at depth `k`.
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound

open scoped BigOperators
open Real

/-! ## Part 1: Continuity, Integral, and Finite-Sum Helpers -/

theorem continuous_finset_sum_complex {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun α => ∑ i ∈ S, f i α) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have h1 : (fun α => ∑ i ∈ insert a t, f i α) = fun α => f a α + ∑ i ∈ t, f i α := by
      ext α; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem continuous_finset_sum_real {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun α => ∑ i ∈ S, f i α) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have h1 : (fun α => ∑ i ∈ insert a t, f i α) = fun α => f a α + ∑ i ∈ t, f i α := by
      ext α; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem continuous_finset_prod_complex {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun α => ∏ i ∈ S, f i α) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have h1 : (fun α => ∏ i ∈ insert a t, f i α) = fun α => f a α * ∏ i ∈ t, f i α := by
      ext α; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem continuous_finset_prod_real {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun α => ∏ i ∈ S, f i α) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have h1 : (fun α => ∏ i ∈ insert a t, f i α) = fun α => f a α * ∏ i ∈ t, f i α := by
      ext α; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem intervalIntegral_finset_sum_real {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    (∫ α in (0 : ℝ)..1, ∑ i ∈ S, f i α) = ∑ i ∈ S, ∫ α in (0 : ℝ)..1, f i α := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have h1 : (fun α => ∑ i ∈ insert a t, f i α) = fun α => f a α + ∑ i ∈ t, f i α := by
      ext α; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha,
      intervalIntegral.integral_add ((hf a (Finset.mem_insert_self a t)).intervalIntegrable _ _)
        ((continuous_finset_sum_real t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))).intervalIntegrable _ _),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Interval integral of a continuous non-negative function is zero iff the function vanishes on
`[0, 1]`. -/
private lemma eq_zero_of_integral_eq_zero_Icc {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    (h0 : (∫ x in (0 : ℝ)..1, f x) = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  have hcont : ContinuousAt f x := hf.continuousAt
  rcases Metric.continuousAt_iff.mp hcont (f x / 2) (half_pos hpos) with ⟨δ, hδ, hball⟩
  set a := max (0 : ℝ) (x - δ / 2)
  set b := min (1 : ℝ) (x + δ / 2)
  have hab : a < b := by
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    simp only [a, b, lt_min_iff, max_lt_iff]
    constructor <;> constructor <;> linarith
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hsub : ∀ t ∈ Set.Icc a b, f x / 2 ≤ f t := by
    intro t ht
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_lt]
      have hta : x - δ / 2 ≤ t := le_trans (le_max_right _ _) ht.1
      have htb : t ≤ x + δ / 2 := le_trans ht.2 (min_le_right _ _)
      constructor <;> linarith
    have hft := hball hdist
    rw [Real.dist_eq, abs_lt] at hft
    linarith
  have hint_pos : 0 < ∫ t in a..b, f t := by
    have hconst : (∫ _t in a..b, f x / 2) ≤ ∫ t in a..b, f t := by
      refine intervalIntegral.integral_mono_on (le_of_lt hab)
        (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) hsub
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
    have hprod : 0 < (b - a) * (f x / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
    linarith
  have hsplit1 : (∫ t in (0 : ℝ)..1, f t) = (∫ t in (0 : ℝ)..a, f t) + (∫ t in a..1, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hsplit2 : (∫ t in a..1, f t) = (∫ t in a..b, f t) + (∫ t in b..1, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..a, f t :=
    intervalIntegral.integral_nonneg ha0
      (fun t ht => hnn t ⟨ht.1, le_trans ht.2 (le_trans (le_of_lt hab) hb1)⟩)
  have hnn2 : 0 ≤ ∫ t in b..1, f t :=
    intervalIntegral.integral_nonneg hb1
      (fun t ht => hnn t ⟨le_trans (le_trans ha0 (le_of_lt hab)) ht.1, ht.2⟩)
  linarith

/-- Hölder's inequality on `[0, 1]` for continuous non-negative functions. -/
theorem integral_mul_le_rpow_mul_rpow {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    (∫ x in (0 : ℝ)..1, f x * g x) ≤
      (∫ x in (0 : ℝ)..1, (f x) ^ p) ^ (1 / p) *
        (∫ x in (0 : ℝ)..1, (g x) ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hfp_cont : Continuous (fun x => (f x) ^ p) :=
    hf.rpow_const (fun _ => Or.inr (le_of_lt hp0))
  have hgq_cont : Continuous (fun x => (g x) ^ q) :=
    hg.rpow_const (fun _ => Or.inr (le_of_lt hq0))
  set If := ∫ x in (0 : ℝ)..1, (f x) ^ p
  set Ig := ∫ x in (0 : ℝ)..1, (g x) ^ q
  have hIf0 : 0 ≤ If := intervalIntegral.integral_nonneg zero_le_one (fun x _ => rpow_nonneg (hf0 x) p)
  have hIg0 : 0 ≤ Ig := intervalIntegral.integral_nonneg zero_le_one (fun x _ => rpow_nonneg (hg0 x) q)
  by_cases hIfz : If = 0
  · have hf_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0 := by
      intro x hx
      have hpow0 : (f x) ^ p = 0 :=
        eq_zero_of_integral_eq_zero_Icc hfp_cont (fun t _ => rpow_nonneg (hf0 t) p) hIfz x hx
      by_contra hne
      have hpos : 0 < f x := lt_of_le_of_ne (hf0 x) (Ne.symm hne)
      exact ne_of_gt (rpow_pos_of_pos hpos p) hpow0
    have hfg0 : (∫ x in (0 : ℝ)..1, f x * g x) = 0 := by
      rw [show (∫ x in (0 : ℝ)..1, f x * g x) = ∫ _x in (0 : ℝ)..1, (0 : ℝ) from
        intervalIntegral.integral_congr (fun x hx => by
          rw [Set.uIcc_of_le zero_le_one] at hx
          simp [hf_zero x hx])]
      simp
    rw [hfg0]
    exact mul_nonneg (rpow_nonneg hIf0 _) (rpow_nonneg hIg0 _)
  · by_cases hIgz : Ig = 0
    · have hg_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = 0 := by
        intro x hx
        have hpow0 : (g x) ^ q = 0 :=
          eq_zero_of_integral_eq_zero_Icc hgq_cont (fun t _ => rpow_nonneg (hg0 t) q) hIgz x hx
        by_contra hne
        have hpos : 0 < g x := lt_of_le_of_ne (hg0 x) (Ne.symm hne)
        exact ne_of_gt (rpow_pos_of_pos hpos q) hpow0
      have hfg0 : (∫ x in (0 : ℝ)..1, f x * g x) = 0 := by
        rw [show (∫ x in (0 : ℝ)..1, f x * g x) = ∫ _x in (0 : ℝ)..1, (0 : ℝ) from
          intervalIntegral.integral_congr (fun x hx => by
            rw [Set.uIcc_of_le zero_le_one] at hx
            simp [hg_zero x hx])]
        simp
      rw [hfg0]
      exact mul_nonneg (rpow_nonneg hIf0 _) (rpow_nonneg hIg0 _)
    · have hIf_pos : 0 < If := lt_of_le_of_ne hIf0 (Ne.symm hIfz)
      have hIg_pos : 0 < Ig := lt_of_le_of_ne hIg0 (Ne.symm hIgz)
      set A := If ^ (1 / p)
      set B := Ig ^ (1 / q)
      have hA_pos : 0 < A := rpow_pos_of_pos hIf_pos _
      have hB_pos : 0 < B := rpow_pos_of_pos hIg_pos _
      have hAp : A ^ p = If := by
        dsimp only [A]
        rw [← rpow_mul (le_of_lt hIf_pos), one_div_mul_cancel (ne_of_gt hp0), rpow_one]
      have hBq : B ^ q = Ig := by
        dsimp only [B]
        rw [← rpow_mul (le_of_lt hIg_pos), one_div_mul_cancel (ne_of_gt hq0), rpow_one]
      have hconj : p.HolderConjugate q := by
        refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
        simpa [one_div] using hpq
      have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (f x / A) * (g x / B) ≤ (f x) ^ p / (p * If) + (g x) ^ q / (q * Ig) := by
        intro x _
        have hy := Real.young_inequality_of_nonneg (div_nonneg (hf0 x) (le_of_lt hA_pos))
          (div_nonneg (hg0 x) (le_of_lt hB_pos)) hconj
        rw [div_rpow (hf0 x) (le_of_lt hA_pos), div_rpow (hg0 x) (le_of_lt hB_pos),
          hAp, hBq] at hy
        calc (f x / A) * (g x / B)
            ≤ (f x) ^ p / If / p + (g x) ^ q / Ig / q := hy
          _ = (f x) ^ p / (p * If) + (g x) ^ q / (q * Ig) := by ring
      have hint_le : (∫ x in (0 : ℝ)..1, (f x / A) * (g x / B)) ≤
          ∫ x in (0 : ℝ)..1, ((f x) ^ p / (p * If) + (g x) ^ q / (q * Ig)) :=
        intervalIntegral.integral_mono_on zero_le_one
          (((hf.div_const A).mul (hg.div_const B)).intervalIntegrable _ _)
          (((hfp_cont.div_const _).add (hgq_cont.div_const _)).intervalIntegrable _ _) hpt
      have hlhs : (∫ x in (0 : ℝ)..1, (f x / A) * (g x / B)) =
          (∫ x in (0 : ℝ)..1, f x * g x) / (A * B) := by
        have hrew : ∀ x, (f x / A) * (g x / B) = (f x * g x) / (A * B) := fun x => by ring
        simp_rw [hrew]
        exact intervalIntegral.integral_div (A * B) (fun x => f x * g x)
      have hrhs : (∫ x in (0 : ℝ)..1, ((f x) ^ p / (p * If) + (g x) ^ q / (q * Ig))) = 1 := by
        rw [intervalIntegral.integral_add ((hfp_cont.div_const _).intervalIntegrable _ _)
          ((hgq_cont.div_const _).intervalIntegrable _ _),
          intervalIntegral.integral_div, intervalIntegral.integral_div]
        have h1 : If / (p * If) = 1 / p := by field_simp
        have h2 : Ig / (q * Ig) = 1 / q := by field_simp
        rw [h1, h2, hpq]
      rw [hlhs, hrhs] at hint_le
      exact (div_le_one (mul_pos hA_pos hB_pos)).mp hint_le

/-- Cauchy-Schwarz inequality on `[0, 1]` for continuous non-negative functions. -/
theorem integral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ x in (0 : ℝ)..1, f x * g x) ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
  have h := integral_mul_le_rpow_mul_rpow hf hg hf0 hg0
    (p := (2 : ℝ)) (q := (2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hsq : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x => Real.rpow_two x
  simp_rw [hsq] at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  exact h

/-- Finite Cauchy-Schwarz inequality for complex sums: `‖∑ f i‖^2 ≤ |S| * ∑ ‖f i‖^2`. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ S, f i‖ ≤ ∑ i ∈ S, ‖f i‖ := norm_sum_le S f
  have h2 : ‖∑ i ∈ S, f i‖ ^ 2 ≤ (∑ i ∈ S, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact le_trans h2 (sq_sum_le_card_mul_sum_sq)

/-- Weighted AM-GM for `s` non-negative reals: `∏_{i : Fin s} a i ≤ (1/s) * ∑_{i : Fin s} (a i)^s`. -/
theorem prod_le_div_sum_pow {s : ℕ} (hs : 1 ≤ s) (a : Fin s → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∏ i : Fin s, a i) ≤ (1 / (s : ℝ)) * ∑ i : Fin s, (a i) ^ s := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin s))
    (fun _ => (1 / (s : ℝ))) (fun i => (a i) ^ s)
    (fun _ _ => by positivity)
    (by simp [Finset.card_univ, ne_of_gt hs0])
    (fun i _ => pow_nonneg (ha i) s)
  have hlhs : (∏ i : Fin s, ((a i) ^ s) ^ (1 / (s : ℝ))) = ∏ i : Fin s, a i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i), mul_one_div_cancel (ne_of_gt hs0), Real.rpow_one]
  rw [hlhs, ← Finset.mul_sum] at hgm
  exact hgm

/-! ## Part 2: Auxiliary Exponential Sum and Mean Value -/

/-- Integer value of `wooleyPsiPoly k u` at `z : ℕ`. -/
noncomputable def psiVal (k : ℕ) (u : List (ℕ × ℕ)) (z : ℕ) : ℤ :=
  (wooleyPsiPoly k u).eval (z : ℤ)

/-- Natural-number absolute value of `(wooleyPsiPoly k u).derivative` at `z : ℕ`. -/
noncomputable def psiDerivNat (k : ℕ) (u : List (ℕ × ℕ)) (z : ℕ) : ℕ :=
  ((wooleyPsiPoly k u).derivative.eval (z : ℤ)).natAbs

/-- Auxiliary exponential sum over `u ∈ U` and `z ∈ [1, P]`. -/
noncomputable def auxExpSum (k P : ℕ) (U : Finset (List (ℕ × ℕ))) (α : ℝ) : ℂ :=
  ∑ u ∈ U, ∑ z ∈ Finset.Icc 1 P, eAdd (α * (psiVal k u z : ℝ))

/-- Continuity of `auxExpSum`. -/
theorem continuous_auxExpSum (k P : ℕ) (U : Finset (List (ℕ × ℕ))) :
    Continuous (auxExpSum k P U) := by
  unfold auxExpSum
  refine continuous_finset_sum_complex U _ (fun u _ =>
    continuous_finset_sum_complex (Finset.Icc 1 P) _ (fun z _ => continuous_eAdd_mul _))

/-- Auxiliary mean value `S_s(P, Q, R; Ψ; U) = ∫₀¹ |auxExpSum(α)|^2 * |f(α; Q, R)|^{2s} dα`. -/
noncomputable def auxMeanValue (k s P Q R : ℕ) (U : Finset (List (ℕ × ℕ))) : ℝ :=
  ∫ α in (0 : ℝ)..1, ‖auxExpSum k P U α‖ ^ 2 * ‖smoothWeylSum k Q R α‖ ^ (2 * s)

theorem auxMeanValue_nonneg (k s P Q R : ℕ) (U : Finset (List (ℕ × ℕ))) :
    0 ≤ auxMeanValue k s P Q R U := by
  unfold auxMeanValue
  exact intervalIntegral.integral_nonneg zero_le_one (fun α _ => by positivity)

/-- Combinatorial interpretation of `auxMeanValue`: counts solutions to
`Ψ(z, u) + ∑ x_i^k = Ψ(w, v) + ∑ y_i^k`. -/
theorem auxMeanValue_eq_card (k s P Q R : ℕ) (U : Finset (List (ℕ × ℕ))) :
    auxMeanValue k s P Q R U =
      ((((((U ×ˢ Finset.Icc 1 P) ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q R)) ×ˢ
          ((U ×ˢ Finset.Icc 1 P) ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q R))).filter
        (fun p =>
          psiVal k p.1.1.1 p.1.1.2 + (∑ i : Fin s, ((p.1.2 i) ^ k : ℤ)) =
          psiVal k p.2.1.1 p.2.1.2 + (∑ i : Fin s, ((p.2.2 i) ^ k : ℤ)))).card) : ℝ) := by
  unfold auxMeanValue
  let S := (U ×ˢ Finset.Icc 1 P) ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q R)
  let φ : ((List (ℕ × ℕ) × ℕ) × (Fin s → ℕ)) → ℤ :=
    fun t => psiVal k t.1.1 t.1.2 + ∑ i : Fin s, ((t.2 i) ^ k : ℤ)
  have hprod : ∀ α : ℝ,
      auxExpSum k P U α * (smoothWeylSum k Q R α) ^ s =
      ∑ t ∈ S, eAdd (α * (φ t : ℝ)) := by
    intro α
    rw [auxExpSum, smoothWeylSum_pow, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_product']
    have h1 : (∑ p ∈ U ×ˢ Finset.Icc 1 P,
        ∑ x ∈ Fintype.piFinset (fun _ : Fin s => smoothSet Q R),
          eAdd (α * (psiVal k p.1 p.2 : ℝ)) *
          eAdd (α * ((∑ i : Fin s, (x i) ^ k : ℕ) : ℝ))) =
        ∑ t ∈ S, eAdd (α * (φ t : ℝ)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← eAdd_add]
      congr 1
      dsimp only [φ]
      push_cast
      ring
    exact h1
  have hnorm : ∀ α : ℝ,
      ‖auxExpSum k P U α‖ ^ 2 * ‖smoothWeylSum k Q R α‖ ^ (2 * s) =
      ‖∑ t ∈ S, eAdd (α * (φ t : ℝ))‖ ^ 2 := by
    intro α
    rw [← hprod α, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm s 2]
  simp_rw [hnorm]
  exact integral_norm_sq_expSum S φ

/-- Base connection: `smoothMeanValue k (s + 1) P R ≤ auxMeanValue k s P P R {[]}`. -/
theorem smoothMeanValue_le_auxMeanValue_nil (k s P R : ℕ) :
    smoothMeanValue k (s + 1) P R ≤ auxMeanValue k s P P R {[]} := by
  rw [smoothMeanValue_eq_card, auxMeanValue_eq_card]
  have hcard :
      (((Fintype.piFinset (fun _ : Fin (s + 1) => smoothSet P R)) ×ˢ
        (Fintype.piFinset (fun _ : Fin (s + 1) => smoothSet P R))).filter
        (fun p => (∑ i : Fin (s + 1), ((p.1 i) ^ k : ℤ)) =
                  (∑ i : Fin (s + 1), ((p.2 i) ^ k : ℤ)))).card ≤
      ((((({[]} ×ˢ Finset.Icc 1 P) ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet P R)) ×ˢ
        (({[]} ×ˢ Finset.Icc 1 P) ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet P R))).filter
        (fun p =>
          psiVal k p.1.1.1 p.1.1.2 + (∑ i : Fin s, ((p.1.2 i) ^ k : ℤ)) =
          psiVal k p.2.1.1 p.2.1.2 + (∑ i : Fin s, ((p.2.2 i) ^ k : ℤ)))).card) := by
    refine Finset.card_le_card_of_injOn
      (fun p => ((([], p.1 0), fun i : Fin s => p.1 i.succ),
                 (([], p.2 0), fun i : Fin s => p.2 i.succ))) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Fintype.mem_piFinset, Finset.mem_singleton, Finset.mem_Icc] at hp ⊢
      have hz1 := mem_smoothSet.mp (hp.1.1 0)
      have hz2 := mem_smoothSet.mp (hp.1.2 0)
      refine ⟨⟨⟨⟨trivial, hz1.1, hz1.2.1⟩, fun i => hp.1.1 i.succ⟩,
               ⟨⟨trivial, hz2.1, hz2.2.1⟩, fun i => hp.1.2 i.succ⟩⟩, ?_⟩
      simp only [psiVal, wooleyPsiPoly_nil, Polynomial.eval_pow, Polynomial.eval_X]
      have h1 := hp.2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h1
      simpa using h1
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      ext i
      · refine Fin.cases ?_ ?_ i
        · exact heq.1.1.2
        · intro j; exact congr_fun heq.1.2 j
      · refine Fin.cases ?_ ?_ i
        · exact heq.2.1.2
        · intro j; exact congr_fun heq.2.2 j
  exact_mod_cast hcard

/-! ## Part 3: Friable-Coprime Decomposition and Coprime Auxiliary Sum -/

/-- The `q`-friable part of `n`: product of prime powers `p^{v_p(n)}` with `p ∣ q`. -/
noncomputable def friablePart (n q : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ∣ q), p ^ (n.factorization p)

/-- The coprime-to-`q` part of `n`: product of prime powers `p^{v_p(n)}` with `¬ (p ∣ q)`. -/
noncomputable def coprimePart (n q : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬ (p ∣ q)), p ^ (n.factorization p)

theorem friablePart_mul_coprimePart {n : ℕ} (hn : n ≠ 0) (q : ℕ) :
    friablePart n q * coprimePart n q = n := by
  unfold friablePart coprimePart
  rw [Finset.prod_filter_mul_prod_filter_not]
  have h1 := Nat.prod_factorization_pow_eq_self hn
  simpa [Finsupp.prod, Nat.support_factorization] using h1

theorem friablePart_pos {n : ℕ} (hn : n ≠ 0) (q : ℕ) : 1 ≤ friablePart n q := by
  have h := friablePart_mul_coprimePart hn q
  have hne : friablePart n q ≠ 0 := fun hz => by rw [hz, zero_mul] at h; exact hn h.symm
  omega

theorem coprimePart_pos {n : ℕ} (hn : n ≠ 0) (q : ℕ) : 1 ≤ coprimePart n q := by
  have h := friablePart_mul_coprimePart hn q
  have hne : coprimePart n q ≠ 0 := fun hz => by rw [hz, mul_zero] at h; exact hn h.symm
  omega

theorem friablePart_mem_qFriableSet {Q n q : ℕ} (hn1 : 1 ≤ n) (hnQ : n ≤ Q) :
    friablePart n q ∈ qFriableSet Q q := by
  have hn0 : n ≠ 0 := by omega
  have hmul := friablePart_mul_coprimePart hn0 q
  have hdvd : friablePart n q ∣ n := ⟨coprimePart n q, hmul.symm⟩
  have hpos : 1 ≤ friablePart n q := friablePart_pos hn0 q
  have hle : friablePart n q ≤ Q := le_trans (Nat.le_of_dvd (by omega) hdvd) hnQ
  classical
  simp only [qFriableSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hpos, hle⟩, ?_⟩
  intro p hp hpd
  unfold friablePart at hpd
  have hmem : ∃ r ∈ n.primeFactors.filter (fun p => p ∣ q), p ∣ r ^ (n.factorization r) := by
    revert hpd
    refine Finset.induction_on (n.primeFactors.filter (fun p => p ∣ q)) ?_ ?_
    · intro h; simp at h; exact absurd h hp.ne_one
    · intro a s ha ih hpd
      rw [Finset.prod_insert ha] at hpd
      rcases hp.dvd_mul.mp hpd with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · rcases ih h2 with ⟨r, hr, hpr⟩
        exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
  rcases hmem with ⟨r, hr, hpr⟩
  rw [Finset.mem_filter] at hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr.1
  have hpr' : p ∣ r := hp.dvd_of_dvd_pow hpr
  have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr'
  exact hpeq ▸ hr.2

theorem coprime_coprimePart (n q : ℕ) :
    Nat.Coprime (coprimePart n q) q := by
  unfold coprimePart
  refine Nat.Coprime.prod_left (fun p hp => ?_)
  rw [Finset.mem_filter] at hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1
  exact (hpp.coprime_iff_not_dvd.mpr hp.2).pow_left _

theorem coprimePart_mem_smoothSet {Q R n q : ℕ} (hn : n ∈ smoothSet Q R) :
    coprimePart n q ∈ smoothSet Q R := by
  have hn1 : 1 ≤ n := (mem_smoothSet.mp hn).1
  have hn0 : n ≠ 0 := by omega
  have hdvd : coprimePart n q ∣ n :=
    ⟨friablePart n q, by rw [mul_comm]; exact (friablePart_mul_coprimePart hn0 q).symm⟩
  exact dvd_mem_smoothSet hn hdvd (coprimePart_pos hn0 q)

/-- Auxiliary exponential sum restricted to `z ∈ [1, P]` with `Nat.Coprime m (psiDerivNat k u z)`. -/
noncomputable def coprimeAuxExpSum (k P : ℕ) (U : Finset (List (ℕ × ℕ))) (m : ℕ) (α : ℝ) : ℂ :=
  letI := Classical.decPred (fun p : List (ℕ × ℕ) × ℕ => Nat.Coprime m (psiDerivNat k p.1 p.2))
  ∑ p ∈ (U ×ˢ Finset.Icc 1 P).filter (fun p => Nat.Coprime m (psiDerivNat k p.1 p.2)),
    eAdd (α * (psiVal k p.1 p.2 : ℝ))

theorem continuous_coprimeAuxExpSum (k P : ℕ) (U : Finset (List (ℕ × ℕ))) (m : ℕ) :
    Continuous (coprimeAuxExpSum k P U m) := by
  unfold coprimeAuxExpSum
  refine continuous_finset_sum_complex _ _ (fun _ _ => continuous_eAdd_mul _)

/-- Combinatorial interpretation of `∫₀¹ |coprimeAuxExpSum(m, α)|^2 |f(α d^k; Q', R)|^{2s} dα`. -/
theorem integral_coprimeAuxExpSum_eq_card (k s P Q' R m d : ℕ)
    (U : Finset (List (ℕ × ℕ))) :
    (∫ α in (0 : ℝ)..1, ‖coprimeAuxExpSum k P U m α‖ ^ 2 *
        ‖smoothWeylSum k Q' R (α * ((d : ℝ) ^ k))‖ ^ (2 * s)) =
      (((((((U ×ˢ Finset.Icc 1 P).filter (fun p => Nat.Coprime m (psiDerivNat k p.1 p.2))) ×ˢ
            Fintype.piFinset (fun _ : Fin s => smoothSet Q' R)) ×ˢ
          (((U ×ˢ Finset.Icc 1 P).filter (fun p => Nat.Coprime m (psiDerivNat k p.1 p.2))) ×ˢ
            Fintype.piFinset (fun _ : Fin s => smoothSet Q' R))).filter
        (fun t =>
          psiVal k t.1.1.1 t.1.1.2 + ((d : ℤ) ^ k) * (∑ i : Fin s, ((t.1.2 i) ^ k : ℤ)) =
          psiVal k t.2.1.1 t.2.1.2 + ((d : ℤ) ^ k) * (∑ i : Fin s, ((t.2.2 i) ^ k : ℤ)))).card) : ℝ) := by
  classical
  let A := (U ×ˢ Finset.Icc 1 P).filter (fun p => Nat.Coprime m (psiDerivNat k p.1 p.2))
  let S := A ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R)
  let φ : ((List (ℕ × ℕ) × ℕ) × (Fin s → ℕ)) → ℤ :=
    fun t => psiVal k t.1.1 t.1.2 + ((d : ℤ) ^ k) * (∑ i : Fin s, ((t.2 i) ^ k : ℤ))
  have hprod : ∀ α : ℝ,
      coprimeAuxExpSum k P U m α * (smoothWeylSum k Q' R (α * (d : ℝ) ^ k)) ^ s =
      ∑ t ∈ S, eAdd (α * (φ t : ℝ)) := by
    intro α
    have hA : coprimeAuxExpSum k P U m α =
        ∑ p ∈ A, eAdd (α * (psiVal k p.1 p.2 : ℝ)) := by
      unfold coprimeAuxExpSum
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp [A]
    rw [hA, smoothWeylSum_pow, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← eAdd_add]
    congr 1
    dsimp only [φ]
    push_cast
    ring
  have hnorm : ∀ α : ℝ,
      ‖coprimeAuxExpSum k P U m α‖ ^ 2 * ‖smoothWeylSum k Q' R (α * (d : ℝ) ^ k)‖ ^ (2 * s) =
      ‖∑ t ∈ S, eAdd (α * (φ t : ℝ))‖ ^ 2 := by
    intro α
    rw [← hprod α, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm s 2]
  simp_rw [hnorm]
  exact integral_norm_sq_expSum S φ

/-- Monotonicity of `∫₀¹ |coprimeAuxExpSum(m, α)|^2 |f(α d^k; Q', R)|^{2s} dα` when `d ∣ m`. -/
theorem integral_coprimeAuxExpSum_mono_dvd (k s P Q' R m d : ℕ)
    (U : Finset (List (ℕ × ℕ))) (hdm : d ∣ m) :
    (∫ α in (0 : ℝ)..1, ‖coprimeAuxExpSum k P U m α‖ ^ 2 *
        ‖smoothWeylSum k Q' R (α * ((d : ℝ) ^ k))‖ ^ (2 * s)) ≤
    (∫ α in (0 : ℝ)..1, ‖coprimeAuxExpSum k P U d α‖ ^ 2 *
        ‖smoothWeylSum k Q' R (α * ((d : ℝ) ^ k))‖ ^ (2 * s)) := by
  rw [integral_coprimeAuxExpSum_eq_card, integral_coprimeAuxExpSum_eq_card]
  exact_mod_cast Finset.card_le_card (by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
    exact ⟨⟨⟨⟨ht.1.1.1.1, ht.1.1.1.2.coprime_dvd_left hdm⟩, ht.1.1.2⟩,
            ⟨⟨ht.1.2.1.1, ht.1.2.1.2.coprime_dvd_left hdm⟩, ht.1.2.2⟩⟩, ht.2⟩)

/-! ## Part 4: Non-Singular Root Congruence Step Modulo `m^k` -/

/-- Helper: bound on the congruence integral for a fixed `(m, u)` using `card_nonSingRoots_mod_le`,
splitting into diagonal (`z = w`) and off-diagonal (`z = w + h * m^k`). -/
theorem fixed_mu_congruence_bound (k s P Q' R m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (u : List (ℕ × ℕ)) (hlen : u.length < k)
    (hu_pos : ∀ p ∈ u, 1 ≤ p.1) :
    let Z := (Finset.Icc 1 P).filter (fun z => Nat.Coprime m (psiDerivNat k u z))
    (∫ α in (0 : ℝ)..1,
      ‖∑ z ∈ Z, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
        ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) ≤
      ((k ^ m.primeFactors.card : ℕ) : ℝ) *
        ((P : ℝ) * smoothMeanValue k s Q' R +
         2 * ((((Finset.Icc 1 (P / m ^ k) ×ˢ Finset.Icc 1 P) ×ˢ
              (Fintype.piFinset (fun _ : Fin s => smoothSet Q' R) ×ˢ
               Fintype.piFinset (fun _ : Fin s => smoothSet Q' R))).filter
            (fun t =>
              psiVal k ((t.1.1, m) :: u) t.1.2 +
                (∑ i : Fin s, ((t.2.1 i) ^ k : ℤ)) =
              (∑ i : Fin s, ((t.2.2 i) ^ k : ℤ)))).card : ℝ)) := by
  classical
  have : NeZero (m ^ k) := ⟨pow_ne_zero k (by omega)⟩
  set Z := (Finset.Icc 1 P).filter (fun z => Nat.Coprime m (psiDerivNat k u z))
  set Q := wooleyPsiPoly k u
  set mk := m ^ k
  have hmk_pos : 1 ≤ mk := one_le_pow₀ hm
  have hQdeg : Q.natDegree ≤ k := by
    have hdl := wooleyPsiPoly_natDegree_and_leadingCoeff k u (by omega) hu_pos
    have h1 : Q.natDegree = k - u.length := hdl.1
    omega
  set S_Z := Z ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R)
  set φ_Z : (ℕ × (Fin s → ℕ)) → ℤ :=
    fun t => psiVal k u t.1 + ((mk : ℤ) * ∑ i : Fin s, ((t.2 i) ^ k : ℤ))
  have hlhs_card : (∫ α in (0 : ℝ)..1,
      ‖∑ z ∈ Z, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
        ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) =
      (((S_Z ×ˢ S_Z).filter (fun p => φ_Z p.1 = φ_Z p.2)).card : ℝ) := by
    have hprod : ∀ α : ℝ,
        (∑ z ∈ Z, eAdd (α * (psiVal k u z : ℝ))) *
          (smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))) ^ s =
        ∑ t ∈ S_Z, eAdd (α * (φ_Z t : ℝ)) := by
      intro α
      rw [smoothWeylSum_pow, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← eAdd_add]
      congr 1
      dsimp only [φ_Z, mk]
      push_cast
      ring
    have hnorm : ∀ α : ℝ,
        ‖∑ z ∈ Z, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
          ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s) =
        ‖∑ t ∈ S_Z, eAdd (α * (φ_Z t : ℝ))‖ ^ 2 := by
      intro α
      rw [← hprod α, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm s 2]
    simp_rw [hnorm]
    exact integral_norm_sq_expSum S_Z φ_Z
  -- Step 2: Partition solutions by r = (psiVal k u z : ZMod mk)
  set Z_r : ZMod mk → Finset ℕ := fun r => Z.filter (fun z => (psiVal k u z : ZMod mk) = r)
  have hlhs_sum_r : (∫ α in (0 : ℝ)..1,
      ‖∑ z ∈ Z, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
        ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) =
      ∑ r : ZMod mk, ∫ α in (0 : ℝ)..1,
        ‖∑ z ∈ Z_r r, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
          ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s) := by
    have hr_card : ∀ r : ZMod mk,
        (∫ α in (0 : ℝ)..1,
          ‖∑ z ∈ Z_r r, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
            ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) =
        ((((Z_r r ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R)) ×ˢ
           (Z_r r ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R))).filter
          (fun p => φ_Z p.1 = φ_Z p.2)).card : ℝ) := by
      intro r
      have hprod : ∀ α : ℝ,
          (∑ z ∈ Z_r r, eAdd (α * (psiVal k u z : ℝ))) *
            (smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))) ^ s =
          ∑ t ∈ Z_r r ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R),
            eAdd (α * (φ_Z t : ℝ)) := by
        intro α
        rw [smoothWeylSum_pow, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← eAdd_add]; congr 1; dsimp only [φ_Z, mk]; push_cast; ring
      have hnorm : ∀ α : ℝ,
          ‖∑ z ∈ Z_r r, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
            ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s) =
          ‖∑ t ∈ Z_r r ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R),
            eAdd (α * (φ_Z t : ℝ))‖ ^ 2 := by
        intro α
        rw [← hprod α, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm s 2]
      simp_rw [hnorm]
      exact integral_norm_sq_expSum _ φ_Z
    rw [hlhs_card]
    simp_rw [hr_card]
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
        true_and, S_Z, Z_r]
      constructor
      · intro hp
        refine ⟨(psiVal k u p.1.1 : ZMod mk), ?_⟩
        have hmod : (psiVal k u p.1.1 : ZMod mk) = (psiVal k u p.2.1 : ZMod mk) := by
          have heq := congr_arg (Int.cast (R := ZMod mk)) hp.2
          dsimp only [φ_Z] at heq
          simpa using heq
        exact ⟨⟨⟨⟨hp.1.1.1, rfl⟩, hp.1.1.2⟩, ⟨⟨hp.1.2.1, hmod.symm⟩, hp.1.2.2⟩⟩, hp.2⟩
      · rintro ⟨r, ⟨⟨⟨hz1, _⟩, hx1⟩, ⟨⟨hz2, _⟩, hx2⟩⟩, heq⟩
        exact ⟨⟨⟨hz1, hx1⟩, ⟨hz2, hx2⟩⟩, heq⟩
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_product, Z_r] at hp1 hp2
      exact hne (hp1.1.1.1.2.symm.trans hp2.1.1.1.2)
  -- Step 3: For each r, partition Z_r r by a ∈ nonSingRoots (Q - C r.val) mk and apply Cauchy-Schwarz
  set Z_ra : ZMod mk → ZMod mk → Finset ℕ := fun r a =>
    (Z_r r).filter (fun z => (z : ZMod mk) = a)
  have hstep3 : ∀ r : ZMod mk, ∀ α : ℝ,
      ‖∑ z ∈ Z_r r, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 ≤
        ((k ^ m.primeFactors.card : ℕ) : ℝ) *
          ∑ a ∈ nonSingRoots (Q - Polynomial.C (r.val : ℤ)) mk,
            ‖∑ z ∈ Z_ra r a, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 := by
    intro r α
    set Rset := nonSingRoots (Q - Polynomial.C (r.val : ℤ)) mk
    have hpart : (∑ z ∈ Z_r r, eAdd (α * (psiVal k u z : ℝ))) =
        ∑ a ∈ Rset, ∑ z ∈ Z_ra r a, eAdd (α * (psiVal k u z : ℝ)) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z
        simp only [Finset.mem_biUnion, Z_ra, Finset.mem_filter]
        constructor
        · intro hz
          refine ⟨(z : ZMod mk), ?_, hz, rfl⟩
          simp only [Rset, nonSingRoots, Finset.mem_filter, Finset.mem_univ, true_and]
          have hzZ : z ∈ Z := (Finset.mem_filter.mp hz).1
          have hzQ : (psiVal k u z : ZMod mk) = r := (Finset.mem_filter.mp hz).2
          have hzcop : Nat.Coprime m (psiDerivNat k u z) := (Finset.mem_filter.mp hzZ).2
          constructor
          · rw [Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_C]
            have h1 : Polynomial.eval₂ (Int.castRingHom (ZMod mk)) (z : ZMod mk) Q =
                (psiVal k u z : ZMod mk) := by
              rw [show (z : ZMod mk) = ((z : ℤ) : ZMod mk) by simp]
              exact Polynomial.eval₂_at_intCast (Int.castRingHom (ZMod mk)) (z : ℤ)
            rw [h1, hzQ]
            change r - ((r.val : ℤ) : ZMod mk) = 0
            rw [Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
          · have hder : (Q - Polynomial.C (r.val : ℤ)).derivative = Q.derivative := by
              rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero]
            rw [hder]
            have h1 : (Q.derivative.map (Int.castRingHom (ZMod mk))).eval (z : ZMod mk) =
                ((Q.derivative.eval (z : ℤ) : ℤ) : ZMod mk) := by
              rw [Polynomial.eval_map, show (z : ZMod mk) = ((z : ℤ) : ZMod mk) by simp]
              exact Polynomial.eval₂_at_intCast (Int.castRingHom (ZMod mk)) (z : ℤ)
            rw [h1]
            have hcop_mk : Nat.Coprime (Q.derivative.eval (z : ℤ)).natAbs mk :=
              (hzcop.symm).pow_right k
            have hunit_abs : IsUnit (((Q.derivative.eval (z : ℤ)).natAbs : ℕ) : ZMod mk) :=
              (ZMod.isUnit_iff_coprime _ mk).mpr hcop_mk
            rcases Int.natAbs_eq (Q.derivative.eval (z : ℤ)) with h | h
            · have h' : ((Q.derivative.eval (z : ℤ) : ℤ) : ZMod mk) =
                  (((Q.derivative.eval (z : ℤ)).natAbs : ℕ) : ZMod mk) := by
                have := congr_arg (Int.cast (R := ZMod mk)) h
                simpa [Int.cast_natCast] using this
              exact h' ▸ hunit_abs
            · have h' : ((Q.derivative.eval (z : ℤ) : ℤ) : ZMod mk) =
                  -(((Q.derivative.eval (z : ℤ)).natAbs : ℕ) : ZMod mk) := by
                have := congr_arg (Int.cast (R := ZMod mk)) h
                simpa [Int.cast_natCast] using this
              exact h' ▸ hunit_abs.neg
        · rintro ⟨_, _, hz, _⟩; exact hz
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Z_ra, Finset.mem_filter] at hz1 hz2
        exact hne (hz1.2.symm.trans hz2.2)
    rw [hpart]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq Rset
      (fun a => ∑ z ∈ Z_ra r a, eAdd (α * (psiVal k u z : ℝ)))
    have hRcard : Rset.card ≤ k ^ m.primeFactors.card := by
      have hdeg_sub : (Q - Polynomial.C (r.val : ℤ)).natDegree ≤ k := by
        calc (Q - Polynomial.C (r.val : ℤ)).natDegree
            ≤ max Q.natDegree (Polynomial.C (r.val : ℤ)).natDegree := Polynomial.natDegree_sub_le _ _
          _ = Q.natDegree := by rw [Polynomial.natDegree_C]; exact max_eq_left (Nat.zero_le _)
          _ ≤ k := hQdeg
      have hbd := card_nonSingRoots_mod_le (Q - Polynomial.C (r.val : ℤ)) hdeg_sub hmk_pos
      have hpf : mk.primeFactors = m.primeFactors := Nat.primeFactors_pow m (by omega)
      rwa [hpf] at hbd
    have hRcardR : (Rset.card : ℝ) ≤ ((k ^ m.primeFactors.card : ℕ) : ℝ) := by exact_mod_cast hRcard
    exact le_trans hcs (mul_le_mul_of_nonneg_right hRcardR
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  -- Step 4: Integrate step 3 over α ∈ [0, 1] and sum over r
  have hint_step3 : (∫ α in (0 : ℝ)..1,
      ‖∑ z ∈ Z, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
        ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) ≤
      ((k ^ m.primeFactors.card : ℕ) : ℝ) *
        ∑ r : ZMod mk, ∑ a ∈ nonSingRoots (Q - Polynomial.C (r.val : ℤ)) mk,
          ∫ α in (0 : ℝ)..1,
            ‖∑ z ∈ Z_ra r a, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
              ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s) := by
    rw [hlhs_sum_r, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    set Rset := nonSingRoots (Q - Polynomial.C (r.val : ℤ)) mk
    have hcont_f : ∀ a : ZMod mk, Continuous (fun α : ℝ =>
        ‖∑ z ∈ Z_ra r a, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
          ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) := fun a =>
      ((continuous_finset_sum_complex (Z_ra r a) _ (fun _ _ => continuous_eAdd_mul _)).norm.pow 2).mul
        (((continuous_smoothWeylSum k Q' R).comp (continuous_id.mul continuous_const)).norm.pow _)
    have hmono : (∫ α in (0 : ℝ)..1,
        ‖∑ z ∈ Z_r r, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
          ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) ≤
        ∫ α in (0 : ℝ)..1,
          ((k ^ m.primeFactors.card : ℕ) : ℝ) *
            (∑ a ∈ Rset, ‖∑ z ∈ Z_ra r a, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
              ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ (fun α _ => ?_)
      · exact (((continuous_finset_sum_complex (Z_r r) _ (fun _ _ => continuous_eAdd_mul _)).norm.pow 2).mul
          (((continuous_smoothWeylSum k Q' R).comp (continuous_id.mul continuous_const)).norm.pow _))
            |>.intervalIntegrable _ _
      · exact (continuous_const.mul (continuous_finset_sum_real Rset _ (fun a _ => hcont_f a)))
            |>.intervalIntegrable _ _
      · rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hstep3 r α) (by positivity)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_finset_sum_real Rset _ (fun a _ => hcont_f a)] at hmono
    exact hmono
  -- Step 5: Convert double sum over (r, a) to cardinality of solutions with z ≡ w (mod mk)
  have hra_card : ∀ r a : ZMod mk,
      (∫ α in (0 : ℝ)..1,
        ‖∑ z ∈ Z_ra r a, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
          ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) =
      ((((Z_ra r a ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R)) ×ˢ
         (Z_ra r a ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R))).filter
        (fun p => φ_Z p.1 = φ_Z p.2)).card : ℝ) := by
    intro r a
    have hprod : ∀ α : ℝ,
        (∑ z ∈ Z_ra r a, eAdd (α * (psiVal k u z : ℝ))) *
          (smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))) ^ s =
        ∑ t ∈ Z_ra r a ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R),
          eAdd (α * (φ_Z t : ℝ)) := by
      intro α
      rw [smoothWeylSum_pow, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← eAdd_add]; congr 1; dsimp only [φ_Z, mk]; push_cast; ring
    have hnorm : ∀ α : ℝ,
        ‖∑ z ∈ Z_ra r a, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
          ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s) =
        ‖∑ t ∈ Z_ra r a ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R),
          eAdd (α * (φ_Z t : ℝ))‖ ^ 2 := by
      intro α
      rw [← hprod α, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm s 2]
    simp_rw [hnorm]
    exact integral_norm_sq_expSum _ φ_Z
  set SolCong :=
    (((Finset.Icc 1 P ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R)) ×ˢ
      (Finset.Icc 1 P ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R))).filter
      (fun p => (p.1.1 : ZMod mk) = (p.2.1 : ZMod mk) ∧ φ_Z p.1 = φ_Z p.2))
  have hsum_le_cong :
      (∑ r : ZMod mk, ∑ a ∈ nonSingRoots (Q - Polynomial.C (r.val : ℤ)) mk,
        ∫ α in (0 : ℝ)..1,
          ‖∑ z ∈ Z_ra r a, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
            ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s)) ≤
      (SolCong.card : ℝ) := by
    simp_rw [hra_card]
    have hnat : (∑ r : ZMod mk, ∑ a ∈ nonSingRoots (Q - Polynomial.C (r.val : ℤ)) mk,
        (((Z_ra r a ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R)) ×ˢ
          (Z_ra r a ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R))).filter
          (fun p => φ_Z p.1 = φ_Z p.2)).card) ≤ SolCong.card := by
      calc (∑ r : ZMod mk, ∑ a ∈ nonSingRoots (Q - Polynomial.C (r.val : ℤ)) mk,
            (((Z_ra r a ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R)) ×ˢ
              (Z_ra r a ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R))).filter
              (fun p => φ_Z p.1 = φ_Z p.2)).card)
          ≤ ∑ r : ZMod mk, ∑ a : ZMod mk,
            (((Z_ra r a ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R)) ×ˢ
              (Z_ra r a ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R))).filter
              (fun p => φ_Z p.1 = φ_Z p.2)).card := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = ∑ ra ∈ (Finset.univ : Finset (ZMod mk × ZMod mk)),
            (((Z_ra ra.1 ra.2 ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R)) ×ˢ
              (Z_ra ra.1 ra.2 ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R))).filter
              (fun p => φ_Z p.1 = φ_Z p.2)).card := by
            rw [← Finset.univ_product_univ, Finset.sum_product]
        _ = ((Finset.univ : Finset (ZMod mk × ZMod mk)).biUnion (fun ra =>
            ((Z_ra ra.1 ra.2 ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R)) ×ˢ
             (Z_ra ra.1 ra.2 ×ˢ Fintype.piFinset (fun _ : Fin s => smoothSet Q' R))).filter
              (fun p => φ_Z p.1 = φ_Z p.2))).card := by
            rw [Finset.card_biUnion]
            intro ra₁ _ ra₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_filter, Finset.mem_product, Z_ra, Z_r] at hp1 hp2
            apply hne
            exact Prod.ext (hp1.1.1.1.1.2.symm.trans hp2.1.1.1.1.2)
              (hp1.1.1.1.2.symm.trans hp2.1.1.1.2)
        _ ≤ SolCong.card := by
            refine Finset.card_le_card (fun p hp => ?_)
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
              Finset.mem_product, Z_ra, Z_r, Z, SolCong] at hp ⊢
            rcases hp with ⟨ra, ⟨⟨⟨⟨⟨hz1, _⟩, _⟩, ha1⟩, hx1⟩, ⟨⟨⟨⟨hz2, _⟩, _⟩, ha2⟩, hx2⟩⟩, heq⟩
            exact ⟨⟨⟨hz1, hx1⟩, ⟨hz2, hx2⟩⟩, ha1.trans ha2.symm, heq⟩
    exact_mod_cast hnat
  -- Step 6: Split SolCong into diagonal (z = w) and off-diagonal (z < w or w < z)
  set SolDiag := SolCong.filter (fun p => p.1.1 = p.2.1)
  set SolLt := SolCong.filter (fun p => p.1.1 < p.2.1)
  set SolGt := SolCong.filter (fun p => p.2.1 < p.1.1)
  have hsplit_card : SolCong.card ≤ SolDiag.card + SolLt.card + SolGt.card := by
    have hsub : SolCong ⊆ (SolDiag ∪ SolLt) ∪ SolGt := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, SolDiag, SolLt, SolGt]
      rcases lt_trichotomy p.1.1 p.2.1 with hlt | heq | hgt
      · left; right; exact ⟨hp, hlt⟩
      · left; left; exact ⟨hp, heq⟩
      · right; exact ⟨hp, hgt⟩
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hlt_eq_gt : SolLt.card = SolGt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [SolLt, SolGt, SolCong, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.1.symm, hp.1.2.2.symm⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [SolLt, SolGt, SolCong, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.1.symm, hp.1.2.2.symm⟩, hp.2⟩
  have hdiag_le : (SolDiag.card : ℝ) ≤ (P : ℝ) * smoothMeanValue k s Q' R := by
    rw [smoothMeanValue_eq_card]
    have hnat : SolDiag.card ≤ P *
        (((Fintype.piFinset (fun _ : Fin s => smoothSet Q' R)) ×ˢ
          (Fintype.piFinset (fun _ : Fin s => smoothSet Q' R))).filter
          (fun p => (∑ i : Fin s, ((p.1 i) ^ k : ℤ)) =
                    (∑ i : Fin s, ((p.2 i) ^ k : ℤ)))).card := by
      have hcard_Icc : (Finset.Icc 1 P).card = P := by simp
      rw [← hcard_Icc, ← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun p => (p.1.1, (p.1.2, p.2.2))) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, SolDiag, SolCong, Finset.mem_filter,
          Finset.mem_product] at hp ⊢
        refine ⟨hp.1.1.1.1, ⟨hp.1.1.1.2, hp.1.1.2.2⟩, ?_⟩
        have heq := hp.1.2.2
        dsimp only [φ_Z] at heq
        rw [hp.2] at heq
        have hmk0 : (mk : ℤ) ≠ 0 := by exact_mod_cast (by omega : mk ≠ 0)
        exact mul_left_cancel₀ hmk0 (add_left_cancel heq)
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_coe, SolDiag, Finset.mem_filter] at hp₁ hp₂
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext (hp₁.2.symm.trans (h.1.trans hp₂.2)) h.2.2)
    exact_mod_cast hnat
  set SolOff :=
    ((Finset.Icc 1 (P / mk) ×ˢ Finset.Icc 1 P) ×ˢ
      (Fintype.piFinset (fun _ : Fin s => smoothSet Q' R) ×ˢ
       Fintype.piFinset (fun _ : Fin s => smoothSet Q' R))).filter
      (fun t =>
        psiVal k ((t.1.1, m) :: u) t.1.2 + (∑ i : Fin s, ((t.2.1 i) ^ k : ℤ)) =
        (∑ i : Fin s, ((t.2.2 i) ^ k : ℤ)))
  have hgt_le : SolGt.card ≤ SolOff.card := by
    refine Finset.card_le_card_of_injOn
      (fun p => (((p.1.1 - p.2.1) / mk, p.2.1), (p.1.2, p.2.2))) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, SolGt, SolCong, SolOff, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc] at hp ⊢
      have hmod : (p.1.1 : ZMod mk) = (p.2.1 : ZMod mk) := hp.1.2.1
      have hdvd : mk ∣ (p.1.1 - p.2.1) := by
        have h1 : ((p.1.1 - p.2.1 : ℕ) : ZMod mk) = 0 := by
          rw [Nat.cast_sub (le_of_lt hp.2), hmod, sub_self]
        exact (ZMod.natCast_eq_zero_iff (p.1.1 - p.2.1) mk).mp h1
      set h := (p.1.1 - p.2.1) / mk
      have hmul : h * mk = p.1.1 - p.2.1 := Nat.div_mul_cancel hdvd
      have hh1 : 1 ≤ h :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; omega
      have hhP : h ≤ P / mk := Nat.div_le_div_right (by omega)
      refine ⟨⟨⟨⟨hh1, hhP⟩, hp.1.1.2.1⟩, ⟨hp.1.1.1.2, hp.1.1.2.2⟩⟩, ?_⟩
      have hz_eq : (p.1.1 : ℤ) = (p.2.1 : ℤ) + (h : ℤ) * (m : ℤ) ^ k := by
        have hnat : p.1.1 = p.2.1 + h * mk := by omega
        have : (p.1.1 : ℤ) = (p.2.1 : ℤ) + (h : ℤ) * (mk : ℤ) := by exact_mod_cast hnat
        simpa [mk] using this
      have hpsi := wooleyPsiPoly_cons_eval_mul k h m u (p.2.1 : ℤ)
      have heq := hp.1.2.2
      dsimp only [φ_Z, psiVal, mk] at heq ⊢
      rw [hz_eq, Nat.cast_pow] at heq
      have hmk0 : (m : ℤ) ^ k ≠ 0 := pow_ne_zero k (by omega)
      have hcancel : (m : ℤ) ^ k * ((wooleyPsiPoly k ((h, m) :: u)).eval (p.2.1 : ℤ) +
          ∑ i : Fin s, ((p.1.2 i) ^ k : ℤ)) =
          (m : ℤ) ^ k * (∑ i : Fin s, ((p.2.2 i) ^ k : ℤ)) := by
        rw [mul_add, hpsi]
        linarith
      exact mul_left_cancel₀ hmk0 hcancel
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, SolGt, SolCong, Finset.mem_filter] at hp₁ hp₂
      simp only [Prod.mk.injEq] at heq
      have hdvd1 : mk ∣ (p₁.1.1 - p₁.2.1) := by
        have h1 : ((p₁.1.1 - p₁.2.1 : ℕ) : ZMod mk) = 0 := by
          rw [Nat.cast_sub (le_of_lt hp₁.2), hp₁.1.2.1, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ mk).mp h1
      have hdvd2 : mk ∣ (p₂.1.1 - p₂.2.1) := by
        have h1 : ((p₂.1.1 - p₂.2.1 : ℕ) : ZMod mk) = 0 := by
          rw [Nat.cast_sub (le_of_lt hp₂.2), hp₂.1.2.1, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ mk).mp h1
      have hsub : p₁.1.1 - p₁.2.1 = p₂.1.1 - p₂.2.1 := by
        rw [← Nat.div_mul_cancel hdvd1, ← Nat.div_mul_cancel hdvd2, heq.1.1]
      have hz1 : p₁.1.1 = p₂.1.1 := by omega
      exact Prod.ext (Prod.ext hz1 heq.2.1) (Prod.ext heq.1.2 heq.2.2)
  calc (∫ α in (0 : ℝ)..1,
        ‖∑ z ∈ Z, eAdd (α * (psiVal k u z : ℝ))‖ ^ 2 *
          ‖smoothWeylSum k Q' R (α * ((m : ℝ) ^ k))‖ ^ (2 * s))
      ≤ ((k ^ m.primeFactors.card : ℕ) : ℝ) * (SolCong.card : ℝ) :=
        le_trans hint_step3 (mul_le_mul_of_nonneg_left hsum_le_cong (by positivity))
    _ ≤ ((k ^ m.primeFactors.card : ℕ) : ℝ) *
        ((P : ℝ) * smoothMeanValue k s Q' R + 2 * (SolOff.card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (SolCong.card : ℝ) ≤ (SolDiag.card : ℝ) + 2 * (SolGt.card : ℝ) := by
          have : SolCong.card ≤ SolDiag.card + 2 * SolGt.card := by omega
          exact_mod_cast this
        have h2 : (SolGt.card : ℝ) ≤ (SolOff.card : ℝ) := by exact_mod_cast hgt_le
        linarith

/-! ## Part 5: Terminal Step at Depth `k` -/

/-- The number of `k`-tuples of positive integers `(h_1, ..., h_k)` whose product equals `n`
is at most `(n.divisors.card) ^ k`. -/
theorem card_list_prod_eq_le_divisors_pow (k n : ℕ) (hn : 1 ≤ n) :
    ((Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter
      (fun h => (∏ i : Fin k, h i) = n)).card ≤ n.divisors.card ^ k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero]
    exact Finset.card_le_one.mpr (fun a _ b _ => Subsingleton.elim a b)
  | succ k ih =>
    have hsplit : ((Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc 1 n)).filter
        (fun h => (∏ i : Fin (k + 1), h i) = n)).card ≤
        ∑ d ∈ n.divisors,
          ((Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 (n / d))).filter
            (fun h => (∏ i : Fin k, h i) = n / d)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun h => ⟨h 0, fun i : Fin k => h i.succ⟩) ?_ ?_
      · intro h hh
        simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hh
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_Icc, Nat.mem_divisors]
        have hprod := hh.2
        rw [Fin.prod_univ_succ] at hprod
        have hd0 : h 0 ≠ 0 := by have := (hh.1 0).1; omega
        have hdvd : h 0 ∣ n := ⟨∏ i : Fin k, h i.succ, hprod.symm⟩
        have hdiv_eq : (∏ i : Fin k, h i.succ) = n / h 0 := by
          rw [← hprod, Nat.mul_div_cancel_left _ (by omega)]
        refine ⟨⟨hdvd, by omega⟩, fun i => ?_, hdiv_eq⟩
        have hi1 : 1 ≤ h i.succ := (hh.1 i.succ).1
        have hprod_ge : h i.succ ≤ ∏ j : Fin k, h j.succ :=
          Nat.le_of_dvd (Finset.prod_pos (fun j _ => by have := (hh.1 j.succ).1; omega))
            (Finset.dvd_prod_of_mem (fun j : Fin k => h j.succ) (Finset.mem_univ i))
        exact ⟨hi1, hdiv_eq ▸ hprod_ge⟩
      · intro h₁ _ h₂ _ heq
        have h0 : h₁ 0 = h₂ 0 := congr_arg Sigma.fst heq
        have ht : (fun i : Fin k => h₁ i.succ) = (fun i : Fin k => h₂ i.succ) :=
          eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        ext i
        exact Fin.cases h0 (fun j => congr_fun ht j) i
    calc _ ≤ ∑ d ∈ n.divisors,
            ((Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 (n / d))).filter
              (fun h => (∏ i : Fin k, h i) = n / d)).card := hsplit
      _ ≤ ∑ d ∈ n.divisors, (n / d).divisors.card ^ k := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_spec := Nat.mem_divisors.mp hd
          have hpos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_spec.1)
            (Nat.pos_of_dvd_of_pos hd_spec.1 (by omega))
          exact ih (n / d) hpos
      _ ≤ ∑ _d ∈ n.divisors, n.divisors.card ^ k := by
          refine Finset.sum_le_sum fun d hd => Nat.pow_le_pow_left ?_ k
          have hd_spec := Nat.mem_divisors.mp hd
          refine Finset.card_le_card (fun a ha => ?_)
          rw [Nat.mem_divisors] at ha ⊢
          exact ⟨dvd_trans ha.1 (Nat.div_dvd_of_dvd hd_spec.1), by omega⟩
      _ = n.divisors.card ^ (k + 1) := by
          rw [Finset.sum_const, smul_eq_mul, pow_succ']

/-- Terminal bound at depth `k`: when every `u ∈ U` has length `k` and positive `h`-entries,
`wooleyPsiPoly k u` is constant `k! * ∏ h_i` in `z`, so fixing `(v, x, y)` uniquely determines
`∏ h_i` for `u`, yielding `auxMeanValue k s P Q R U ≤ P^2 * |U| * |U_snd| * D_k * |A(Q,R)|^{2s}`. -/
theorem auxMeanValue_terminal (k s P Q R : ℕ) (U : Finset (List (ℕ × ℕ)))
    (hlen : ∀ u ∈ U, u.length = k)
    (hu_pos : ∀ u ∈ U, ∀ p ∈ u, 1 ≤ p.1)
    {Dk : ℝ}
    (hDk : ∀ u ∈ U, (((u.map Prod.fst).prod.divisors.card ^ k : ℕ) : ℝ) ≤ Dk)
    (hDk0 : 0 ≤ Dk) :
    auxMeanValue k s P Q R U ≤
      (P : ℝ) ^ 2 * (U.card : ℝ) * ((U.image (List.map Prod.snd)).card : ℝ) * Dk *
        ((smoothSet Q R).card : ℝ) ^ (2 * s) := by
  classical
  rw [auxMeanValue_eq_card]
  set S_q := Fintype.piFinset (fun _ : Fin s => smoothSet Q R)
  set U_snd := U.image (List.map Prod.snd)
  set Sol :=
    (((U ×ˢ Finset.Icc 1 P) ×ˢ S_q) ×ˢ ((U ×ˢ Finset.Icc 1 P) ×ˢ S_q)).filter (fun p =>
      psiVal k p.1.1.1 p.1.1.2 + (∑ i : Fin s, ((p.1.2 i) ^ k : ℤ)) =
      psiVal k p.2.1.1 p.2.1.2 + (∑ i : Fin s, ((p.2.2 i) ^ k : ℤ)))
  set Base := (Finset.Icc 1 P ×ˢ Finset.Icc 1 P) ×ˢ (U ×ˢ (S_q ×ˢ S_q))
  have hfib : Sol.card = ∑ b ∈ Base,
      (Sol.filter (fun p => ((p.1.1.2, p.2.1.2), (p.2.1.1, (p.1.2, p.2.2))) = b)).card := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (s := Sol) (t := Base)
      (g := fun p : ((List (ℕ × ℕ) × ℕ) × (Fin s → ℕ)) × ((List (ℕ × ℕ) × ℕ) × (Fin s → ℕ)) =>
        ((p.1.1.2, p.2.1.2), (p.2.1.1, (p.1.2, p.2.2))))
      (f := fun _ => (1 : ℕ))
      (fun p hp => by
        simp only [Sol, Finset.mem_filter, Finset.mem_product, Base] at hp ⊢
        exact ⟨⟨hp.1.1.1.2, hp.1.2.1.2⟩, ⟨hp.1.2.1.1, ⟨hp.1.1.2, hp.1.2.2⟩⟩⟩)
    simpa [Finset.sum_const, smul_eq_mul] using h1.symm
  have hper_b : ∀ b ∈ Base,
      ((Sol.filter (fun p => ((p.1.1.2, p.2.1.2), (p.2.1.1, (p.1.2, p.2.2))) = b)).card : ℝ) ≤
      (U_snd.card : ℝ) * Dk := by
    intro b _
    set Fib := Sol.filter (fun p => ((p.1.1.2, p.2.1.2), (p.2.1.1, (p.1.2, p.2.2))) = b)
    by_cases hne : Fib.Nonempty
    · rcases hne with ⟨p0, hp0⟩
      simp only [Fib, Sol, Finset.mem_filter, Finset.mem_product] at hp0
      set n0 := (p0.1.1.1.map Prod.fst).prod
      have hu0 : p0.1.1.1 ∈ U := hp0.1.1.1.1.1
      have hn0_pos : 1 ≤ n0 := by
        dsimp only [n0]
        have hpos : ∀ a ∈ p0.1.1.1.map Prod.fst, 1 ≤ a := by
          intro a ha
          rcases List.mem_map.mp ha with ⟨q, hq, rfl⟩
          exact hu_pos _ hu0 q hq
        clear * - hpos
        generalize p0.1.1.1.map Prod.fst = l at hpos ⊢
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.prod_cons]
          have ha := hpos a List.mem_cons_self
          have ht := ih (fun b hb => hpos b (List.mem_cons_of_mem a hb))
          exact Nat.mul_pos ha ht
      have hprod_eq : ∀ p ∈ Fib, (p.1.1.1.map Prod.fst).prod = n0 := by
        intro p hp
        simp only [Fib, Sol, Finset.mem_filter, Finset.mem_product] at hp
        have hb_eq : ((p.1.1.2, p.2.1.2), (p.2.1.1, (p.1.2, p.2.2))) =
            ((p0.1.1.2, p0.2.1.2), (p0.2.1.1, (p0.1.2, p0.2.2))) := hp.2.trans hp0.2.symm
        simp only [Prod.mk.injEq] at hb_eq
        have heq_p := hp.1.2
        have heq_p0 := hp0.1.2
        dsimp only [psiVal] at heq_p heq_p0
        rw [wooleyPsiPoly_terminal_eval k p.1.1.1 (hlen _ hp.1.1.1.1.1) (hu_pos _ hp.1.1.1.1.1) (p.1.1.2 : ℤ),
          wooleyPsiPoly_terminal_eval k p.2.1.1 (hlen _ hp.1.1.2.1.1) (hu_pos _ hp.1.1.2.1.1) (p.2.1.2 : ℤ)] at heq_p
        rw [wooleyPsiPoly_terminal_eval k p0.1.1.1 (hlen _ hp0.1.1.1.1.1) (hu_pos _ hp0.1.1.1.1.1) (p0.1.1.2 : ℤ),
          wooleyPsiPoly_terminal_eval k p0.2.1.1 (hlen _ hp0.1.1.2.1.1) (hu_pos _ hp0.1.1.2.1.1) (p0.2.1.2 : ℤ)] at heq_p0
        rw [hb_eq.2.1, hb_eq.2.2.1, hb_eq.2.2.2] at heq_p
        have hfac : (k.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        have hmul_eq : (k.factorial : ℤ) * ((p.1.1.1.map Prod.fst).prod : ℤ) =
            (k.factorial : ℤ) * (n0 : ℤ) := by
          dsimp only [n0]
          linarith
        exact_mod_cast mul_left_cancel₀ hfac hmul_eq
      have hcard_fib : Fib.card ≤ U_snd.card * n0.divisors.card ^ k := by
        set Hset := (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n0)).filter
          (fun h => (∏ i : Fin k, h i) = n0)
        have hHle : Hset.card ≤ n0.divisors.card ^ k := card_list_prod_eq_le_divisors_pow k n0 hn0_pos
        calc Fib.card ≤ (U_snd ×ˢ Hset).card := by
              refine Finset.card_le_card_of_injOn (fun p =>
                (p.1.1.1.map Prod.snd,
                  fun i : Fin k => (p.1.1.1.getD i.1 (1, 1)).1)) ?_ ?_
              · intro p hp
                have hp' : p ∈ Fib := Finset.mem_coe.mp hp
                have hpeq := hprod_eq p hp'
                simp only [Fib, Sol, Finset.mem_filter, Finset.mem_product] at hp'
                simp only [Finset.mem_coe, Finset.mem_product, Hset, Finset.mem_filter,
                  Fintype.mem_piFinset, Finset.mem_Icc]
                have hlen_p : p.1.1.1.length = k := hlen _ hp'.1.1.1.1.1
                have hprod_fin : (∏ i : Fin k, (p.1.1.1.getD i.1 (1, 1)).1) = n0 := by
                  rw [← hpeq]
                  have hlist_eq : p.1.1.1.map Prod.fst =
                      List.ofFn (fun i : Fin k => (p.1.1.1.getD i.1 (1, 1)).1) := by
                    refine List.ext_getElem (by simp [hlen_p]) (fun idx h1 h2 => ?_)
                    have hlt : idx < p.1.1.1.length := by simpa using h1
                    simp only [List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem _ _ hlt]
                  rw [hlist_eq, List.prod_ofFn]
                refine ⟨Finset.mem_image.mpr ⟨p.1.1.1, hp'.1.1.1.1.1, rfl⟩, ?_, hprod_fin⟩
                intro i
                have hi : i.1 < p.1.1.1.length := by omega
                have hmem_i : p.1.1.1.getD i.1 (1, 1) ∈ p.1.1.1 := by
                  rw [List.getD_eq_getElem _ _ hi]
                  exact List.getElem_mem hi
                have h1 : 1 ≤ (p.1.1.1.getD i.1 (1, 1)).1 := hu_pos _ hp'.1.1.1.1.1 _ hmem_i
                have hle : (p.1.1.1.getD i.1 (1, 1)).1 ≤ n0 := by
                  rw [← hprod_fin]
                  exact Nat.le_of_dvd (Finset.prod_pos (fun j _ => by
                    have hj : j.1 < p.1.1.1.length := by omega
                    rw [List.getD_eq_getElem _ _ hj]
                    exact hu_pos _ hp'.1.1.1.1.1 _ (List.getElem_mem hj)))
                    (Finset.dvd_prod_of_mem (fun j : Fin k => (p.1.1.1.getD j.1 (1, 1)).1)
                      (Finset.mem_univ i))
                exact ⟨h1, hle⟩
              · intro p₁ hp₁ p₂ hp₂ heq
                have hp₁' : p₁ ∈ Fib := Finset.mem_coe.mp hp₁
                have hp₂' : p₂ ∈ Fib := Finset.mem_coe.mp hp₂
                simp only [Fib, Sol, Finset.mem_filter, Finset.mem_product] at hp₁' hp₂'
                simp only [Prod.mk.injEq] at heq
                have hb_eq : ((p₁.1.1.2, p₁.2.1.2), (p₁.2.1.1, (p₁.1.2, p₁.2.2))) =
                    ((p₂.1.1.2, p₂.2.1.2), (p₂.2.1.1, (p₂.1.2, p₂.2.2))) := hp₁'.2.trans hp₂'.2.symm
                simp only [Prod.mk.injEq] at hb_eq
                have hlen1 : p₁.1.1.1.length = k := hlen _ hp₁'.1.1.1.1.1
                have hlen2 : p₂.1.1.1.length = k := hlen _ hp₂'.1.1.1.1.1
                have hu_eq : p₁.1.1.1 = p₂.1.1.1 := by
                  refine List.ext_getElem (by omega) (fun idx h1 h2 => ?_)
                  have hfst : (p₁.1.1.1[idx]).1 = (p₂.1.1.1[idx]).1 := by
                    have hfun := congr_fun heq.2 ⟨idx, by omega⟩
                    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hfun
                    exact hfun
                  have hsnd : (p₁.1.1.1[idx]).2 = (p₂.1.1.1[idx]).2 := by
                    have hmap := congr_arg (fun l => l[idx]?) heq.1
                    simp only [List.getElem?_map, List.getElem?_eq_getElem h1,
                      List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at hmap
                    exact hmap
                  exact Prod.ext hfst hsnd
                exact Prod.ext (Prod.ext (Prod.ext hu_eq hb_eq.1.1) hb_eq.2.2.1)
                  (Prod.ext (Prod.ext hb_eq.2.1 hb_eq.1.2) hb_eq.2.2.2)
          _ = U_snd.card * Hset.card := Finset.card_product _ _
          _ ≤ U_snd.card * n0.divisors.card ^ k := Nat.mul_le_mul_left _ hHle
      calc (Fib.card : ℝ) ≤ (U_snd.card : ℝ) * ((n0.divisors.card ^ k : ℕ) : ℝ) := by
            exact_mod_cast hcard_fib
        _ ≤ (U_snd.card : ℝ) * Dk :=
            mul_le_mul_of_nonneg_left (hDk _ hu0) (Nat.cast_nonneg _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp only [hne, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hDk0
  have hBase_card : (Base.card : ℝ) =
      (P : ℝ) ^ 2 * (U.card : ℝ) * ((smoothSet Q R).card : ℝ) ^ (2 * s) := by
    have hnat : Base.card = P ^ 2 * U.card * (smoothSet Q R).card ^ (2 * s) := by
      simp only [Base, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, S_q,
        Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    exact_mod_cast hnat
  calc (Sol.card : ℝ)
      = ∑ b ∈ Base,
          ((Sol.filter (fun p => ((p.1.1.2, p.2.1.2), (p.2.1.1, (p.1.2, p.2.2))) = b)).card : ℝ) := by
        exact_mod_cast hfib
    _ ≤ ∑ _b ∈ Base, (U_snd.card : ℝ) * Dk := Finset.sum_le_sum hper_b
    _ = (Base.card : ℝ) * ((U_snd.card : ℝ) * Dk) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (P : ℝ) ^ 2 * (U.card : ℝ) * (U_snd.card : ℝ) * Dk *
          ((smoothSet Q R).card : ℝ) ^ (2 * s) := by rw [hBase_card]; ring

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound
