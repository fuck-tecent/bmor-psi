import Mathlib
import Conjectures.Erdos.Beal55SplitPrimeEstimate.DiscriminantVolume

/-!
# Vertical strip convexity and anchor bounds for the Dedekind zeta function

For every number field `K` of degree `n = finrank ℚ K` and discriminant `D = |discr K|`,
and its entire pole-removed Dedekind zeta function `g : ℂ → ℂ` (`IsContinuation K g`):
1. For `3/2 ≤ s.re`, `‖dedekindZeta K s‖ ≤ 3 ^ n`, and for `2 ≤ s.re`, `(1/2) ^ n ≤ ‖dedekindZeta K s‖`.
2. Combining `DiscriminantVolume.norm_Z_standard_neg_half`, `norm_invArch_ratio_neg_half`,
   Tate's centered-integral representation (plus Maximum Modulus on periodic rectangles),
   and `PhragmenLindelof.vertical_strip` on `Re(z) ∈ [-1/2, 3/2]`, we prove for all `-1/2 ≤ z.re ≤ 4`:
     `‖g z‖ ≤ 6 ^ n * D * (6 + |z.im|) ^ (n + 1)`.
3. On every disk `closedBall ⟨2, t⟩ (15/8)`, we deduce the Jensen ratio bound
     `‖g w‖ ≤ (12 ^ n * D * (8 + |t|) ^ (n + 1)) * ‖g ⟨2, t⟩‖`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology NumberField
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Arith.Thesis
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators Real

namespace Beal55Split

section EulerBounds

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (hfa.trans hga)

private lemma one_le_prod_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_nonneg (s := s) (f := fun _ => (1 : ℝ)) (g := f)
    (fun _ _ => zero_le_one) hf

private lemma prod_le_one_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_nonneg (s := s) (f := f) (g := fun _ => (1 : ℝ)) hf0 hf1

/-- Telescoping bound `∑' m : ℕ, (m : ℝ) ^ (-(3/2)) ≤ 3`. -/
lemma tsum_rpow_neg_three_halves_le :
    (∑' m : ℕ, ((m : ℝ) ^ (-(3 / 2 : ℝ)))) ≤ 3 := by
  have hsumm : Summable (fun m : ℕ => (m : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using h
  refine hsumm.tsum_le_of_sum_range_le fun N => ?_
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 / Real.sqrt k - 2 / Real.sqrt (k + 1) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
    have hsk1 : 0 < Real.sqrt (k + 1) := Real.sqrt_pos.mpr hk1
    have hsk_le : Real.sqrt k ≤ Real.sqrt (k + 1) := Real.sqrt_le_sqrt (by linarith)
    have hdiff : 2 / Real.sqrt k - 2 / Real.sqrt (k + 1) =
        2 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k)) := by
      have hsq : (Real.sqrt (k + 1) - Real.sqrt k) * (Real.sqrt (k + 1) + Real.sqrt k) = 1 := by
        nlinarith [Real.sq_sqrt hk0.le, Real.sq_sqrt hk1.le]
      field_simp [hsk.ne', hsk1.ne', (add_pos hsk1 hsk).ne']
      linarith
    rw [hdiff]
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
        1 / ((k + 1 : ℝ) * Real.sqrt (k + 1)) := by
      push_cast
      rw [Real.rpow_neg hk1.le, one_div, Real.sqrt_eq_rpow]
      congr 1
      conv_rhs => arg 1; rw [show (k + 1 : ℝ) = (k + 1 : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add hk1]
      norm_num
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : Real.sqrt k * Real.sqrt (k + 1) ≤ (k + 1 : ℝ) := by
      calc
        Real.sqrt k * Real.sqrt (k + 1) ≤ Real.sqrt (k + 1) * Real.sqrt (k + 1) :=
          mul_le_mul_of_nonneg_right hsk_le hsk1.le
        _ = k + 1 := Real.mul_self_sqrt hk1.le
    have h2 : Real.sqrt (k + 1) + Real.sqrt k ≤ 2 * Real.sqrt (k + 1) := by linarith
    have h3 : Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k) ≤
        (k + 1 : ℝ) * (2 * Real.sqrt (k + 1)) :=
      mul_le_mul h1 h2 (by positivity) hk1.le
    linarith
  have hmain : ∀ M : ℕ, ∑ m ∈ Finset.range (M + 2), (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      3 - 2 / Real.sqrt ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow, Real.sqrt_one, div_one]
      rw [Real.zero_rpow (by norm_num)]
      norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep (M + 1) (by omega)
      have hcast1 : ((M + 1 + 1 : ℕ) : ℝ) = ((M + 2 : ℕ) : ℝ) := by norm_cast
      have hcast2 : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
      rw [hcast1, hcast2] at hs
      have hgoal : (((M + 1 : ℕ) : ℝ) + 1) = ((M : ℝ) + 1 + 1) := by push_cast; ring
      rw [hgoal]
      linarith
  rcases N with _ | _ | M
  · simp
  · simp [Real.zero_rpow (by norm_num : (-(3 / 2 : ℝ)) ≠ 0)]
  · have h := hmain M
    have hpos : 0 ≤ 2 / Real.sqrt ((M : ℝ) + 1) := by positivity
    linarith

/-- Telescoping bound `∑' m : ℕ, (m : ℝ) ^ (-2) ≤ 2`. -/
lemma tsum_rpow_neg_two_le :
    (∑' m : ℕ, ((m : ℝ) ^ (-2 : ℝ))) ≤ 2 := by
  have hsumm : Summable (fun m : ℕ => (m : ℝ) ^ (-2 : ℝ)) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num)
    simp [Real.rpow_neg (Nat.cast_nonneg _)]
  refine hsumm.tsum_le_of_sum_range_le fun N => ?_
  have hmain : ∀ M : ℕ, ∑ m ∈ Finset.range (M + 2), (m : ℝ) ^ (-2 : ℝ) ≤
      2 - 1 / ((M + 1 : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow, div_one]
      rw [Real.zero_rpow (by norm_num)]
      norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hm1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
      have hm2 : (0 : ℝ) < (M + 2 : ℕ) := by positivity
      have hstep : ((M + 2 : ℕ) : ℝ) ^ (-2 : ℝ) ≤
          1 / ((M + 1 : ℕ) : ℝ) - 1 / ((M + 2 : ℕ) : ℝ) := by
        rw [Real.rpow_neg hm2.le, Real.rpow_two, ← one_div]
        have hdiff : 1 / ((M + 1 : ℕ) : ℝ) - 1 / ((M + 2 : ℕ) : ℝ) =
            1 / (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ)) := by
          field_simp [hm1.ne', hm2.ne']
          push_cast; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity) (by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hm2.le)
      linarith
  rcases N with _ | _ | M
  · simp
  · simp
  · have h := hmain M
    have hpos : 0 ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Any finite Euler subproduct over primes for `σ > 1` is bounded by `∑' m, m ^ (-σ)`. -/
lemma prod_prime_euler_le {σ : ℝ} (hσ : 1 < σ) (P : Finset Nat.Primes) :
    ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-σ))⁻¹ ≤ ∑' m : ℕ, (m : ℝ) ^ (-σ) := by
  have hre : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hp := riemannZeta_eulerProduct_hasProd hre
  have hre_t := (Complex.continuous_re.tendsto _).comp hp
  have hreal_prod : ∀ S : Finset Nat.Primes,
      (∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹).re =
        ∏ p ∈ S, (1 - (p.val : ℝ) ^ (-σ))⁻¹ := by
    intro S
    have hcast : ∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹ =
        ((∏ p ∈ S, (1 - (p.val : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun p _ => ?_
      have hp0 : (0 : ℝ) ≤ (p.val : ℝ) := Nat.cast_nonneg _
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hp0]
    rw [hcast, Complex.ofReal_re]
  have hge_one : ∀ p : Nat.Primes, 1 ≤ (1 - (p.val : ℝ) ^ (-σ))⁻¹ := by
    intro p
    have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
    have hlt1 : (p.val : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
    have hpos : 0 < 1 - (p.val : ℝ) ^ (-σ) := by linarith
    have hle1 : 1 - (p.val : ℝ) ^ (-σ) ≤ 1 := by linarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p.val) (-σ)]
    exact one_le_inv_iff₀.mpr ⟨hpos, hle1⟩
  have hle_zeta : ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-σ))⁻¹ ≤ (riemannZeta (σ : ℂ)).re := by
    refine ge_of_tendsto hre_t ?_
    filter_upwards [eventually_ge_atTop P] with S hPS
    dsimp only [Function.comp_apply]
    rw [hreal_prod S, ← Finset.prod_sdiff hPS]
    exact le_mul_of_one_le_left
      (Finset.prod_nonneg fun p _ => le_trans zero_le_one (hge_one p))
      (one_le_prod_real fun p _ => hge_one p)
  have hzeta_eq : (riemannZeta (σ : ℂ)).re = ∑' m : ℕ, (m : ℝ) ^ (-σ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hre]
    have hsummR : Summable (fun m : ℕ => (m : ℝ) ^ (-σ)) := by
      have h := Real.summable_nat_rpow_inv.mpr hσ
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using h
    have hsumm : Summable (fun m : ℕ => 1 / ((m : ℂ) ^ (σ : ℂ))) := by
      refine (Complex.ofRealCLM.summable hsummR).congr fun m => ?_
      dsimp only [Complex.ofRealCLM_apply]
      rcases m with _ | m
      · simp only [Nat.cast_zero]
        rw [Real.zero_rpow (by linarith), Complex.ofReal_zero,
          Complex.zero_cpow (by exact_mod_cast (by linarith : σ ≠ 0)), div_zero]
      · have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [Real.rpow_neg hm, Complex.ofReal_inv, Complex.ofReal_cpow hm, Complex.ofReal_natCast, one_div]
    rw [Complex.re_tsum hsumm]
    refine tsum_congr fun m => ?_
    rcases m with _ | m
    · simp only [Nat.cast_zero]
      rw [Complex.zero_cpow (by exact_mod_cast (by linarith : σ ≠ 0)), div_zero, Complex.zero_re,
        Real.zero_rpow (by linarith)]
    · have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hm, ← Complex.ofReal_one,
        ← Complex.ofReal_div, Complex.ofReal_re, one_div, Real.rpow_neg hm]
  linarith

variable (K : Type) [Field K] [NumberField K]

/-- Upper bound `‖dedekindZeta K s‖ ≤ 3 ^ finrank ℚ K` for `3/2 ≤ s.re`. -/
theorem norm_dedekindZeta_le_three_pow {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖dedekindZeta K s‖ ≤ (3 : ℝ) ^ Module.finrank ℚ K := by
  have hs1 : 1 < s.re := by linarith
  have heuler := Artin.Dedekind.euler K hs1
  have hnorm_t := (continuous_norm.tendsto _).comp heuler
  refine le_of_tendsto' hnorm_t fun S => ?_
  dsimp only [Function.comp_apply]
  rw [norm_prod]
  let P : Finset Nat.Primes := S.image FinPlace.resPrime
  have hsub : S ⊆ P.biUnion (fun p => pPlaces K p.val) := by
    intro v hv
    rw [Finset.mem_biUnion]
    exact ⟨v.resPrime, Finset.mem_image_of_mem _ hv, mem_pPlaces.mpr rfl⟩
  have hterm : ∀ v : FinPlace K,
      ‖(1 - Artin.Dedekind.weight K s v.asIdeal)⁻¹‖ ≤
        (1 - (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ := by
    intro v
    have hp2 : (2 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.prop.two_le
    have hf1 : 1 ≤ v.f := FinPlace.f_pos v
    have habs_ge : (v.resPrime.val : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      rw [v.absNorm_eq]
      exact_mod_cast Nat.le_self_pow (by omega) v.resPrime.val
    have habs_pos : (0 : ℝ) < v.asIdeal.absNorm := by linarith
    have hw_norm : ‖Artin.Dedekind.weight K s v.asIdeal‖ ≤ (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)) := by
      simp only [Artin.Dedekind.weight, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.neg_re]
      calc
        (v.asIdeal.absNorm : ℝ) ^ (-s.re) ≤ (v.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) habs_ge (by norm_num)
    have hlt1 : (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
    have hden_ge : 1 - (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        ‖1 - Artin.Dedekind.weight K s v.asIdeal‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (Artin.Dedekind.weight K s v.asIdeal)
      rw [norm_one] at htri
      linarith
    rw [norm_inv]
    exact inv_anti₀ (by linarith) hden_ge
  have hge1 : ∀ p : Nat.Primes, 1 ≤ (1 - (p.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ := by
    intro p
    have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
    have hlt1 : (p.val : ℝ) ^ (-(3 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
    exact one_le_inv_iff₀.mpr ⟨by linarith, by linarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p.val) (-(3 / 2 : ℝ))]⟩
  have hdisj : Set.PairwiseDisjoint (P : Set Nat.Primes) (fun p => pPlaces K p.val) := by
    intro p₁ _ p₂ _ hne
    exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
      hne (Subtype.ext ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2)))
  calc
    ∏ v ∈ S, ‖(1 - Artin.Dedekind.weight K s v.asIdeal)⁻¹‖
      ≤ ∏ v ∈ S, (1 - (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ :=
        prod_le_prod_nonneg (fun _ _ => norm_nonneg _) (fun v _ => hterm v)
    _ ≤ ∏ v ∈ P.biUnion (fun p => pPlaces K p.val), (1 - (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ := by
        rw [← Finset.prod_sdiff hsub]
        exact le_mul_of_one_le_left
          (Finset.prod_nonneg fun v _ => le_trans zero_le_one (hge1 v.resPrime))
          (one_le_prod_real fun v _ => hge1 v.resPrime)
    _ = ∏ p ∈ P, ∏ v ∈ pPlaces K p.val, (1 - (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ :=
        Finset.prod_biUnion hdisj
    _ = ∏ p ∈ P, ((1 - (p.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹) ^ (pPlaces K p.val).card := by
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Finset.prod_congr rfl (fun v hv => by rw [mem_pPlaces.mp hv]), Finset.prod_const]
    _ ≤ ∏ p ∈ P, ((1 - (p.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹) ^ Module.finrank ℚ K := by
        refine prod_le_prod_nonneg (fun p _ => pow_nonneg (le_trans zero_le_one (hge1 p)) _) fun p _ => ?_
        have _ : Fact p.val.Prime := ⟨p.prop⟩
        exact pow_le_pow_right₀ (hge1 p) (card_pPlaces_le K p.val)
    _ = (∏ p ∈ P, (1 - (p.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹) ^ Module.finrank ℚ K := by
        rw [Finset.prod_pow]
    _ ≤ 3 ^ Module.finrank ℚ K :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun p _ => le_trans zero_le_one (hge1 p))
          ((prod_prime_euler_le (by norm_num : (1 : ℝ) < 3 / 2) P).trans tsum_rpow_neg_three_halves_le) _

/-- Lower bound `(1/2) ^ finrank ℚ K ≤ ‖dedekindZeta K s‖` for `2 ≤ s.re`. -/
theorem norm_dedekindZeta_ge_half_pow {s : ℂ} (hs : 2 ≤ s.re) :
    (1 / 2 : ℝ) ^ Module.finrank ℚ K ≤ ‖dedekindZeta K s‖ := by
  have hs1 : 1 < s.re := by linarith
  have heuler := Artin.Dedekind.euler K hs1
  have hnorm_t := (continuous_norm.tendsto _).comp heuler
  refine ge_of_tendsto' hnorm_t fun S => ?_
  dsimp only [Function.comp_apply]
  rw [norm_prod]
  let P : Finset Nat.Primes := S.image FinPlace.resPrime
  have hsub : S ⊆ P.biUnion (fun p => pPlaces K p.val) := by
    intro v hv
    rw [Finset.mem_biUnion]
    exact ⟨v.resPrime, Finset.mem_image_of_mem _ hv, mem_pPlaces.mpr rfl⟩
  have hterm : ∀ v : FinPlace K,
      1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ) ≤
        ‖(1 - Artin.Dedekind.weight K s v.asIdeal)⁻¹‖ := by
    intro v
    have hp2 : (2 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.prop.two_le
    have hf1 : 1 ≤ v.f := FinPlace.f_pos v
    have habs_ge : (v.resPrime.val : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      rw [v.absNorm_eq]
      exact_mod_cast Nat.le_self_pow (by omega) v.resPrime.val
    have habs_pos : (0 : ℝ) < v.asIdeal.absNorm := by linarith
    have hw_norm : ‖Artin.Dedekind.weight K s v.asIdeal‖ ≤ (v.resPrime.val : ℝ) ^ (-2 : ℝ) := by
      simp only [Artin.Dedekind.weight, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.neg_re]
      calc
        (v.asIdeal.absNorm : ℝ) ^ (-s.re) ≤ (v.asIdeal.absNorm : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (v.resPrime.val : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) habs_ge (by norm_num)
    have hlt1 : (v.resPrime.val : ℝ) ^ (-2 : ℝ) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
    have hden_pos : 0 < ‖1 - Artin.Dedekind.weight K s v.asIdeal‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (Artin.Dedekind.weight K s v.asIdeal)
      rw [norm_one] at htri
      linarith
    have htri : ‖1 - Artin.Dedekind.weight K s v.asIdeal‖ ≤ 1 + (v.resPrime.val : ℝ) ^ (-2 : ℝ) := by
      calc
        ‖1 - Artin.Dedekind.weight K s v.asIdeal‖ ≤ ‖(1 : ℂ)‖ + ‖Artin.Dedekind.weight K s v.asIdeal‖ :=
          norm_sub_le _ _
        _ ≤ 1 + (v.resPrime.val : ℝ) ^ (-2 : ℝ) := by rw [norm_one]; linarith
    have hprod_le : (1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ)) *
        ‖1 - Artin.Dedekind.weight K s v.asIdeal‖ ≤ 1 := by
      calc
        (1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ)) * ‖1 - Artin.Dedekind.weight K s v.asIdeal‖
          ≤ (1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ)) * (1 + (v.resPrime.val : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left htri (by linarith)
        _ ≤ 1 := by nlinarith [sq_nonneg ((v.resPrime.val : ℝ) ^ (-2 : ℝ))]
    rw [norm_inv, ← one_div, le_div_iff₀ hden_pos]
    exact hprod_le
  have hmem01 : ∀ p : Nat.Primes, 0 < 1 - (p.val : ℝ) ^ (-2 : ℝ) ∧ 1 - (p.val : ℝ) ^ (-2 : ℝ) ≤ 1 := by
    intro p
    have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
    have hlt1 : (p.val : ℝ) ^ (-2 : ℝ) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
    exact ⟨by linarith, by linarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p.val) (-2 : ℝ)]⟩
  have hdisj : Set.PairwiseDisjoint (P : Set Nat.Primes) (fun p => pPlaces K p.val) := by
    intro p₁ _ p₂ _ hne
    exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
      hne (Subtype.ext ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2)))
  have hprod_ge : (1 / 2 : ℝ) ^ Module.finrank ℚ K ≤
      ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)) ^ Module.finrank ℚ K := by
    have hpow_eq : (∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ))) ^ Module.finrank ℚ K =
        ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)) ^ Module.finrank ℚ K := (Finset.prod_pow _ _ _).symm
    rw [← hpow_eq, one_div]
    have hpos_prod : 0 < ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)) :=
      Finset.prod_pos fun p _ => (hmem01 p).1
    have hinv_eq : (∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)))⁻¹ =
        ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ))⁻¹ := by rw [Finset.prod_inv_distrib]
    have hle2 : (∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)))⁻¹ ≤ 2 := by
      rw [hinv_eq]
      exact (prod_prime_euler_le (by norm_num : (1 : ℝ) < 2) P).trans tsum_rpow_neg_two_le
    have hge_half : (2 : ℝ)⁻¹ ≤ ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)) := by
      rw [inv_le_comm₀ (by norm_num) hpos_prod]
      exact hle2
    exact pow_le_pow_left₀ (by positivity) hge_half _
  calc
    (1 / 2 : ℝ) ^ Module.finrank ℚ K
      ≤ ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)) ^ Module.finrank ℚ K := hprod_ge
    _ ≤ ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)) ^ (pPlaces K p.val).card := by
        refine prod_le_prod_nonneg (fun p _ => pow_nonneg (hmem01 p).1.le _) fun p _ => ?_
        have _ : Fact p.val.Prime := ⟨p.prop⟩
        exact pow_le_pow_of_le_one (hmem01 p).1.le (hmem01 p).2 (card_pPlaces_le K p.val)
    _ = ∏ p ∈ P, ∏ v ∈ pPlaces K p.val, (1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ)) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Finset.prod_congr rfl (fun v hv => by rw [mem_pPlaces.mp hv]), Finset.prod_const]
    _ = ∏ v ∈ P.biUnion (fun p => pPlaces K p.val), (1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ)) :=
        (Finset.prod_biUnion hdisj).symm
    _ ≤ ∏ v ∈ S, (1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ)) := by
        rw [← Finset.prod_sdiff hsub]
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun v _ => (hmem01 v.resPrime).1.le)
          (prod_le_one_real (fun v _ => (hmem01 v.resPrime).1.le) fun v _ => (hmem01 v.resPrime).2)
    _ ≤ ∏ v ∈ S, ‖(1 - Artin.Dedekind.weight K s v.asIdeal)⁻¹‖ :=
        prod_le_prod_nonneg (fun v _ => (hmem01 v.resPrime).1.le) (fun v _ => hterm v)

end EulerBounds

section BoundaryAndCrudeStrip

variable (K : Type) [Field K] [NumberField K]

/-- On the line `Re(z) = -1/2`, `(1 : Hecke K).invArch z ≠ 0`. -/
lemma invArch_ne_zero_neg_half (t : ℝ) :
    (1 : Hecke K).invArch (⟨-1 / 2, t⟩ : ℂ) ≠ 0 := by
  unfold Hecke.invArch
  refine Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero ?_
  by_cases hw : w.IsReal
  · simp only [Hecke.gammaFactor, hw, ite_true, Hecke.parityBit_one, Nat.cast_zero, add_zero,
      Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero fun m hm => ?_)
    · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      exact Complex.exp_ne_zero _
    · have hre := congrArg Complex.re hm
      simp at hre
      rcases m with _ | m
      · simp at hre
      · push_cast at hre; linarith
  · simp only [Hecke.gammaFactor, hw, ite_false, Complex.Gammaℂ_def]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (mul_ne_zero (mul_ne_zero (by norm_num) ?_) (Complex.Gamma_ne_zero fun m hm => ?_))
    · rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    · have hre := congrArg Complex.re hm
      simp at hre
      rcases m with _ | m
      · simp at hre
      · push_cast at hre; linarith

/-- Boundary bound on `Re(z) = 3/2` for `g z / (z + 2)^(n + 1)`. -/
lemma norm_scaled_three_halves {g : ℂ → ℂ} (hg : IsContinuation K g) (z : ℂ) (hz : z.re = 3 / 2) :
    ‖g z / (z + 2) ^ (Module.finrank ℚ K + 1)‖ ≤
      (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| := by
  have hz1 : 1 < z.re := by linarith
  rw [hg.eqOn z hz1, norm_div, norm_mul, norm_pow]
  have hzeta := norm_dedekindZeta_le_three_pow K (by linarith : 3 / 2 ≤ z.re)
  have hz2_ge : 1 ≤ ‖z + 2‖ := by
    have hre : (z + 2).re = 7 / 2 := by simp [hz]; norm_num
    have := Complex.re_le_norm (z + 2)
    linarith
  have hz1_le : ‖z - 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp [hz]
    nlinarith
  have hd_ge : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
    exact_mod_cast this
  have hpow_ge : 1 ≤ ‖z + 2‖ ^ Module.finrank ℚ K := one_le_pow₀ hz2_ge
  have hdiv_le : ‖z - 1‖ * ‖dedekindZeta K z‖ / ‖z + 2‖ ^ (Module.finrank ℚ K + 1) ≤
      ‖dedekindZeta K z‖ := by
    rw [pow_succ', div_le_iff₀ (by positivity)]
    calc
      ‖z - 1‖ * ‖dedekindZeta K z‖ ≤ ‖z + 2‖ * ‖dedekindZeta K z‖ :=
        mul_le_mul_of_nonneg_right hz1_le (norm_nonneg _)
      _ ≤ ‖dedekindZeta K z‖ * (‖z + 2‖ * ‖z + 2‖ ^ Module.finrank ℚ K) := by
        rw [mul_comm (‖z + 2‖), ← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hpow_ge
  calc
    ‖z - 1‖ * ‖dedekindZeta K z‖ / ‖z + 2‖ ^ (Module.finrank ℚ K + 1)
      ≤ ‖dedekindZeta K z‖ := hdiv_le
    _ ≤ (3 : ℝ) ^ Module.finrank ℚ K := hzeta
    _ ≤ (6 : ℝ) ^ Module.finrank ℚ K := by gcongr; norm_num
    _ ≤ (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| :=
        le_mul_of_one_le_right (by positivity) hd_ge

/-- Boundary bound on `Re(z) = -1/2` for `g z / (z + 2)^(n + 1)`. -/
lemma norm_scaled_neg_half {g : ℂ → ℂ} (hg : IsContinuation K g) (z : ℂ) (hz : z.re = -1 / 2) :
    ‖g z / (z + 2) ^ (Module.finrank ℚ K + 1)‖ ≤
      (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| := by
  have _ : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  let t : ℝ := z.im
  have hz_eq : z = (⟨-1 / 2, t⟩ : ℂ) := Complex.ext hz rfl
  rw [hz_eq]
  let w : ℂ := ⟨3 / 2, -t⟩
  have hne1 : (⟨-1 / 2, t⟩ : ℂ) ≠ 1 := by
    intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
  have hgz : g (⟨-1 / 2, t⟩ : ℂ) = ((⟨-1 / 2, t⟩ : ℂ) - 1) * (1 : Hecke K).L ∅ (⟨-1 / 2, t⟩ : ℂ) := by
    have hL := congrFun hg.meromorphicZeta_eq_L (⟨-1 / 2, t⟩ : ℂ)
    rw [← hL, meromorphicZeta, mul_div_cancel₀ _ (sub_ne_zero.mpr hne1)]
  have hLz : (1 : Hecke K).L ∅ (⟨-1 / 2, t⟩ : ℂ) =
      (1 : Hecke K).invArch (⟨-1 / 2, t⟩ : ℂ) * Thesis.Z (1 : Hecke K).standard 1 (⟨-1 / 2, t⟩ : ℂ) :=
    (1 : Hecke K).L_eq_arch_mul_Z (invArch_ne_zero_neg_half K t)
  have hinvW : (1 : Hecke K).invArch w ≠ 0 :=
    (1 : Hecke K).invArch_ne (by simp [w])
  have hLw : dedekindZeta K w =
      (1 : Hecke K).invArch w * Thesis.Z (1 : Hecke K).standard 1 w := by
    rw [← trivialL_eq_dedekindZeta K (by simp [w]; norm_num : (1 : ℝ) < w.re)]
    exact (1 : Hecke K).L_eq_arch_mul_Z hinvW
  have hnorm_L : ‖(1 : Hecke K).L ∅ (⟨-1 / 2, t⟩ : ℂ)‖ ≤
      (3 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
        (1 + |t|) ^ Module.finrank ℚ K := by
    rw [hLz, norm_mul, norm_Z_standard_neg_half K t]
    have hZeq : ‖Thesis.Z (1 : Hecke K).standard 1 w‖ =
        ‖dedekindZeta K w‖ / ‖(1 : Hecke K).invArch w‖ := by
      rw [hLw, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hinvW)]
    rw [hZeq]
    have hrearr : ‖(1 : Hecke K).invArch (⟨-1 / 2, t⟩ : ℂ)‖ *
        (|(NumberField.discr K : ℝ)| * (‖dedekindZeta K w‖ / ‖(1 : Hecke K).invArch w‖)) =
        ‖(1 : Hecke K).invArch (⟨-1 / 2, t⟩ : ℂ) / (1 : Hecke K).invArch w‖ *
          |(NumberField.discr K : ℝ)| * ‖dedekindZeta K w‖ := by
      rw [norm_div]; ring
    rw [hrearr]
    have h1 := norm_invArch_ratio_neg_half K t
    have h2 := norm_dedekindZeta_le_three_pow K (by simp [w] : (3 / 2 : ℝ) ≤ w.re)
    calc
      ‖(1 : Hecke K).invArch (⟨-1 / 2, t⟩ : ℂ) / (1 : Hecke K).invArch w‖ *
          |(NumberField.discr K : ℝ)| * ‖dedekindZeta K w‖
        ≤ (1 + |t|) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
            (3 : ℝ) ^ Module.finrank ℚ K := by
          gcongr
      _ = (3 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
            (1 + |t|) ^ Module.finrank ℚ K := by ring
  have hnorm_eq : ‖(⟨-1 / 2, t⟩ : ℂ) - 1‖ = ‖(⟨-1 / 2, t⟩ : ℂ) + 2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have hz2_pos : 0 < ‖(⟨-1 / 2, t⟩ : ℂ) + 2‖ := by
    have h := Complex.re_le_norm ((⟨-1 / 2, t⟩ : ℂ) + 2)
    simp at h; linarith
  have h1t_le : 1 + |t| ≤ 2 * ‖(⟨-1 / 2, t⟩ : ℂ) + 2‖ := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Complex.sq_norm, Complex.normSq_apply]
    simp
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [sq_nonneg (|t| - 1)]
  rw [hgz, norm_div, norm_mul, hnorm_eq, norm_pow, pow_succ',
    mul_div_mul_left _ _ hz2_pos.ne']
  calc
    ‖(1 : Hecke K).L ∅ (⟨-1 / 2, t⟩ : ℂ)‖ / ‖(⟨-1 / 2, t⟩ : ℂ) + 2‖ ^ Module.finrank ℚ K
      ≤ (3 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
          (1 + |t|) ^ Module.finrank ℚ K / ‖(⟨-1 / 2, t⟩ : ℂ) + 2‖ ^ Module.finrank ℚ K := by
        gcongr
    _ = (3 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
          ((1 + |t|) / ‖(⟨-1 / 2, t⟩ : ℂ) + 2‖) ^ Module.finrank ℚ K := by
        rw [div_pow]; ring
    _ ≤ (3 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
          (2 : ℝ) ^ Module.finrank ℚ K := by
        gcongr
        exact (div_le_iff₀ hz2_pos).mpr h1t_le
    _ = (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| := by
        rw [mul_right_comm, ← mul_pow]
        norm_num

/-- Uniform bound on `‖Complex.Gamma w‖` on any compact vertical strip `0 < a ≤ w.re ≤ b`. -/
lemma norm_Gamma_le_on_strip {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {w : ℂ}
    (h1 : a ≤ w.re) (h2 : w.re ≤ b) :
    ‖Complex.Gamma w‖ ≤ Real.Gamma a + Real.Gamma b := by
  have hw0 : 0 < w.re := lt_of_lt_of_le ha h1
  rw [Complex.Gamma_eq_integral hw0, Complex.GammaIntegral]
  have hint_a : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent ha
  have hint_b : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (b - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (lt_of_lt_of_le ha hab)
  have hdom : ∀ x ∈ Ioi (0 : ℝ),
      ‖(Real.exp (-x) : ℂ) * (x : ℂ) ^ (w - 1)‖ ≤
        Real.exp (-x) * x ^ (a - 1) + Real.exp (-x) * x ^ (b - 1) := by
    intro x hx
    have hx0 : 0 < x := hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases le_total x 1 with hle1 | hge1
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hx0 hle1 (by linarith))
        (Real.rpow_nonneg hx0.le _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hx0.le _)
        (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith))
  calc
    ‖∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (w - 1)‖
      ≤ ∫ x in Ioi (0 : ℝ), ‖(Real.exp (-x) : ℂ) * (x : ℂ) ^ (w - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi (0 : ℝ), (Real.exp (-x) * x ^ (a - 1) + Real.exp (-x) * x ^ (b - 1)) := by
        refine setIntegral_mono_on ?_ (hint_a.add hint_b) measurableSet_Ioi hdom
        have hint_w : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (w.re - 1)) (Ioi 0) :=
          Real.GammaIntegral_convergent hw0
        refine hint_w.congr_fun (fun x hx => ?_) measurableSet_Ioi
        have hx0 : 0 < x := hx
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re]
    _ = (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (a - 1)) +
          (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (b - 1)) :=
        integral_add hint_a hint_b
    _ = Real.Gamma a + Real.Gamma b := by
        rw [Real.Gamma_eq_integral ha, Real.Gamma_eq_integral (lt_of_lt_of_le ha hab)]

/-- Elementary bound `‖Complex.sin z‖ ≤ Real.exp |z.im|`. -/
lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  calc
    ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2
      ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp]
        simp
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        gcongr
        · exact le_abs_self _
        · exact neg_le_abs _
    _ = Real.exp |z.im| := by ring

/-- Bound on `‖(Complex.Gamma z)⁻¹‖` for `-1/2 ≤ z.re ≤ 3/2` and `1/4 ≤ ‖1 - z‖`. -/
lemma norm_inv_Gamma_le_of_strip {z : ℂ} (h1 : -1 / 2 ≤ z.re) (h2 : z.re ≤ 3 / 2)
    (h1z : 1 / 4 ≤ ‖1 - z‖) :
    ‖(Complex.Gamma z)⁻¹‖ ≤
      (4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) / Real.pi) * Real.exp (Real.pi * |z.im|) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsin_le : ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    refine (norm_sin_le_exp_abs_im _).trans_eq ?_
    simp [abs_mul, abs_of_pos hpi]
  by_cases hgz : Complex.Gamma z = 0
  · rw [hgz, inv_zero, norm_zero]
    have : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    have : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  · have href := Complex.Gamma_mul_Gamma_one_sub z
    have hsin_ne : Complex.sin (Real.pi * z) ≠ 0 := by
      intro hs0
      rw [hs0, div_zero] at href
      rcases mul_eq_zero.mp href with h0 | h0
      · exact hgz h0
      · have hpos : ∀ m : ℕ, 1 - z ≠ -m := by
          intro m hm
          have hre := congrArg Complex.re hm
          simp at hre
          rcases m with _ | m
          · simp at hre
            have him := congrArg Complex.im hm
            simp at him
            have hzeq : z = 1 := Complex.ext (by simp; linarith) (by simp; exact him)
            rw [hzeq, sub_self, norm_zero] at h1z
            norm_num at h1z
          · push_cast at hre; linarith
        exact Complex.Gamma_ne_zero hpos h0
    have hinv_eq : (Complex.Gamma z)⁻¹ = Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi := by
      have h1' : Complex.Gamma z * (Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi) = 1 := by
        calc
          Complex.Gamma z * (Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi)
            = (Complex.Gamma z * Complex.Gamma (1 - z)) * Complex.sin (Real.pi * z) / Real.pi := by ring
          _ = (Real.pi / Complex.sin (Real.pi * z)) * Complex.sin (Real.pi * z) / Real.pi := by rw [href]
          _ = 1 := by field_simp [hsin_ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      exact inv_eq_of_mul_eq_one_right h1'
    rw [hinv_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    have hG_le : ‖Complex.Gamma (1 - z)‖ ≤ 4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) := by
      by_cases hre : z.re ≤ 1 / 2
      · have hle := norm_Gamma_le_on_strip (a := 1 / 4) (b := 3 / 2) (by norm_num) (by norm_num)
          (w := 1 - z) (by simp; linarith) (by simp; linarith)
        have : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
        have : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
        linarith
      · have hre' : 1 / 2 < z.re := lt_of_not_ge hre
        have h1z_ne : 1 - z ≠ 0 := norm_pos_iff.mp (by linarith)
        have hshift : Complex.Gamma (2 - z) = (1 - z) * Complex.Gamma (1 - z) := by
          rw [show (2 : ℂ) - z = (1 - z) + 1 by ring, Complex.Gamma_add_one _ h1z_ne]
        have hnorm_eq : ‖Complex.Gamma (1 - z)‖ = ‖Complex.Gamma (2 - z)‖ / ‖1 - z‖ := by
          rw [hshift, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr h1z_ne)]
        rw [hnorm_eq]
        have h2le := norm_Gamma_le_on_strip (a := 1 / 4) (b := 3 / 2) (by norm_num) (by norm_num)
          (w := 2 - z) (by simp; linarith) (by simp; linarith)
        calc
          ‖Complex.Gamma (2 - z)‖ / ‖1 - z‖
            ≤ (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) / (1 / 4) :=
              div_le_div₀ (by positivity) h2le (by norm_num) h1z
          _ = 4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) := by ring
    calc
      ‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (Real.pi * z)‖ / Real.pi
        ≤ (4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2))) * Real.exp (Real.pi * |z.im|) / Real.pi := by
          gcongr
      _ = (4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) / Real.pi) * Real.exp (Real.pi * |z.im|) := by
          ring

/-- Exponential bound on `‖(1 : Hecke K).invArch z‖` on `-1/2 ≤ z.re ≤ 3/2` away from `z = 1`. -/
lemma norm_invArch_strip_bound :
    ∃ C > 0, ∃ A > 0, ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 → 1 / 2 ≤ ‖1 - z‖ →
      ‖(1 : Hecke K).invArch z‖ ≤ C * Real.exp (A * |z.im|) := by
  let M₀ : ℝ := max 1 (4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) / Real.pi)
  let Cw : ℝ := (2 * Real.pi) ^ (3 / 2 : ℝ) * M₀
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCw : 0 < Cw := by positivity
  refine ⟨Cw ^ Fintype.card (InfinitePlace K), by positivity,
    (Fintype.card (InfinitePlace K) : ℝ) * Real.pi + 1, by positivity, fun z h1 h2 h1z => ?_⟩
  unfold Hecke.invArch
  rw [norm_prod]
  have heach : ∀ w : InfinitePlace K,
      ‖((1 : Hecke K).gammaFactor w z)⁻¹‖ ≤ Cw * Real.exp (Real.pi * |z.im|) := by
    intro w
    by_cases hw : w.IsReal
    · simp only [Hecke.gammaFactor, hw, ite_true, Hecke.parityBit_one, Nat.cast_zero, add_zero,
        Complex.Gammaℝ_def, mul_inv, norm_mul]
      have hpi_inv : ‖((Real.pi : ℂ) ^ (-z / 2))⁻¹‖ ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) := by
        rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_neg Real.pi_pos.le]
        have hexp : -(-z / 2).re ≤ 3 / 2 := by simp; linarith
        calc
          Real.pi ^ (-(-z / 2).re) ≤ Real.pi ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hexp
          _ ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow Real.pi_pos.le (by linarith [Real.pi_pos]) (by norm_num)
      have h1z2 : 1 / 4 ≤ ‖1 - z / 2‖ := by
        have hre := Complex.re_le_norm (1 - z / 2)
        simp at hre
        linarith
      have hG := norm_inv_Gamma_le_of_strip (z := z / 2) (by simp; linarith) (by simp; linarith) h1z2
      have him2 : |(z / 2).im| ≤ |z.im| := by
        have h : (z / 2).im = z.im / 2 := by simp
        rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg z.im]
      have hG' : ‖(Complex.Gamma (z / 2))⁻¹‖ ≤ M₀ * Real.exp (Real.pi * |z.im|) := by
        calc
          ‖(Complex.Gamma (z / 2))⁻¹‖
            ≤ (4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) / Real.pi) *
                Real.exp (Real.pi * |(z / 2).im|) := hG
          _ ≤ M₀ * Real.exp (Real.pi * |z.im|) := by
              gcongr
              exact le_max_right _ _
      calc
        ‖((Real.pi : ℂ) ^ (-z / 2))⁻¹‖ * ‖(Complex.Gamma (z / 2))⁻¹‖
          ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) * (M₀ * Real.exp (Real.pi * |z.im|)) :=
            mul_le_mul hpi_inv hG' (norm_nonneg _) (by positivity)
        _ = Cw * Real.exp (Real.pi * |z.im|) := by ring
    · simp only [Hecke.gammaFactor, hw, ite_false, Complex.Gammaℂ_def, mul_inv, norm_mul]
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have h2pi_inv : ‖((2 * (Real.pi : ℂ)) ^ (-z))⁻¹‖ ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) := by
        rw [norm_inv, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, ← Real.rpow_neg h2pi_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by simp; linarith)
      have hG := norm_inv_Gamma_le_of_strip h1 h2 (by linarith)
      have hG' : ‖(Complex.Gamma z)⁻¹‖ ≤ M₀ * Real.exp (Real.pi * |z.im|) :=
        hG.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      have hpref : ‖(Real.pi : ℂ)⁻¹‖ * ‖(2 : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
        have h1' : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
        have h2' : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
        nlinarith [inv_nonneg.mpr Real.pi_pos.le]
      calc
        ‖(Real.pi : ℂ)⁻¹‖ * (‖(2 : ℂ)⁻¹‖ * ‖((2 * (Real.pi : ℂ)) ^ (-z))⁻¹‖ * ‖(Complex.Gamma z)⁻¹‖)
          = (‖(Real.pi : ℂ)⁻¹‖ * ‖(2 : ℂ)⁻¹‖) *
              (‖((2 * (Real.pi : ℂ)) ^ (-z))⁻¹‖ * ‖(Complex.Gamma z)⁻¹‖) := by ring
        _ ≤ 1 * ((2 * Real.pi) ^ (3 / 2 : ℝ) * (M₀ * Real.exp (Real.pi * |z.im|))) :=
            mul_le_mul hpref (mul_le_mul h2pi_inv hG' (norm_nonneg _) (by positivity))
              (by positivity) zero_le_one
        _ = Cw * Real.exp (Real.pi * |z.im|) := by ring
  calc
    ∏ w : InfinitePlace K, ‖((1 : Hecke K).gammaFactor w z)⁻¹‖
      ≤ ∏ _w : InfinitePlace K, (Cw * Real.exp (Real.pi * |z.im|)) := by
        gcongr with w _
        exact heach w
    _ = Cw ^ Fintype.card (InfinitePlace K) *
          Real.exp ((Fintype.card (InfinitePlace K) : ℝ) * Real.pi * |z.im|) := by
        rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
    _ ≤ Cw ^ Fintype.card (InfinitePlace K) *
          Real.exp (((Fintype.card (InfinitePlace K) : ℝ) * Real.pi + 1) * |z.im|) := by
        gcongr
        nlinarith [abs_nonneg z.im]

/-- Helper 1: lower bound on `‖(1 - exp (-w)) * (1 - exp (1 - w))‖` on the boundary of each
periodic rectangle `[-1/2, 3/2] × [(2k-1)π, (2k+1)π]`. -/
lemma norm_periodic_denom_edge_ge (k : ℤ) (w : ℂ)
    (hedge : w.re = -1 / 2 ∨ w.re = 3 / 2 ∨
      w.im = (2 * k - 1 : ℝ) * Real.pi ∨ w.im = (2 * k + 1 : ℝ) * Real.pi) :
    (1 - Real.exp (-1 / 2)) ^ 2 ≤ ‖(1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w))‖ := by
  rw [norm_mul]
  have h1e : 0 < 1 - Real.exp (-1 / 2) := by
    have : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hhalf : 1 - Real.exp (-1 / 2) ≤ Real.exp (1 / 2) - 1 := by
    have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [sq_nonneg (Real.exp (1 / 2) - 1), Real.exp_pos (1 / 2 : ℝ), Real.exp_pos (-1 / 2 : ℝ)]
  have hc0_le : (1 - Real.exp (-1 / 2)) ^ 2 ≤ 1 := by
    have : 1 - Real.exp (-1 / 2) ≤ 1 := by linarith [Real.exp_pos (-1 / 2 : ℝ)]
    nlinarith
  rcases hedge with hre | hre | him | him
  · have h1 : 1 - Real.exp (-1 / 2) ≤ ‖1 - Complex.exp (-w)‖ := by
      have ht := norm_sub_norm_le (Complex.exp (-w)) 1
      rw [norm_sub_rev, norm_one, Complex.norm_exp, Complex.neg_re, hre] at ht
      norm_num at ht; linarith
    have h2 : 1 - Real.exp (-1 / 2) ≤ ‖1 - Complex.exp (1 - w)‖ := by
      have ht := norm_sub_norm_le (Complex.exp (1 - w)) 1
      rw [norm_sub_rev, norm_one, Complex.norm_exp, Complex.sub_re, Complex.one_re, hre] at ht
      have hexp : Real.exp (1 / 2) ≤ Real.exp (1 - -1 / 2) := Real.exp_le_exp.mpr (by norm_num)
      linarith
    rw [sq]; exact mul_le_mul h1 h2 h1e.le (norm_nonneg _)
  · have h1 : 1 - Real.exp (-1 / 2) ≤ ‖1 - Complex.exp (-w)‖ := by
      have ht := norm_sub_norm_le (1 : ℂ) (Complex.exp (-w))
      rw [norm_one, Complex.norm_exp, Complex.neg_re, hre] at ht
      have hexp : Real.exp (-(3 / 2)) ≤ Real.exp (-1 / 2) := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have h2 : 1 - Real.exp (-1 / 2) ≤ ‖1 - Complex.exp (1 - w)‖ := by
      have ht := norm_sub_norm_le (1 : ℂ) (Complex.exp (1 - w))
      rw [norm_one, Complex.norm_exp, Complex.sub_re, Complex.one_re, hre] at ht
      norm_num at ht; linarith
    rw [sq]; exact mul_le_mul h1 h2 h1e.le (norm_nonneg _)
  · have hexp_odd (r : ℝ) : Complex.exp (⟨r, -((2 * k - 1 : ℝ) * Real.pi)⟩ : ℂ) = -(Real.exp r : ℂ) := by
      have harg : (⟨r, -((2 * k - 1 : ℝ) * Real.pi)⟩ : ℂ) =
          (r : ℂ) + (Real.pi * Complex.I) - (k : ℤ) * (2 * Real.pi * Complex.I) := by
        apply Complex.ext <;> simp; ring
      rw [harg, Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I,
        Complex.exp_int_mul_two_pi_mul_I, div_one, Complex.ofReal_exp]
      ring
    have h1 : 1 ≤ ‖1 - Complex.exp (-w)‖ := by
      have heq : -w = ⟨-w.re, -((2 * k - 1 : ℝ) * Real.pi)⟩ := Complex.ext (by simp) (by simp [him])
      rw [heq, hexp_odd, sub_neg_eq_add,
        show (1 : ℂ) + (Real.exp (-w.re) : ℂ) = ((1 + Real.exp (-w.re) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.exp_pos (-w.re)]
    have h2 : 1 ≤ ‖1 - Complex.exp (1 - w)‖ := by
      have heq : 1 - w = ⟨1 - w.re, -((2 * k - 1 : ℝ) * Real.pi)⟩ := Complex.ext (by simp) (by simp [him])
      rw [heq, hexp_odd, sub_neg_eq_add,
        show (1 : ℂ) + (Real.exp (1 - w.re) : ℂ) = ((1 + Real.exp (1 - w.re) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.exp_pos (1 - w.re)]
    exact hc0_le.trans (by nlinarith)
  · have hexp_odd (r : ℝ) : Complex.exp (⟨r, -((2 * k + 1 : ℝ) * Real.pi)⟩ : ℂ) = -(Real.exp r : ℂ) := by
      have harg : (⟨r, -((2 * k + 1 : ℝ) * Real.pi)⟩ : ℂ) =
          (r : ℂ) - (Real.pi * Complex.I) - (k : ℤ) * (2 * Real.pi * Complex.I) := by
        apply Complex.ext <;> simp; ring
      rw [harg, Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_mul_I,
        Complex.exp_int_mul_two_pi_mul_I, div_one, Complex.ofReal_exp]
      ring
    have h1 : 1 ≤ ‖1 - Complex.exp (-w)‖ := by
      have heq : -w = ⟨-w.re, -((2 * k + 1 : ℝ) * Real.pi)⟩ := Complex.ext (by simp) (by simp [him])
      rw [heq, hexp_odd, sub_neg_eq_add,
        show (1 : ℂ) + (Real.exp (-w.re) : ℂ) = ((1 + Real.exp (-w.re) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.exp_pos (-w.re)]
    have h2 : 1 ≤ ‖1 - Complex.exp (1 - w)‖ := by
      have heq : 1 - w = ⟨1 - w.re, -((2 * k + 1 : ℝ) * Real.pi)⟩ := Complex.ext (by simp) (by simp [him])
      rw [heq, hexp_odd, sub_neg_eq_add,
        show (1 : ℂ) + (Real.exp (1 - w.re) : ℂ) = ((1 + Real.exp (1 - w.re) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.exp_pos (1 - w.re)]
    exact hc0_le.trans (by nlinarith)

/-- Helper 2a: explicit formula for `Tate.denom 1 a w` when `moduleCharacter a = exp 1`. -/
lemma denom_eq_periodic (a : Idele K) (ha_mc : Idele.moduleCharacter a = Real.exp 1) (w : ℂ) :
    Tate.denom 1 a w = (1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w)) := by
  have hdelta : ∀ u : ℂ, Tate.delta 1 a u = 1 - Complex.exp (-u) := by
    intro u
    rw [Tate.delta, Hecke.zetaTwist_apply, Hecke.one_apply, map_inv, ha_mc]
    change 1 - (1 : ℂ) * (((Real.exp 1)⁻¹ : ℝ) : ℂ) ^ u = 1 - Complex.exp (-u)
    rw [one_mul, ← Real.exp_neg, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp; exact Real.pi_pos.le), neg_one_mul]
  rw [Tate.denom, hdelta w, hdelta (w - 1), show -(w - 1) = 1 - w by ring]

/-- Helper 2b: global entire identity relating `denom 1 a * g` to the centered Tate integral. -/
lemma denom_mul_continuation_eq {g : ℂ → ℂ} (hg : IsContinuation K g)
    (a : Idele K) (ha_ne : Idele.moduleCharacter a ≠ 1) (w : ℂ) :
    Tate.denom 1 a w * g w =
      (w - 1) * (1 : Hecke K).invArch w *
        Tate.zeta (Tate.centered (thetaStar (1 : Hecke K).standard) a) 1 w := by
  have _ : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hpair := (1 : Hecke K).test_standard.zetaPair
  have hL_ent : Differentiable ℂ (fun s => Tate.denom 1 a s * g s) := fun s =>
    (Tate.denom_analytic 1 a s).differentiableAt.mul (hg.entire s)
  have hR_ent : Differentiable ℂ (fun s => (s - 1) * (1 : Hecke K).invArch s *
      Tate.zeta (Tate.centered (thetaStar (1 : Hecke K).standard) a) 1 s) := fun s =>
    (((differentiableAt_id.sub (differentiableAt_const 1)).mul
      ((1 : Hecke K).analyticAt_invArch s).differentiableAt).mul
      (hpair.center_analytic 1 a s).differentiableAt)
  have heq := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2)
    (fun s _ => hL_ent.analyticAt s) (fun s _ => hR_ent.analyticAt s) (by
      filter_upwards [Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with s hs
      have hne1 : s ≠ 1 := by rintro rfl; simp at hs
      have hinv : (1 : Hecke K).invArch s ≠ 0 := (1 : Hecke K).invArch_ne (by linarith)
      have hL := congrFun hg.meromorphicZeta_eq_L s
      have hgs : g s = (s - 1) * (1 : Hecke K).L ∅ s := by
        rw [← hL, meromorphicZeta, mul_div_cancel₀ _ (sub_ne_zero.mpr hne1)]
      have hLs : (1 : Hecke K).L ∅ s = (1 : Hecke K).invArch s * Thesis.Z (1 : Hecke K).standard 1 s :=
        (1 : Hecke K).L_eq_arch_mul_Z hinv
      have hZs : Thesis.Z (1 : Hecke K).standard 1 s =
          Tate.zeta (Tate.centered (thetaStar (1 : Hecke K).standard) a) 1 s / Tate.denom 1 a s := by
        have h1 := hpair.completed_eq 1 hs
        have h2 := hpair.left.raw_eq 1 ha_ne hs
        rw [Thesis.Z, h1, ← h2, Tate.raw, Pi.div_apply]
      have hdn : Tate.denom 1 a s ≠ 0 := Tate.denom_ne 1 ha_ne hs
      rw [hgs, hLs, hZs]
      field_simp [hdn])
  exact congrFun heq w

/-- Helper 2c: uniform bound on any centered Tate integral in the vertical strip `[-1/2, 3/2]`. -/
lemma norm_Tate_zeta_of_pair {F G : Idele K → ℂ} (hp : Tate.Pair F G 0 0)
    (hF : Tate.Regular F) (hG : Tate.Regular G) :
    ∃ M > 0, ∀ w : ℂ, -1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
      ‖Tate.zeta F 1 w‖ ≤ M := by
  have hint_hi : Integrable (Tate.twist F 1 (3 / 2 : ℂ)) (Idele.classSlice K) :=
    hp.center_integrable 1 hF hG (3 / 2 : ℂ)
  have hint_lo : Integrable (Tate.twist F 1 (-1 / 2 : ℂ)) (Idele.classSlice K) :=
    hp.center_integrable 1 hF hG (-1 / 2 : ℂ)
  let M : ℝ := (∫ t, ‖Tate.twist F 1 (3 / 2 : ℂ) t‖ ∂Idele.classSlice K) +
    (∫ t, ‖Tate.twist F 1 (-1 / 2 : ℂ) t‖ ∂Idele.classSlice K) + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∫ t, ‖Tate.twist F 1 (3 / 2 : ℂ) t‖ ∂Idele.classSlice K :=
      integral_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ ∫ t, ‖Tate.twist F 1 (-1 / 2 : ℂ) t‖ ∂Idele.classSlice K :=
      integral_nonneg fun _ => norm_nonneg _
    dsimp only [M]; linarith
  refine ⟨M, hM_pos, fun w hw1 hw2 => ?_⟩
  unfold Tate.zeta
  calc
    ‖∫ t, Tate.twist F 1 w t ∂Idele.classSlice K‖
      ≤ ∫ t, ‖Tate.twist F 1 w t‖ ∂Idele.classSlice K :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, (‖Tate.twist F 1 (3 / 2 : ℂ) t‖ + ‖Tate.twist F 1 (-1 / 2 : ℂ) t‖)
          ∂Idele.classSlice K := by
        refine integral_mono (hp.center_integrable 1 hF hG w).norm (hint_hi.norm.add hint_lo.norm) fun t => ?_
        simp only [Tate.twist, norm_mul, Hecke.norm_zetaTwist, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hmt := Idele.moduleCharacter_pos t
        have hre_hi : ((3 / 2 : ℂ)).re = 3 / 2 := by norm_num
        have hre_lo : ((-1 / 2 : ℂ)).re = -1 / 2 := by norm_num
        rw [hre_hi, hre_lo]
        rcases le_total 1 (Idele.moduleCharacter t) with hge | hle
        · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le hge hw2) (by positivity)
        · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge hmt hle hw1)
    _ = (∫ t, ‖Tate.twist F 1 (3 / 2 : ℂ) t‖ ∂Idele.classSlice K) +
        (∫ t, ‖Tate.twist F 1 (-1 / 2 : ℂ) t‖ ∂Idele.classSlice K) :=
        integral_add hint_hi.norm hint_lo.norm
    _ ≤ M := by dsimp only [M]; linarith

/-- Helper 2: combine periodic denominator identity and centered-integral bound on `[-1/2, 3/2]`. -/
lemma exists_periodic_denom_bound {g : ℂ → ℂ} (hg : IsContinuation K g) :
    ∃ M > 0, ∀ w : ℂ, -1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
      ‖(1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w)) * g w‖ ≤
        M * ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ := by
  obtain ⟨a, ha_mc, _⟩ := Tate.exists_exp (1 : Hecke K) 1
  have ha_ne : Idele.moduleCharacter a ≠ 1 := by
    rw [ha_mc]; exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  have hpair := (1 : Hecke K).test_standard.zetaPair
  obtain ⟨u, v, hp⟩ := hpair.pair
  obtain ⟨M, hM, hbd⟩ := norm_Tate_zeta_of_pair K (hp.centered a) (hpair.left.centered a) (hpair.right.centered a⁻¹)
  refine ⟨M, hM, fun w hw1 hw2 => ?_⟩
  rw [← denom_eq_periodic K a ha_mc w, denom_mul_continuation_eq K hg a ha_ne w, norm_mul, norm_mul]
  calc
    ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ *
        ‖Tate.zeta (Tate.centered (thetaStar (1 : Hecke K).standard) a) 1 w‖
      ≤ ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ * M :=
        mul_le_mul_of_nonneg_left (hbd w hw1 hw2) (by positivity)
    _ = M * ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ := by ring

/-- Crude exponential bound `‖g z‖ ≤ C * exp(A * |z.im|)` on `-1/2 ≤ z.re ≤ 3/2` via
Maximum Modulus on periodic rectangles. -/
lemma norm_continuation_strip_exp_bound {g : ℂ → ℂ} (hg : IsContinuation K g) :
    ∃ C > 0, ∃ A > 0, ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖g z‖ ≤ C * Real.exp (A * |z.im|) := by
  obtain ⟨M, hM, hprod_bd⟩ := exists_periodic_denom_bound K hg
  obtain ⟨C₁, hC₁, A₁, hA₁, hinvArch⟩ := norm_invArch_strip_bound K
  let c₀ : ℝ := (1 - Real.exp (-1 / 2)) ^ 2
  have hc₀_pos : 0 < c₀ := by
    have : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    positivity
  let A : ℝ := A₁ + 1
  let C : ℝ := (3 * M * C₁ / c₀) * Real.exp (A * (2 * Real.pi))
  refine ⟨C, by positivity, A, by positivity, fun z hz1 hz2 => ?_⟩
  let k : ℤ := ⌊z.im / (2 * Real.pi) + 1 / 2⌋
  have hk_le : (2 * k - 1 : ℝ) * Real.pi ≤ z.im := by
    have hfl : (k : ℝ) ≤ z.im / (2 * Real.pi) + 1 / 2 := Int.floor_le _
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 := mul_le_mul_of_nonneg_right hfl h2pi.le
    field_simp [Real.pi_ne_zero] at h1
    linarith
  have hk_ge : z.im ≤ (2 * k + 1 : ℝ) * Real.pi := by
    have hfl : z.im / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 := mul_lt_mul_of_pos_right hfl h2pi
    field_simp [Real.pi_ne_zero] at h1
    linarith
  let U : Set ℂ := Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) ×ℂ Icc ((2 * k - 1 : ℝ) * Real.pi) ((2 * k + 1 : ℝ) * Real.pi)
  have hU_bdd : Bornology.IsBounded U := (isCompact_Icc.reProdIm isCompact_Icc).isBounded
  have hU_closed : IsClosed U := isClosed_Icc.reProdIm isClosed_Icc
  have hzU : z ∈ closure U := by
    rw [hU_closed.closure_eq]
    exact ⟨⟨hz1, hz2⟩, ⟨hk_le, hk_ge⟩⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg.entire.diffContOnCl (fun w hw => ?_) hzU
  have hwU : w ∈ U := by
    have := frontier_subset_closure hw
    rwa [hU_closed.closure_eq] at this
  have hw_edge : w.re = -1 / 2 ∨ w.re = 3 / 2 ∨
      w.im = (2 * k - 1 : ℝ) * Real.pi ∨ w.im = (2 * k + 1 : ℝ) * Real.pi := by
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2, h3, h4⟩ := hnot
    have hopen : IsOpen (Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ) ×ℂ
        Ioo ((2 * k - 1 : ℝ) * Real.pi) ((2 * k + 1 : ℝ) * Real.pi)) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    have hsub : (Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ) ×ℂ
        Ioo ((2 * k - 1 : ℝ) * Real.pi) ((2 * k + 1 : ℝ) * Real.pi)) ⊆ U :=
      fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
    have hw_int : w ∈ interior U := interior_maximal hsub hopen ⟨
      ⟨lt_of_le_of_ne hwU.1.1 (Ne.symm h1), lt_of_le_of_ne hwU.1.2 h2⟩,
      ⟨lt_of_le_of_ne hwU.2.1 (Ne.symm h3), lt_of_le_of_ne hwU.2.2 h4⟩⟩
    exact hw.2 hw_int
  have h1w : 1 / 2 ≤ ‖1 - w‖ := by
    rcases hw_edge with hre | hre | him | him
    · have := Complex.abs_re_le_norm (1 - w); simp [hre] at this; linarith
    · have := Complex.abs_re_le_norm (1 - w); simp [hre] at this; linarith
    · have h := Complex.abs_im_le_norm (1 - w)
      simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, him, abs_mul,
        abs_of_pos Real.pi_pos] at h
      have hodd : (1 : ℝ) ≤ |(2 * k - 1 : ℝ)| := by
        have hne : (2 * k - 1 : ℤ) ≠ 0 := by omega
        have : (1 : ℤ) ≤ |2 * k - 1| := Int.one_le_abs hne
        exact_mod_cast this
      nlinarith [Real.pi_gt_three]
    · have h := Complex.abs_im_le_norm (1 - w)
      simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, him, abs_mul,
        abs_of_pos Real.pi_pos] at h
      have hodd : (1 : ℝ) ≤ |(2 * k + 1 : ℝ)| := by
        have hne : (2 * k + 1 : ℤ) ≠ 0 := by omega
        have : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs hne
        exact_mod_cast this
      nlinarith [Real.pi_gt_three]
  have hdn_ge : c₀ ≤ ‖(1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w))‖ :=
    norm_periodic_denom_edge_ge k w hw_edge
  have hprod := hprod_bd w hwU.1.1 hwU.1.2
  rw [norm_mul] at hprod
  have hgw_le : ‖g w‖ ≤ M * ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ / c₀ := by
    rw [le_div_iff₀ hc₀_pos]
    calc
      ‖g w‖ * c₀ ≤ ‖g w‖ * ‖(1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w))‖ :=
        mul_le_mul_of_nonneg_left hdn_ge (norm_nonneg _)
      _ = ‖(1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w))‖ * ‖g w‖ := mul_comm _ _
      _ ≤ M * ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ := hprod
  have hwim : |w.im| ≤ |z.im| + 2 * Real.pi := by
    have hdiff : |w.im - z.im| ≤ 2 * Real.pi := by
      rw [abs_le]
      constructor <;> linarith [hwU.2.1, hwU.2.2]
    linarith [abs_sub_abs_le_abs_sub w.im z.im]
  have hw1_le : ‖w - 1‖ ≤ 3 * Real.exp |w.im| := by
    have htri := Complex.norm_le_abs_re_add_abs_im (w - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at htri
    have hre_le : |w.re - 1| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hwU.1.1, hwU.1.2]
    have h1e : 1 ≤ Real.exp |w.im| := Real.one_le_exp (abs_nonneg w.im)
    linarith [Real.add_one_le_exp |w.im|]
  have hinv_le := hinvArch w hwU.1.1 hwU.1.2 h1w
  calc
    ‖g w‖ ≤ M * ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ / c₀ := hgw_le
    _ ≤ M * (3 * Real.exp |w.im|) * (C₁ * Real.exp (A₁ * |w.im|)) / c₀ := by
        gcongr
    _ = (3 * M * C₁ / c₀) * Real.exp (A * |w.im|) := by
        have hexp : Real.exp |w.im| * Real.exp (A₁ * |w.im|) = Real.exp (A * |w.im|) := by
          rw [← Real.exp_add]; congr 1; simp [A]; ring
        calc
          M * (3 * Real.exp |w.im|) * (C₁ * Real.exp (A₁ * |w.im|)) / c₀
            = (3 * M * C₁ / c₀) * (Real.exp |w.im| * Real.exp (A₁ * |w.im|)) := by ring
          _ = (3 * M * C₁ / c₀) * Real.exp (A * |w.im|) := by rw [hexp]
    _ ≤ (3 * M * C₁ / c₀) * Real.exp (A * (|z.im| + 2 * Real.pi)) := by
        gcongr
    _ = C * Real.exp (A * |z.im|) := by
        simp only [C, mul_add, Real.exp_add]
        ring

end BoundaryAndCrudeStrip

section PhragmenLindelofBound

variable (K : Type) [Field K] [NumberField K]

/-- Main vertical-strip polynomial bound for the entire continuation `g` on `-1/2 ≤ z.re ≤ 4`. -/
theorem norm_continuation_strip_le {g : ℂ → ℂ} (hg : IsContinuation K g)
    {z : ℂ} (hz1 : -1 / 2 ≤ z.re) (hz2 : z.re ≤ 4) :
    ‖g z‖ ≤ (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
      (6 + |z.im|) ^ (Module.finrank ℚ K + 1) := by
  let n : ℕ := Module.finrank ℚ K
  have hd_ge : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
    exact_mod_cast this
  have hz2_le : ‖z + 2‖ ≤ 6 + |z.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (z + 2)
    simp at h
    have hre : |z.re + 2| ≤ 6 := by rw [abs_le]; constructor <;> linarith
    linarith
  by_cases hstrip : z.re ≤ 3 / 2
  · let h : ℂ → ℂ := fun w => g w / (w + 2) ^ (n + 1)
    have hfd : DiffContOnCl ℂ h (Complex.re ⁻¹' Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ)) := by
      have hdiff : DifferentiableOn ℂ h {w : ℂ | -1 < w.re} := fun w hw => by
        refine (hg.entire.differentiableAt.div ?_ ?_).differentiableWithinAt
        · exact ((differentiableAt_id.add (differentiableAt_const 2)).pow (n + 1))
        · apply pow_ne_zero
          intro h0
          have := congrArg Complex.re h0
          simp at this
          linarith [show -1 < w.re from hw]
      have hcl : closure (Complex.re ⁻¹' Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ)) ⊆ {w : ℂ | -1 < w.re} := by
        intro w hw
        have hsub : Complex.re ⁻¹' Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ) ⊆ {w : ℂ | -1 / 2 ≤ w.re} :=
          fun x hx => hx.1.le
        have hcl' : IsClosed {w : ℂ | -1 / 2 ≤ w.re} := isClosed_le continuous_const Complex.continuous_re
        have hmem := closure_minimal hsub hcl' hw
        show -1 < w.re
        linarith [show -1 / 2 ≤ w.re from hmem]
      exact ⟨hdiff.mono (subset_closure.trans hcl), (hdiff.mono hcl).continuousOn⟩
    have hB : ∃ c < Real.pi / ((3 / 2 : ℝ) - (-1 / 2 : ℝ)), ∃ B,
        h =O[comap ((fun y : ℝ => |y|) ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ))]
          fun w => Real.exp (B * Real.exp (c * |w.im|)) := by
      obtain ⟨C, hC, A, hA, hstrip_exp⟩ := norm_continuation_strip_exp_bound K hg
      refine ⟨1, by linarith [Real.pi_gt_three], A, Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩⟩
      rw [Filter.eventually_inf_principal]
      refine Filter.Eventually.of_forall fun w hw => ?_
      have hw1 : -1 / 2 ≤ w.re := hw.1.le
      have hw2 : w.re ≤ 3 / 2 := hw.2.le
      have hw2_ge : 1 ≤ ‖w + 2‖ := by
        have := Complex.re_le_norm (w + 2)
        simp at this
        linarith
      have hpow_ge : 1 ≤ ‖w + 2‖ ^ (n + 1) := one_le_pow₀ hw2_ge
      have hh_le : ‖h w‖ ≤ ‖g w‖ := by
        simp only [h, norm_div, norm_pow]
        exact div_le_self (norm_nonneg _) hpow_ge
      have hexp_le : A * |w.im| ≤ A * Real.exp (1 * |w.im|) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |w.im|]) hA.le
      calc
        ‖h w‖ ≤ ‖g w‖ := hh_le
        _ ≤ C * Real.exp (A * |w.im|) := hstrip_exp w hw1 hw2
        _ ≤ C * Real.exp (A * Real.exp (1 * |w.im|)) := by gcongr
        _ = C * ‖Real.exp (A * Real.exp (1 * |w.im|))‖ := by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbound := PhragmenLindelof.vertical_strip hfd hB
      (fun w hw => norm_scaled_neg_half K hg w hw)
      (fun w hw => norm_scaled_three_halves K hg w hw)
      hz1 hstrip
    have hz2_pos : 0 < ‖z + 2‖ := by
      have := Complex.re_le_norm (z + 2)
      simp at this
      linarith
    simp only [h, norm_div, norm_pow] at hbound
    have hgz := (div_le_iff₀ (pow_pos hz2_pos (n + 1))).mp hbound
    calc
      ‖g z‖ ≤ (6 : ℝ) ^ n * |(NumberField.discr K : ℝ)| * ‖z + 2‖ ^ (n + 1) := hgz
      _ ≤ (6 : ℝ) ^ n * |(NumberField.discr K : ℝ)| * (6 + |z.im|) ^ (n + 1) := by gcongr
  · have hstrip' : 3 / 2 < z.re := lt_of_not_ge hstrip
    have hz1' : 1 < z.re := by linarith
    rw [hg.eqOn z hz1', norm_mul]
    have hzeta := norm_dedekindZeta_le_three_pow K hstrip'.le
    have hz1_le : ‖z - 1‖ ≤ 6 + |z.im| := by
      have h := Complex.norm_le_abs_re_add_abs_im (z - 1)
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
      have hre : |z.re - 1| ≤ 6 := by rw [abs_le]; constructor <;> linarith
      linarith
    have h6_ge : (1 : ℝ) ≤ 6 + |z.im| := by linarith [abs_nonneg z.im]
    calc
      ‖z - 1‖ * ‖dedekindZeta K z‖
        ≤ (6 + |z.im|) * (3 : ℝ) ^ n :=
          mul_le_mul hz1_le hzeta (norm_nonneg _) (by positivity)
      _ ≤ (6 + |z.im|) ^ (n + 1) * (6 : ℝ) ^ n := by
          gcongr
          · exact le_self_pow₀ h6_ge (Nat.succ_ne_zero n)
          · norm_num
      _ = (6 : ℝ) ^ n * (6 + |z.im|) ^ (n + 1) := by ring
      _ ≤ (6 : ℝ) ^ n * |(NumberField.discr K : ℝ)| * (6 + |z.im|) ^ (n + 1) := by
          rw [mul_right_comm]
          exact le_mul_of_one_le_right (by positivity) hd_ge

/-- Anchor lower bound `(1/2) ^ finrank ℚ K ≤ ‖g (2 + I*t)‖`. -/
theorem norm_continuation_two_ge {g : ℂ → ℂ} (hg : IsContinuation K g) (t : ℝ) :
    (1 / 2 : ℝ) ^ Module.finrank ℚ K ≤ ‖g (⟨2, t⟩ : ℂ)‖ := by
  rw [hg.eqOn (⟨2, t⟩ : ℂ) (by simp), norm_mul]
  have h1 : (1 : ℝ) ≤ ‖(⟨2, t⟩ : ℂ) - 1‖ := by
    have := Complex.re_le_norm ((⟨2, t⟩ : ℂ) - 1)
    simp at this; linarith
  have h2 := norm_dedekindZeta_ge_half_pow K (s := (⟨2, t⟩ : ℂ)) (by simp)
  calc
    (1 / 2 : ℝ) ^ Module.finrank ℚ K = 1 * (1 / 2 : ℝ) ^ Module.finrank ℚ K := (one_mul _).symm
    _ ≤ ‖(⟨2, t⟩ : ℂ) - 1‖ * ‖dedekindZeta K (⟨2, t⟩ : ℂ)‖ :=
        mul_le_mul h1 h2 (by positivity) (norm_nonneg _)

/-- Disk Jensen-ratio bound on `closedBall (2 + I*t) (15/8)` ready for `logDeriv_partial_fraction_disk`. -/
theorem norm_continuation_ball_ratio {g : ℂ → ℂ} (hg : IsContinuation K g) (t : ℝ)
    {w : ℂ} (hw : w ∈ closedBall (⟨2, t⟩ : ℂ) (15 / 8 : ℝ)) :
    ‖g w‖ ≤
      ((12 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
        (8 + |t|) ^ (Module.finrank ℚ K + 1)) * ‖g (⟨2, t⟩ : ℂ)‖ := by
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have hre_diff : |w.re - 2| ≤ 15 / 8 := by
    calc
      |w.re - 2| = |(w - (⟨2, t⟩ : ℂ)).re| := by simp
      _ ≤ ‖w - (⟨2, t⟩ : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ 15 / 8 := hw
  have him_diff : |w.im - t| ≤ 15 / 8 := by
    calc
      |w.im - t| = |(w - (⟨2, t⟩ : ℂ)).im| := by simp
      _ ≤ ‖w - (⟨2, t⟩ : ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ 15 / 8 := hw
  have hw1 : -1 / 2 ≤ w.re := by linarith [(abs_le.mp hre_diff).1]
  have hw2 : w.re ≤ 4 := by linarith [(abs_le.mp hre_diff).2]
  have hwim : 6 + |w.im| ≤ 8 + |t| := by
    linarith [abs_sub_abs_le_abs_sub w.im t]
  have htop := norm_continuation_strip_le K hg hw1 hw2
  have hbot := norm_continuation_two_ge K hg t
  have hbot_inv : (6 : ℝ) ^ Module.finrank ℚ K ≤
      (12 : ℝ) ^ Module.finrank ℚ K * ‖g (⟨2, t⟩ : ℂ)‖ := by
    calc
      (6 : ℝ) ^ Module.finrank ℚ K
        = (12 : ℝ) ^ Module.finrank ℚ K * (1 / 2 : ℝ) ^ Module.finrank ℚ K := by
          rw [← mul_pow]; norm_num
      _ ≤ (12 : ℝ) ^ Module.finrank ℚ K * ‖g (⟨2, t⟩ : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hbot (by positivity)
  calc
    ‖g w‖ ≤ (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
        (6 + |w.im|) ^ (Module.finrank ℚ K + 1) := htop
    _ ≤ (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
        (8 + |t|) ^ (Module.finrank ℚ K + 1) := by gcongr
    _ ≤ ((12 : ℝ) ^ Module.finrank ℚ K * ‖g (⟨2, t⟩ : ℂ)‖) *
        |(NumberField.discr K : ℝ)| * (8 + |t|) ^ (Module.finrank ℚ K + 1) := by
        gcongr
    _ = ((12 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
        (8 + |t|) ^ (Module.finrank ℚ K + 1)) * ‖g (⟨2, t⟩ : ℂ)‖ := by ring

end PhragmenLindelofBound

end Beal55Split
