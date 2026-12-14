import Mathlib
import Conjectures.Goldbach.AlpogeLiuChenSmoothedPrimePowerChebyshevTail

/-!
# Prime-Power Deletion Series `primePowSeries` on `Re s > 1/2`

Defines the prime-power correction `primePowSeries χ x a s` between the von Mangoldt
smoothed series `LSeries (bLambda χ x a) s` and the prime smoothed series `LSeries (bPrime χ x a) s`.
Proves:
1. `bLambda χ x a n - primePowCoeff χ x a n = bPrime χ x a n`.
2. `DifferentiableOn ℂ (primePowSeries χ x a) {s : ℂ | 1 / 2 < s.re}`.
3. Exact norm bound matching the prime-power part of `E` in `AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries`.
-/

noncomputable section

namespace Conjectures.Goldbach.AlcSmoothedPrimeSeries

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology BigOperators

def bPrime {m : ℕ} (χ : DirichletCharacter ℂ m) (x a : ℝ) (n : ℕ) : ℂ :=
  if n.Prime then χ (n : ZMod m) * (max 0 (1 - (x / (n : ℝ)) ^ a) : ℝ) else 0

def bLambda {m : ℕ} (χ : DirichletCharacter ℂ m) (x a : ℝ) (n : ℕ) : ℂ :=
  if x < (n : ℝ) then
    ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) *
      χ (n : ZMod m) * ((1 - (x / (n : ℝ)) ^ a : ℝ) : ℂ)
  else 0

def primePowCoeff {m : ℕ} (χ : DirichletCharacter ℂ m) (x a : ℝ) (n : ℕ) : ℂ :=
  if ¬ n.Prime ∧ IsPrimePow n ∧ x < (n : ℝ) then
    ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) *
      χ (n : ZMod m) * ((1 - (x / (n : ℝ)) ^ a : ℝ) : ℂ)
  else 0

def primePowSeries {m : ℕ} (χ : DirichletCharacter ℂ m) (x a : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, primePowCoeff χ x a n * (n : ℂ) ^ (-s)

lemma norm_char_le_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (n : ℕ) :
    ‖χ (n : ZMod m)‖ ≤ 1 := by
  by_cases hu : IsUnit (n : ZMod m)
  · obtain ⟨u, hu⟩ := hu
    rw [← hu]
    have hpow : (χ (u : ZMod m)) ^ (Fintype.card (ZMod m)ˣ) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ (u : ZMod m)‖ ^ (Fintype.card (ZMod m)ˣ) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    by_contra hlt
    have : 1 < ‖χ (u : ZMod m)‖ ^ (Fintype.card (ZMod m)ˣ) :=
      one_lt_pow₀ (lt_of_not_ge hlt) Fintype.card_pos.ne'
    linarith
  · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num

lemma bLambda_sub_primePowCoeff {m : ℕ} (χ : DirichletCharacter ℂ m) {x a : ℝ}
    (hx : 4 ≤ x) (ha : 0 < a) (n : ℕ) :
    bLambda χ x a n - primePowCoeff χ x a n = bPrime χ x a n := by
  by_cases hp : n.Prime
  · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hp.pos
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hvm : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) = 1 := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp, div_self hlog_pos.ne']
    simp only [bLambda, primePowCoeff, bPrime, hp, not_true_eq_false, false_and, ↓reduceIte,
      sub_zero, hvm, Complex.ofReal_one, one_mul]
    split_ifs with hlt
    · have hrat : x / (n : ℝ) < 1 := (div_lt_one hpos).mpr hlt
      have hpow : (x / (n : ℝ)) ^ a ≤ 1 :=
        Real.rpow_le_one (by positivity) hrat.le ha.le
      rw [max_eq_right (by linarith)]
    · push_neg at hlt
      have hrat : 1 ≤ x / (n : ℝ) := (one_le_div hpos).mpr hlt
      have hpow : 1 ≤ (x / (n : ℝ)) ^ a := Real.one_le_rpow hrat ha.le
      rw [max_eq_left (by linarith), Complex.ofReal_zero, mul_zero]
  · simp only [bLambda, primePowCoeff, bPrime, hp, not_false_eq_true, true_and, ↓reduceIte]
    by_cases hpp : IsPrimePow n
    · by_cases hlt : x < (n : ℝ) <;> simp [hpp, hlt]
    · have hvm : ArithmeticFunction.vonMangoldt n = 0 := by
        rw [ArithmeticFunction.vonMangoldt_apply, if_neg hpp]
      simp [hpp, hvm]

lemma primePow_decomp {n : ℕ} (hnp : ¬ n.Prime) (hpp : IsPrimePow n) :
    let p := n.minFac
    let j := n.factorization p
    p.Prime ∧ 2 ≤ j ∧ p ^ j = n := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
  have hmin : (p ^ k).minFac = p := hp.pow_minFac hk.ne'
  have hfac : (p ^ k).factorization p = k := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    simp at hnp
    exact hnp hp
  exact ⟨by rwa [hmin], by rwa [hmin, hfac], by rw [hmin, hfac]⟩

private lemma summable_primePow_rpow {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    Summable (fun n : ℕ => if ¬ n.Prime ∧ IsPrimePow n then (n : ℝ) ^ (-σ₀) else 0) := by
  have h2σ : 1 < 2 * σ₀ := by linarith
  have hσ_pos : 0 < σ₀ := by linarith
  have hsum_nat : Summable (fun p : ℕ => (p : ℝ) ^ (-(2 * σ₀))) := by
    have h := Real.summable_one_div_nat_rpow.mpr h2σ
    refine h.congr fun p => ?_
    rcases eq_or_ne p 0 with rfl | hp
    · simp [show (2 * σ₀) ≠ 0 by linarith, show -(2 * σ₀) ≠ 0 by linarith]
    · rw [Real.rpow_neg (Nat.cast_nonneg p), one_div]
  have h2lt : (2 : ℝ) ^ (-σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C : ℝ := (1 - (2 : ℝ) ^ (-σ₀))⁻¹
  have hCpos : 0 < C := inv_pos.mpr (by linarith)
  refine summable_of_sum_le (c := C * ∑' p : ℕ, (p : ℝ) ^ (-(2 * σ₀)))
    (fun n => by split_ifs <;> positivity) fun s => ?_
  let s' := s.filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have heq : ∑ n ∈ s, (if ¬ n.Prime ∧ IsPrimePow n then (n : ℝ) ^ (-σ₀) else 0) =
      ∑ n ∈ s', (n : ℝ) ^ (-σ₀) := by
    rw [Finset.sum_filter]
  rw [heq]
  let Pset := s'.image Nat.minFac
  have hmaps : ∀ n ∈ s', n.minFac ∈ Pset := fun n hn => Finset.mem_image_of_mem _ hn
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ p ∈ Pset, ∑ n ∈ s'.filter (fun n => n.minFac = p), (n : ℝ) ^ (-σ₀) ≤
      C * (p : ℝ) ^ (-(2 * σ₀)) := by
    intro p hp
    obtain ⟨n0, hn0, rfl⟩ := Finset.mem_image.mp hp
    have hdec0 := primePow_decomp (Finset.mem_filter.mp hn0).2.1 (Finset.mem_filter.mp hn0).2.2
    have hpp : n0.minFac.Prime := hdec0.1
    have hp2 : (2 : ℝ) ≤ (n0.minFac : ℝ) := by exact_mod_cast hpp.two_le
    let F := s'.filter (fun n => n.minFac = n0.minFac)
    have hinj : Set.InjOn (fun n => n.factorization n0.minFac) (F : Set ℕ) := by
      intro a ha b hb heq_j
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have hda := primePow_decomp (Finset.mem_filter.mp ha'.1).2.1 (Finset.mem_filter.mp ha'.1).2.2
      have hdb := primePow_decomp (Finset.mem_filter.mp hb'.1).2.1 (Finset.mem_filter.mp hb'.1).2.2
      rw [ha'.2] at hda; rw [hb'.2] at hdb
      dsimp only at heq_j
      rw [← hda.2.2, ← hdb.2.2, heq_j]
    have hrew : ∑ n ∈ F, (n : ℝ) ^ (-σ₀) =
        ∑ n ∈ F, ((n0.minFac : ℝ) ^ (-σ₀)) ^ (n.factorization n0.minFac) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_filter.mp hn
      have hd := primePow_decomp (Finset.mem_filter.mp hn'.1).2.1 (Finset.mem_filter.mp hn'.1).2.2
      rw [hn'.2] at hd
      conv_lhs => rw [← hd.2.2]
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; ring
    rw [hrew, ← Finset.sum_image (f := fun j : ℕ => ((n0.minFac : ℝ) ^ (-σ₀)) ^ j) hinj]
    let r : ℝ := (n0.minFac : ℝ) ^ (-σ₀)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hr_le : r ≤ (2 : ℝ) ^ (-σ₀) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have hr_lt1 : r < 1 := hr_le.trans_lt h2lt
    let J := F.image (fun n => n.factorization n0.minFac)
    have hJ2 : ∀ j ∈ J, 2 ≤ j := by
      intro j hj
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
      have hn' := Finset.mem_filter.mp hn
      have hd := primePow_decomp (Finset.mem_filter.mp hn'.1).2.1 (Finset.mem_filter.mp hn'.1).2.2
      rw [hn'.2] at hd; exact hd.2.1
    have hJsub : ∑ j ∈ J, r ^ j ≤ r ^ 2 * ∑' k : ℕ, r ^ k := by
      have hrewJ : ∑ j ∈ J, r ^ j = ∑ j ∈ J, r ^ 2 * r ^ (j - 2) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← pow_add, Nat.add_sub_of_le (hJ2 j hj)]
      rw [hrewJ, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
      have hinj2 : Set.InjOn (fun j => j - 2) (J : Set ℕ) := by
        intro a ha b hb h; dsimp only at h; have := hJ2 a ha; have := hJ2 b hb; omega
      rw [← Finset.sum_image (f := fun k => r ^ k) hinj2]
      exact (summable_geometric_of_lt_one hr_nn hr_lt1).sum_le_tsum _ fun k _ => pow_nonneg hr_nn k
    rw [tsum_geometric_of_lt_one hr_nn hr_lt1] at hJsub
    have hinv : (1 - r)⁻¹ ≤ C := inv_anti₀ (by linarith) (by linarith)
    have hr2 : r ^ 2 = (n0.minFac : ℝ) ^ (-(2 * σ₀)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; push_cast; ring
    have hle := hJsub.trans (mul_le_mul_of_nonneg_left hinv (sq_nonneg r))
    rw [hr2, mul_comm] at hle
    exact hle
  calc ∑ p ∈ Pset, ∑ n ∈ s'.filter (fun n => n.minFac = p), (n : ℝ) ^ (-σ₀)
      ≤ ∑ p ∈ Pset, C * (p : ℝ) ^ (-(2 * σ₀)) := Finset.sum_le_sum hfib
    _ = C * ∑ p ∈ Pset, (p : ℝ) ^ (-(2 * σ₀)) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * ∑' p : ℕ, (p : ℝ) ^ (-(2 * σ₀)) :=
        mul_le_mul_of_nonneg_left (hsum_nat.sum_le_tsum Pset fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hCpos.le

private lemma norm_primePowCoeff_le_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {x a : ℝ} (hx : 4 ≤ x) (ha : 0 < a) (n : ℕ) :
    ‖primePowCoeff χ x a n‖ ≤ 1 := by
  by_cases hcond : ¬ n.Prime ∧ IsPrimePow n ∧ x < (n : ℝ)
  · have hnpos : 0 < n := by
      have : (4 : ℝ) < (n : ℝ) := lt_of_le_of_lt hx hcond.2.2
      exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hvm_le : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
      (div_le_one hlogpos).mpr ArithmeticFunction.vonMangoldt_le_log
    have hvm_nn : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogpos.le
    have hfac_nn : 0 ≤ 1 - (x / (n : ℝ)) ^ a := by
      have hr : x / (n : ℝ) < 1 := (div_lt_one (by exact_mod_cast hnpos)).mpr hcond.2.2
      linarith [Real.rpow_le_one (by positivity) hr.le ha.le]
    have hfac_le : 1 - (x / (n : ℝ)) ^ a ≤ 1 := by
      linarith [Real.rpow_nonneg (show 0 ≤ x / (n : ℝ) by positivity) a]
    have hc := norm_char_le_one χ n
    rw [primePowCoeff, if_pos hcond, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hvm_nn, Real.norm_of_nonneg hfac_nn]
    exact (mul_le_of_le_one_right (mul_nonneg hvm_nn (norm_nonneg _)) hfac_le).trans
      ((mul_le_of_le_one_right hvm_nn hc).trans hvm_le)
  · rw [primePowCoeff, if_neg hcond, norm_zero]; norm_num

lemma differentiableOn_primePowSeries {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {x a : ℝ} (hx : 4 ≤ x) (ha : 0 < a) :
    DifferentiableOn ℂ (primePowSeries χ x a) {s : ℂ | 1 / 2 < s.re} := by
  intro s₀ hs₀
  have hre : 1 / 2 < s₀.re := hs₀
  let σ₀ : ℝ := (s₀.re + 1 / 2) / 2
  have hσ₀_gt : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < s₀.re := by dsimp [σ₀]; linarith
  let U : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀U : s₀ ∈ U := hσ₀_lt
  let u : ℕ → ℝ := fun n => if ¬ n.Prime ∧ IsPrimePow n then (n : ℝ) ^ (-σ₀) else 0
  have hu : Summable u := summable_primePow_rpow hσ₀_gt
  have hdiff : DifferentiableOn ℂ (primePowSeries χ x a) U := by
    refine differentiableOn_tsum_of_summable_norm hu (fun n s _ => ?_) hUopen (fun n s hs => ?_)
    · rcases eq_or_ne n 0 with rfl | hn
      · simp only [primePowCoeff, Nat.not_prime_zero, not_false_eq_true, not_isPrimePow_zero,
          false_and, and_false, ↓reduceIte, zero_mul]
        exact differentiableWithinAt_const 0
      · exact ((differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))).const_mul _
          |>.differentiableWithinAt
    · by_cases hcond : ¬ n.Prime ∧ IsPrimePow n ∧ x < (n : ℝ)
      · have hnpos : 0 < n := by
          have : (4 : ℝ) < (n : ℝ) := lt_of_le_of_lt hx hcond.2.2
          exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
        have h1 : ‖primePowCoeff χ x a n‖ ≤ 1 := norm_primePowCoeff_le_one χ hx ha n
        have h2 : ‖(n : ℂ) ^ (-s)‖ ≤ (n : ℝ) ^ (-σ₀) := by
          rw [Complex.norm_natCast_cpow_of_pos hnpos, Complex.neg_re]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos) (by linarith [show σ₀ < s.re from hs])
        rw [norm_mul]
        calc ‖primePowCoeff χ x a n‖ * ‖(n : ℂ) ^ (-s)‖
            ≤ 1 * (n : ℝ) ^ (-σ₀) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = u n := by simp [u, hcond.1, hcond.2.1]
      · rw [primePowCoeff, if_neg hcond, zero_mul, norm_zero]
        dsimp only [u]; split_ifs <;> positivity
  exact (hdiff.differentiableAt (hUopen.mem_nhds hs₀U)).differentiableWithinAt

lemma LSeries_bPrime_eq_bLambda_sub_primePowSeries {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {x a : ℝ} (hx : 4 ≤ x) (ha : 0 < a)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (bPrime χ x a) s = LSeries (bLambda χ x a) s - primePowSeries χ x a s := by
  have hsum_pow : Summable (fun n : ℕ => primePowCoeff χ x a n * (n : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded (summable_primePow_rpow (show 1 / 2 < s.re by linarith)) fun n => ?_
    by_cases hcond : ¬ n.Prime ∧ IsPrimePow n ∧ x < (n : ℝ)
    · have hnpos : 0 < n := by
        have : (4 : ℝ) < (n : ℝ) := lt_of_le_of_lt hx hcond.2.2
        exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos, Complex.neg_re,
        if_pos ⟨hcond.1, hcond.2.1⟩]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (norm_primePowCoeff_le_one χ hx ha n)
    · rw [primePowCoeff, if_neg hcond, zero_mul, norm_zero]
      split_ifs <;> positivity
  have hsum_lam : LSeriesSummable (bLambda χ x a) s := by
    have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) := by
      have h := Real.summable_one_div_nat_rpow.mpr hs
      refine h.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [show s.re ≠ 0 by linarith, show -s.re ≠ 0 by linarith]
      · rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
    refine Summable.of_norm_bounded hnat fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]; positivity
    · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      by_cases hlt : x < (n : ℝ)
      · have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
        have hvm_le : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
          (div_le_one hlogpos).mpr ArithmeticFunction.vonMangoldt_le_log
        have hvm_nn : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) :=
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogpos.le
        have hfac_nn : 0 ≤ 1 - (x / (n : ℝ)) ^ a := by
          have hr : x / (n : ℝ) < 1 := (div_lt_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr hlt
          linarith [Real.rpow_le_one (by positivity) hr.le ha.le]
        have hfac_le : 1 - (x / (n : ℝ)) ^ a ≤ 1 := by
          linarith [Real.rpow_nonneg (show 0 ≤ x / (n : ℝ) by positivity) a]
        have hc := norm_char_le_one χ n
        rw [bLambda, if_pos hlt, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hvm_nn, Real.norm_of_nonneg hfac_nn]
        exact (mul_le_of_le_one_right (mul_nonneg hvm_nn (norm_nonneg _)) hfac_le).trans
          ((mul_le_of_le_one_right hvm_nn hc).trans hvm_le)
      · rw [bLambda, if_neg hlt, norm_zero]; norm_num
  unfold LSeries primePowSeries
  rw [← hsum_lam.tsum_sub hsum_pow]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term, primePowCoeff]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_neg, ← div_eq_mul_inv,
      ← sub_div, bLambda_sub_primePowCoeff χ hx ha n]

private lemma sum_rpow_ge_three_le {b : ℝ} (hb : 1 < b) :
    Summable (fun p : ℕ => if p.Prime ∧ 3 ≤ p then (p : ℝ) ^ (-b) else 0) ∧
    (∑' p : ℕ, if p.Prime ∧ 3 ≤ p then (p : ℝ) ^ (-b) else 0) ≤
      (2 / (b - 1)) * (2 : ℝ) ^ (-b) := by
  have hsum_all : Summable (fun n : ℕ => if 3 ≤ n then (n : ℝ) ^ (-b) else 0) := by
    have h := Real.summable_one_div_nat_rpow.mpr hb
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) h
    split_ifs with hn
    · rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
    · positivity
  have hsum_p : Summable (fun p : ℕ => if p.Prime ∧ 3 ≤ p then (p : ℝ) ^ (-b) else 0) :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity)
      (fun p => by
        by_cases h3 : 3 ≤ p
        · by_cases hp : p.Prime <;> simp [h3, hp]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        · simp [h3]) hsum_all
  refine ⟨hsum_p, ?_⟩
  have hle_all : (∑' p : ℕ, if p.Prime ∧ 3 ≤ p then (p : ℝ) ^ (-b) else 0) ≤
      ∑' n : ℕ, if 3 ≤ n then (n : ℝ) ^ (-b) else 0 :=
    hsum_p.tsum_le_tsum (fun p => by
      by_cases h3 : 3 ≤ p
      · by_cases hp : p.Prime <;> simp [h3, hp]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · simp [h3]) hsum_all
  refine hle_all.trans ?_
  refine hsum_all.tsum_le_of_sum_le fun s => ?_
  let N := s.sup id + 3
  have hsub : s.filter (fun n => 3 ≤ n) ⊆ Finset.Ico 3 (N + 1) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn.1
    omega
  rw [← Finset.sum_filter]
  have h1 : ∑ n ∈ s.filter (fun n => 3 ≤ n), (n : ℝ) ^ (-b) ≤
      ∑ n ∈ Finset.Ico 3 (N + 1), (n : ℝ) ^ (-b) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hcont : ∀ n ∈ Finset.Ico 3 (N + 1),
      IntervalIntegrable (fun t : ℝ => t ^ (-b)) volume ((n - 1 : ℕ) : ℝ) (n : ℝ) := by
    intro n hn
    have hn3 : 3 ≤ n := (Finset.mem_Ico.mp hn).1
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by exact_mod_cast (by omega : n - 1 ≤ n))]
    exact ContinuousOn.rpow_const continuousOn_id fun t ht =>
      Or.inl (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n - 1)) ht.1))
  have h2 : ∑ n ∈ Finset.Ico 3 (N + 1), (n : ℝ) ^ (-b) ≤
      ∑ n ∈ Finset.Ico 3 (N + 1), ∫ t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), t ^ (-b) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn3 : 3 ≤ n := (Finset.mem_Ico.mp hn).1
    have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : (n - 1 : ℕ) + 1 = n := by omega
      have h' : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    have hle := intervalIntegral.integral_mono_on (a := ((n - 1 : ℕ) : ℝ)) (b := (n : ℝ))
      (by linarith) intervalIntegrable_const (hcont n hn)
      (fun t ht => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n - 1)) ht.1)
        ht.2 (by linarith))
    simpa [intervalIntegral.integral_const, hlen] using hle
  have hshift : ∑ n ∈ Finset.Ico 3 (N + 1), ∫ t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), t ^ (-b) =
      ∑ k ∈ Finset.Ico 2 N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-b) := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
    · intro x hx y hy h; simp only [Finset.mem_Ico] at hx hy; omega
    · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; rw [show n - 1 + 1 = n by omega]
  have hsum_int : ∑ k ∈ Finset.Ico 2 N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-b) =
      ∫ t in (2 : ℝ)..(N : ℝ), t ^ (-b) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => (k : ℝ))
      (f := fun t : ℝ => t ^ (-b)) (μ := volume) (by omega : 2 ≤ N)
      (fun k hk => by
        have hk2 : 2 ≤ k := hk.1
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        exact ContinuousOn.rpow_const continuousOn_id fun t ht =>
          Or.inl (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < k)) ht.1)))
    simpa using h
  have hint_eval : ∫ t in (2 : ℝ)..(N : ℝ), t ^ (-b) ≤ (2 / (b - 1)) * (2 : ℝ) ^ (-b) := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    have hev := integral_rpow (a := (2 : ℝ)) (b := (N : ℝ)) (r := -b)
      (Or.inr ⟨by linarith, fun h => by rw [Set.uIcc_of_le hN2] at h; linarith [h.1]⟩)
    rw [hev, show -b + 1 = 1 - b by ring]
    have hNnn : 0 ≤ (N : ℝ) ^ (1 - b) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hbm1 : 0 < b - 1 := by linarith
    have h2eq : (2 : ℝ) ^ (1 - b) = 2 * (2 : ℝ) ^ (-b) := by
      rw [show (1 - b : ℝ) = 1 + (-b) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    have hstep : ((N : ℝ) ^ (1 - b) - (2 : ℝ) ^ (1 - b)) / (1 - b) ≤ (2 : ℝ) ^ (1 - b) / (b - 1) := by
      rw [show ((N : ℝ) ^ (1 - b) - (2 : ℝ) ^ (1 - b)) / (1 - b) =
          ((2 : ℝ) ^ (1 - b) - (N : ℝ) ^ (1 - b)) / (b - 1) by
        field_simp [hbm1.ne', show (1 - b : ℝ) ≠ 0 by linarith]; ring]
      exact div_le_div_of_nonneg_right (by linarith) hbm1.le
    rw [h2eq] at hstep ⊢
    linarith only [hstep, show 2 * (2 : ℝ) ^ (-b) / (b - 1) = (2 / (b - 1)) * (2 : ℝ) ^ (-b) by ring]
  linarith only [h1, h2, hshift, hsum_int, hint_eval]

theorem norm_primePowSeries_le {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {x a σ t : ℝ} (hx : 4 ≤ x) (ha : 0 < a) (hσ1 : 1 / 2 < σ) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * I
    let d : ℝ := σ - 1 / 2
    let K : ℕ := ⌈Real.log x / Real.log 2⌉₊
    ‖primePowSeries χ x a s‖ ≤
      x ^ (-d) / Real.log x *
        ((∑ j ∈ Finset.Icc 2 K,
            Real.log 4 * (((j : ℝ) * σ) / ((j : ℝ) * σ - 1)) * x ^ (1 / (j : ℝ) - 1 / 2)) +
          x ^ (-1 / 2 : ℝ) *
            ((Real.log 2) / (1 - (2 : ℝ) ^ (-σ)) * (1 + 2 / ((K : ℝ) * σ - 1)))) := by
  intro s d K
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_ge2 : 2 ≤ K := by
    have hlog4 : 2 * Real.log 2 ≤ Real.log x := by
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      exact Real.log_le_log (by norm_num) (by norm_num; linarith)
    have hdiv : (2 : ℝ) ≤ Real.log x / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hlog4
    exact Nat.le_ceil _ |> fun h => by exact_mod_cast hdiv.trans h
  have hK_real : Real.log x / Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_inv : 1 / (K : ℝ) ≤ Real.log 2 / Real.log x := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    rw [div_le_div_iff₀ hKpos hlogx_pos]
    have h1 := (div_le_iff₀ hlog2_pos).mp hK_real
    linarith
  have hx_le_2K : x ≤ (2 : ℝ) ^ (K : ℝ) := by
    have h1 : Real.log x ≤ (K : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hK_real
    calc x = Real.exp (Real.log x) := (Real.exp_log hxpos).symm
      _ ≤ Real.exp ((K : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = (2 : ℝ) ^ (K : ℝ) := by rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have hKσ_gt1 : 1 < (K : ℝ) * σ := by
    have hK2r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
    nlinarith only [hK2r, hσ1]
  have hsre : s.re = σ := by simp [s]
  -- Bound norm of tsum by tsum of norms, then bound finite sums
  classical
  have hsum_norm : Summable (fun n : ℕ => ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_primePow_rpow hσ1)
    by_cases hcond : ¬ n.Prime ∧ IsPrimePow n ∧ x < (n : ℝ)
    · have hnpos : 0 < n := by
        have : (4 : ℝ) < (n : ℝ) := lt_of_le_of_lt hx hcond.2.2
        exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos, Complex.neg_re, hsre,
        if_pos ⟨hcond.1, hcond.2.1⟩]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (norm_primePowCoeff_le_one χ hx ha n)
    · rw [primePowCoeff, if_neg hcond, zero_mul, norm_zero]
      split_ifs <;> positivity
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  refine hsum_norm.tsum_le_of_sum_le fun Sfin => ?_
  let Sact : Finset ℕ := Sfin.filter (fun n : ℕ => ¬ n.Prime ∧ IsPrimePow n ∧ x < (n : ℝ))
  have hSrew : ∑ n ∈ Sfin, ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖ =
      ∑ n ∈ Sact, ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hn => ?_
    have hnot : ¬ (¬ n.Prime ∧ IsPrimePow n ∧ x < (n : ℝ)) := fun h =>
      hn (Finset.mem_filter.mpr ⟨by assumption, h⟩)
    simp [primePowCoeff, hnot]
  rw [hSrew]
  -- Split Sact into j ∈ Icc 2 K and j ≥ K + 1 where j = n.factorization n.minFac
  let Slo := Sact.filter (fun n => n.factorization n.minFac ≤ K)
  let Shi := Sact.filter (fun n => K < n.factorization n.minFac)
  have hsplit : ∑ n ∈ Sact, ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖ =
      (∑ n ∈ Slo, ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖) +
      (∑ n ∈ Shi, ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖) := by
    have h := Finset.sum_filter_add_sum_filter_not Sact (fun n => n.factorization n.minFac ≤ K)
      (fun n => ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖)
    simpa [Slo, Shi, not_le] using h.symm
  rw [hsplit, mul_add]
  refine add_le_add ?_ ?_
  · -- Part A: 2 ≤ j ≤ K via AlpogeLiuChenSmoothedPrimePowerChebyshevTail
    rw [Finset.mul_sum]
    have hmaps : ∀ n ∈ Slo, n.factorization n.minFac ∈ Finset.Icc 2 K := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have ha' := (Finset.mem_filter.mp hn'.1).2
      have hdec := primePow_decomp ha'.1 ha'.2.1
      exact Finset.mem_Icc.mpr ⟨hdec.2.1, hn'.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    let T : ℝ := x ^ (1 / (j : ℝ))
    have hT1 : 1 ≤ T := Real.one_le_rpow (by linarith) (by positivity)
    have hb1 : 1 < (j : ℝ) * σ := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      nlinarith only [this, hσ1]
    have hc0 : 0 < (j : ℝ) * a := by positivity
    have hκ0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hcheb := Conjectures.Goldbach.AlpogeLiuChenSmoothedPrimePowerChebyshevTail
      T ((j : ℝ) * σ) ((j : ℝ) * a) (Real.log 4) hT1 hb1 hc0 hκ0
      (fun u hu => Chebyshev.theta_le_log4_mul_x (by linarith))
    dsimp only at hcheb
    let F := Slo.filter (fun n => n.factorization n.minFac = j)
    have hinj : Set.InjOn Nat.minFac (F : Set ℕ) := by
      intro u hu v hv heq
      have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
      have hua := (Finset.mem_filter.mp (Finset.mem_filter.mp hu'.1).1).2
      have hva := (Finset.mem_filter.mp (Finset.mem_filter.mp hv'.1).1).2
      have hdu := primePow_decomp hua.1 hua.2.1
      have hdv := primePow_decomp hva.1 hva.2.1
      rw [← hdu.2.2, ← hdv.2.2, hu'.2, hv'.2, heq]
    let chebTerm : ℕ → ℝ := fun p =>
      if p.Prime ∧ T < (p : ℝ) then
        Real.log (p : ℝ) * (p : ℝ) ^ (-((j : ℝ) * σ)) * (1 - (T / (p : ℝ)) ^ ((j : ℝ) * a))
      else 0
    have hterm_le : ∀ n ∈ F, ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖ ≤
        (1 / Real.log x) * chebTerm n.minFac := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hact := (Finset.mem_filter.mp (Finset.mem_filter.mp hn'.1).1).2
      have hdec := primePow_decomp hact.1 hact.2.1
      have hp : n.minFac.Prime := hdec.1
      have hpeq : n.minFac ^ j = n := by rw [← hn'.2]; exact hdec.2.2
      have hnpos : 0 < n := by rw [← hpeq]; exact pow_pos hp.pos j
      have hppos : (0 : ℝ) < (n.minFac : ℝ) := by exact_mod_cast hp.pos
      have hTlt : T < (n.minFac : ℝ) := by
        have hlt_pow : x < (n.minFac : ℝ) ^ (j : ℝ) := by
          rw [Real.rpow_natCast, ← Nat.cast_pow, hpeq]; exact hact.2.2
        have h := Real.rpow_lt_rpow hxpos.le hlt_pow (by positivity : 0 < 1 / (j : ℝ))
        rwa [← Real.rpow_mul hppos.le, mul_one_div_cancel hjpos.ne', Real.rpow_one] at h
      have hvm : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) = 1 / (j : ℝ) := by
        rw [← hpeq, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
        have hlp : Real.log (n.minFac : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
        field_simp [hlp, hjpos.ne']
      have hlog_gt : Real.log x < (j : ℝ) * Real.log (n.minFac : ℝ) := by
        have h := Real.log_lt_log hxpos hact.2.2
        rwa [← hpeq, Nat.cast_pow, Real.log_pow] at h
      have hinv_le : 1 / (j : ℝ) ≤ Real.log (n.minFac : ℝ) / Real.log x := by
        rw [div_le_div_iff₀ hjpos hlogx_pos]; linarith
      have hpow_eq : (x / (n : ℝ)) ^ a = (T / (n.minFac : ℝ)) ^ ((j : ℝ) * a) := by
        have h1 : x = T ^ (j : ℝ) := by
          dsimp only [T]; rw [← Real.rpow_mul hxpos.le, one_div_mul_cancel hjpos.ne', Real.rpow_one]
        have h2 : (n : ℝ) = (n.minFac : ℝ) ^ (j : ℝ) := by
          conv_lhs => rw [← hpeq]
          rw [Nat.cast_pow, Real.rpow_natCast]
        rw [h1, h2, ← Real.div_rpow (by positivity) hppos.le, ← Real.rpow_mul (by positivity)]
      have hfac_nn : 0 ≤ 1 - (x / (n : ℝ)) ^ a := by
        have hr : x / (n : ℝ) < 1 := (div_lt_one (by exact_mod_cast hnpos)).mpr hact.2.2
        linarith [Real.rpow_le_one (by positivity) hr.le ha.le]
      have hnpow : (n : ℝ) ^ (-σ) = (n.minFac : ℝ) ^ (-((j : ℝ) * σ)) := by
        conv_lhs => rw [← hpeq]
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hppos.le]
        congr 1; ring
      have hc := norm_char_le_one χ n
      rw [primePowCoeff, if_pos hact, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, hvm, Real.norm_of_nonneg (show 0 ≤ 1 / (j : ℝ) by positivity),
        Real.norm_of_nonneg hfac_nn, Complex.norm_natCast_cpow_of_pos hnpos, Complex.neg_re, hsre,
        hpow_eq, hnpow]
      dsimp only [chebTerm]
      rw [if_pos ⟨hp, hTlt⟩]
      have h1 : 1 / (j : ℝ) * ‖χ (n : ZMod m)‖ * (1 - (T / (n.minFac : ℝ)) ^ ((j : ℝ) * a)) ≤
          (Real.log (n.minFac : ℝ) / Real.log x) * (1 - (T / (n.minFac : ℝ)) ^ ((j : ℝ) * a)) := by
        have h1' : 1 / (j : ℝ) * ‖χ (n : ZMod m)‖ ≤ Real.log (n.minFac : ℝ) / Real.log x :=
          (mul_le_of_le_one_right (by positivity) hc).trans hinv_le
        exact mul_le_mul_of_nonneg_right h1' (by rwa [← hpow_eq])
      calc 1 / (j : ℝ) * ‖χ (n : ZMod m)‖ * (1 - (T / (n.minFac : ℝ)) ^ ((j : ℝ) * a)) *
            (n.minFac : ℝ) ^ (-((j : ℝ) * σ))
          ≤ (Real.log (n.minFac : ℝ) / Real.log x) * (1 - (T / (n.minFac : ℝ)) ^ ((j : ℝ) * a)) *
            (n.minFac : ℝ) ^ (-((j : ℝ) * σ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hppos.le _)
        _ = (1 / Real.log x) * (Real.log (n.minFac : ℝ) * (n.minFac : ℝ) ^ (-((j : ℝ) * σ)) *
            (1 - (T / (n.minFac : ℝ)) ^ ((j : ℝ) * a))) := by ring
    have hsum_F : ∑ n ∈ F, ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖ ≤
        (1 / Real.log x) * (Real.log 4 * ((j : ℝ) * σ) / ((j : ℝ) * σ - 1) *
          T ^ (1 - (j : ℝ) * σ) * (((j : ℝ) * a) / ((j : ℝ) * σ + (j : ℝ) * a - 1))) := by
      calc ∑ n ∈ F, ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖
          ≤ ∑ n ∈ F, (1 / Real.log x) * chebTerm n.minFac := Finset.sum_le_sum hterm_le
        _ = (1 / Real.log x) * ∑ n ∈ F, chebTerm n.minFac := (Finset.mul_sum _ _ _).symm
        _ = (1 / Real.log x) * ∑ p ∈ F.image Nat.minFac, chebTerm p := by
            rw [Finset.sum_image hinj]
        _ ≤ (1 / Real.log x) * ∑' p : ℕ, chebTerm p := by
            refine mul_le_mul_of_nonneg_left (hcheb.1.sum_le_tsum _ fun p _ => ?_) (by positivity)
            dsimp only [chebTerm]
            split_ifs with h
            · have hp1 : 1 ≤ (p : ℝ) := hT1.trans h.2.le
              have hr : T / (p : ℝ) < 1 := (div_lt_one (by positivity)).mpr h.2
              have h1 : 0 ≤ 1 - (T / (p : ℝ)) ^ ((j : ℝ) * a) := by
                linarith [Real.rpow_le_one (by positivity) hr.le hc0.le]
              exact mul_nonneg (mul_nonneg (Real.log_nonneg hp1) (Real.rpow_nonneg (by positivity) _)) h1
            · exact le_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left hcheb.2 (by positivity)
    have hratio_le1 : ((j : ℝ) * a) / ((j : ℝ) * σ + (j : ℝ) * a - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hTpow : T ^ (1 - (j : ℝ) * σ) = x ^ (-d) * x ^ (1 / (j : ℝ) - 1 / 2) := by
      dsimp only [T, d]
      rw [← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
      congr 1; field_simp [hjpos.ne']; ring
    refine hsum_F.trans ?_
    have hTnn : 0 ≤ T ^ (1 - (j : ℝ) * σ) := Real.rpow_nonneg (by linarith) _
    have hjm1 : 0 < (j : ℝ) * σ - 1 := by linarith
    have hstep1 : Real.log 4 * ((j : ℝ) * σ) / ((j : ℝ) * σ - 1) * T ^ (1 - (j : ℝ) * σ) *
        (((j : ℝ) * a) / ((j : ℝ) * σ + (j : ℝ) * a - 1)) ≤
        Real.log 4 * ((j : ℝ) * σ) / ((j : ℝ) * σ - 1) * T ^ (1 - (j : ℝ) * σ) :=
      mul_le_of_le_one_right (by positivity) hratio_le1
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 (show 0 ≤ 1 / Real.log x by positivity)
    refine hstep2.trans_eq ?_
    rw [hTpow]; ring
  · -- Part B: j ≥ K + 1
    let Jset := Shi.image (fun n => n.factorization n.minFac)
    have hmaps : ∀ n ∈ Shi, n.factorization n.minFac ∈ Jset := fun n hn => Finset.mem_image_of_mem _ hn
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hJbound : ∀ j ∈ Jset,
        ∑ n ∈ Shi.filter (fun n => n.factorization n.minFac = j),
          ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖ ≤
        (Real.log 2 / Real.log x) * (1 + 2 / ((K : ℝ) * σ - 1)) * (2 : ℝ) ^ (-(j : ℝ) * σ) := by
      intro j hj
      obtain ⟨n0, hn0, rfl⟩ := Finset.mem_image.mp hj
      have hjK : K + 1 ≤ n0.factorization n0.minFac := (Finset.mem_filter.mp hn0).2
      set j0 := n0.factorization n0.minFac
      have hj0pos : (0 : ℝ) < (j0 : ℝ) := by exact_mod_cast (by omega : 0 < j0)
      have hj0_inv : 1 / (j0 : ℝ) ≤ Real.log 2 / Real.log x :=
        (one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < K))
          (by exact_mod_cast (by omega : K ≤ j0))).trans hK_inv
      let F := Shi.filter (fun n => n.factorization n.minFac = j0)
      have hinj : Set.InjOn Nat.minFac (F : Set ℕ) := by
        intro u hu v hv heq
        have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
        have hua := (Finset.mem_filter.mp (Finset.mem_filter.mp hu'.1).1).2
        have hva := (Finset.mem_filter.mp (Finset.mem_filter.mp hv'.1).1).2
        have hdu := primePow_decomp hua.1 hua.2.1
        have hdv := primePow_decomp hva.1 hva.2.1
        rw [← hdu.2.2, ← hdv.2.2, hu'.2, hv'.2, heq]
      have hterm : ∀ n ∈ F, ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖ ≤
          (Real.log 2 / Real.log x) * (if n.minFac.Prime then (n.minFac : ℝ) ^ (-((j0 : ℝ) * σ)) else 0) := by
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        have hact := (Finset.mem_filter.mp (Finset.mem_filter.mp hn'.1).1).2
        have hdec := primePow_decomp hact.1 hact.2.1
        have hp : n.minFac.Prime := hdec.1
        have hpeq : n.minFac ^ j0 = n := by rw [← hn'.2]; exact hdec.2.2
        have hnpos : 0 < n := by rw [← hpeq]; exact pow_pos hp.pos j0
        have hppos : (0 : ℝ) < (n.minFac : ℝ) := by exact_mod_cast hp.pos
        have hvm : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) = 1 / (j0 : ℝ) := by
          rw [← hpeq, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
            ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
          have hlp : Real.log (n.minFac : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
          field_simp [hlp, hj0pos.ne']
        have hfac_nn : 0 ≤ 1 - (x / (n : ℝ)) ^ a := by
          have hr : x / (n : ℝ) < 1 := (div_lt_one (by exact_mod_cast hnpos)).mpr hact.2.2
          linarith [Real.rpow_le_one (by positivity) hr.le ha.le]
        have hfac_le : 1 - (x / (n : ℝ)) ^ a ≤ 1 := by
          linarith [Real.rpow_nonneg (show 0 ≤ x / (n : ℝ) by positivity) a]
        have hnpow : (n : ℝ) ^ (-σ) = (n.minFac : ℝ) ^ (-((j0 : ℝ) * σ)) := by
          conv_lhs => rw [← hpeq]
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hppos.le]
          congr 1; ring
        have hc := norm_char_le_one χ n
        rw [primePowCoeff, if_pos hact, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_real, hvm, Real.norm_of_nonneg (show 0 ≤ 1 / (j0 : ℝ) by positivity),
          Real.norm_of_nonneg hfac_nn, Complex.norm_natCast_cpow_of_pos hnpos, Complex.neg_re, hsre,
          hnpow, if_pos hp]
        have h1 : 1 / (j0 : ℝ) * ‖χ (n : ZMod m)‖ * (1 - (x / (n : ℝ)) ^ a) ≤
            Real.log 2 / Real.log x := by
          have h1' : 1 / (j0 : ℝ) * ‖χ (n : ZMod m)‖ ≤ 1 / (j0 : ℝ) :=
            mul_le_of_le_one_right (by positivity) hc
          have h2' : 1 / (j0 : ℝ) * ‖χ (n : ZMod m)‖ * (1 - (x / (n : ℝ)) ^ a) ≤ 1 / (j0 : ℝ) :=
            (mul_le_of_le_one_right (by positivity) hfac_le).trans h1'
          exact h2'.trans hj0_inv
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hppos.le _)
      have hb1 : 1 < (j0 : ℝ) * σ := by
        have : (K : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast (by omega : K ≤ j0)
        nlinarith only [this, hKσ_gt1, hσ1]
      obtain ⟨hsum3, hbd3⟩ := sum_rpow_ge_three_le hb1
      have hP_le : ∑ p ∈ F.image Nat.minFac, (if p.Prime then (p : ℝ) ^ (-((j0 : ℝ) * σ)) else 0) ≤
          (1 + 2 / ((K : ℝ) * σ - 1)) * (2 : ℝ) ^ (-(j0 : ℝ) * σ) := by
        let P := F.image Nat.minFac
        have hsplitP : ∑ p ∈ P, (if p.Prime then (p : ℝ) ^ (-((j0 : ℝ) * σ)) else 0) ≤
            (2 : ℝ) ^ (-((j0 : ℝ) * σ)) +
            ∑ p ∈ P, (if p.Prime ∧ 3 ≤ p then (p : ℝ) ^ (-((j0 : ℝ) * σ)) else 0) := by
          by_cases h2 : 2 ∈ P
          · rw [← Finset.add_sum_erase _ _ h2, if_pos Nat.prime_two]
            have h2er : ∑ p ∈ P.erase 2, (if p.Prime then (p : ℝ) ^ (-((j0 : ℝ) * σ)) else 0) =
                ∑ p ∈ P.erase 2, (if p.Prime ∧ 3 ≤ p then (p : ℝ) ^ (-((j0 : ℝ) * σ)) else 0) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hpne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
              by_cases hpr : p.Prime
              · have hp3 : 3 ≤ p := by have := hpr.two_le; omega
                simp [hpr, hp3]
              · simp [hpr]
            rw [h2er]
            have hsub := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun p : ℕ => if p.Prime ∧ 3 ≤ p then (p : ℝ) ^ (-((j0 : ℝ) * σ)) else 0)
              (Finset.erase_subset 2 P) fun p _ _ => by split_ifs <;> positivity
            push_cast; linarith
          · have hall3 : ∑ p ∈ P, (if p.Prime then (p : ℝ) ^ (-((j0 : ℝ) * σ)) else 0) =
                ∑ p ∈ P, (if p.Prime ∧ 3 ≤ p then (p : ℝ) ^ (-((j0 : ℝ) * σ)) else 0) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hpne2 : p ≠ 2 := fun h => h2 (h ▸ hp)
              by_cases hpr : p.Prime
              · have hp3 : 3 ≤ p := by have := hpr.two_le; omega
                simp [hpr, hp3]
              · simp [hpr]
            rw [hall3]
            linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((j0 : ℝ) * σ))]
        have htail3 : ∑ p ∈ P, (if p.Prime ∧ 3 ≤ p then (p : ℝ) ^ (-((j0 : ℝ) * σ)) else 0) ≤
            (2 / ((K : ℝ) * σ - 1)) * (2 : ℝ) ^ (-((j0 : ℝ) * σ)) := by
          have h1 := (hsum3.sum_le_tsum P fun p _ => by split_ifs <;> positivity).trans hbd3
          have h2 : 2 / ((j0 : ℝ) * σ - 1) ≤ 2 / ((K : ℝ) * σ - 1) := by
            refine div_le_div_of_nonneg_left (by norm_num) (by linarith) ?_
            have : (K : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast (by omega : K ≤ j0)
            nlinarith only [this, hσ1]
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by norm_num) _))
        have hneg : -((j0 : ℝ) * σ) = -(j0 : ℝ) * σ := by ring
        rw [hneg] at hsplitP htail3 ⊢
        linarith only [hsplitP, htail3,
          show (1 + 2 / ((K : ℝ) * σ - 1)) * (2 : ℝ) ^ (-(j0 : ℝ) * σ) =
            (2 : ℝ) ^ (-(j0 : ℝ) * σ) + (2 / ((K : ℝ) * σ - 1)) * (2 : ℝ) ^ (-(j0 : ℝ) * σ) by ring]
      calc ∑ n ∈ F, ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖
          ≤ ∑ n ∈ F, (Real.log 2 / Real.log x) *
              (if n.minFac.Prime then (n.minFac : ℝ) ^ (-((j0 : ℝ) * σ)) else 0) :=
            Finset.sum_le_sum hterm
        _ = (Real.log 2 / Real.log x) *
              ∑ p ∈ F.image Nat.minFac, (if p.Prime then (p : ℝ) ^ (-((j0 : ℝ) * σ)) else 0) := by
            rw [← Finset.mul_sum, Finset.sum_image hinj]
        _ ≤ (Real.log 2 / Real.log x) * ((1 + 2 / ((K : ℝ) * σ - 1)) * (2 : ℝ) ^ (-(j0 : ℝ) * σ)) :=
            mul_le_mul_of_nonneg_left hP_le (by positivity)
        _ = _ := by ring
    -- Sum geometric series over j ∈ Jset (all j ≥ K + 1)
    let r : ℝ := (2 : ℝ) ^ (-σ)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hJge : ∀ j ∈ Jset, K + 1 ≤ j := by
      intro j hj
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hn).2
    have hgeom_sum : ∑ j ∈ Jset, (2 : ℝ) ^ (-(j : ℝ) * σ) ≤ x ^ (-σ) / (1 - r) := by
      have hrew : ∑ j ∈ Jset, (2 : ℝ) ^ (-(j : ℝ) * σ) = ∑ j ∈ Jset, r ^ (K + 1) * r ^ (j - (K + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← pow_add, Nat.add_sub_of_le (hJge j hj)]
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hrew, ← Finset.mul_sum]
      have hinj : Set.InjOn (fun j => j - (K + 1)) (Jset : Set ℕ) := by
        intro u hu v hv h; dsimp only at h; have := hJge u hu; have := hJge v hv; omega
      have h1 : ∑ j ∈ Jset, r ^ (j - (K + 1)) ≤ (1 - r)⁻¹ := by
        rw [← Finset.sum_image (f := fun k => r ^ k) hinj, ← tsum_geometric_of_lt_one hr_nn hr_lt1]
        exact (summable_geometric_of_lt_one hr_nn hr_lt1).sum_le_tsum _ fun k _ => pow_nonneg hr_nn k
      have hrK1 : r ^ (K + 1) ≤ x ^ (-σ) := by
        have hstep1 : r ^ (K + 1) ≤ r ^ K := by
          rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr_nn K) hr_lt1.le
        have hrK : r ^ K = ((2 : ℝ) ^ (K : ℝ)) ^ (-σ) := by
          dsimp only [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have hstep2 : ((2 : ℝ) ^ (K : ℝ)) ^ (-σ) ≤ x ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos hxpos hx_le_2K (by linarith)
        linarith only [hstep1, hrK, hstep2]
      calc r ^ (K + 1) * ∑ j ∈ Jset, r ^ (j - (K + 1))
          ≤ x ^ (-σ) * (1 - r)⁻¹ := mul_le_mul hrK1 h1 (Finset.sum_nonneg fun _ _ => pow_nonneg hr_nn _)
            (Real.rpow_nonneg hxpos.le _)
        _ = x ^ (-σ) / (1 - r) := by rw [div_eq_mul_inv]
    have hcoeff_nn : 0 ≤ (Real.log 2 / Real.log x) * (1 + 2 / ((K : ℝ) * σ - 1)) := by
      have : 0 < (K : ℝ) * σ - 1 := by linarith
      positivity
    have hpow_split : x ^ (-σ) = x ^ (-d) * x ^ (-1 / 2 : ℝ) := by
      dsimp only [d]; rw [← Real.rpow_add hxpos]; congr 1; ring
    calc ∑ j ∈ Jset, ∑ n ∈ Shi.filter (fun n => n.factorization n.minFac = j),
            ‖primePowCoeff χ x a n * (n : ℂ) ^ (-s)‖
        ≤ ∑ j ∈ Jset, (Real.log 2 / Real.log x) * (1 + 2 / ((K : ℝ) * σ - 1)) * (2 : ℝ) ^ (-(j : ℝ) * σ) :=
          Finset.sum_le_sum hJbound
      _ = (Real.log 2 / Real.log x) * (1 + 2 / ((K : ℝ) * σ - 1)) * ∑ j ∈ Jset, (2 : ℝ) ^ (-(j : ℝ) * σ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.log 2 / Real.log x) * (1 + 2 / ((K : ℝ) * σ - 1)) * (x ^ (-σ) / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom_sum hcoeff_nn
      _ = x ^ (-d) / Real.log x *
            (x ^ (-1 / 2 : ℝ) * (Real.log 2 / (1 - (2 : ℝ) ^ (-σ)) * (1 + 2 / ((K : ℝ) * σ - 1)))) := by
          rw [hpow_split]; dsimp only [r]; ring

end Conjectures.Goldbach.AlcSmoothedPrimeSeries
