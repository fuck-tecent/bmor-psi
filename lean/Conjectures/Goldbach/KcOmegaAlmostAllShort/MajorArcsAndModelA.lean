import Mathlib
import Conjectures.Goldbach.KcOmegaAlmostAllShort.Defs
import Conjectures.Goldbach.KcOmegaAlmostAllShort.ShortMinorArcs

namespace KcAAS
namespace MAM

noncomputable section

open Finset Filter MeasureTheory
open scoped BigOperators Interval Classical


abbrev Λ := ArithmeticFunction.vonMangoldt

abbrev μ := ArithmeticFunction.moebius

abbrev φ := Nat.totient

abbrev lg := Real.log

abbrev rexp := Real.exp

abbrev cexp := Complex.exp


lemma psi_le_two_mul {t : ℝ} (ht : 100 ≤ t) :
    (∑ n ∈ Icc 1 ⌊t⌋₊, Λ n) ≤ 2 * t := by
  have hrh := rh_psi_error t (by linarith)
  have hlog : lg t ≤ 4 * t ^ ((1 : ℝ) / 4) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < t) ((1 : ℝ) / 4))
    rw [Real.log_rpow (by linarith)] at h1; linarith
  have hsq : (lg t) ^ 2 ≤ 16 * Real.sqrt t := by
    have h2 : (t ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt t := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ t by linarith)]
  have hnum : Real.sqrt t * (lg t) ^ 2 / (8 * Real.pi) ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, Real.mul_self_sqrt (show 0 ≤ t by linarith), Real.sqrt_nonneg t]
  linarith [(abs_le.mp hrh).2]


lemma theta_le_two_mul {t : ℝ} (ht : 100 ≤ t) : GoldbachMertensSum.theta t ≤ 2 * t := by
  refine (le_trans ?_ (psi_le_two_mul ht))
  rw [GoldbachMertensSum.theta, sum_filter]
  refine sum_le_sum fun n _ => ?_
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  · exact ArithmeticFunction.vonMangoldt_nonneg


lemma mertens_upper_bound {x : ℝ} (hx : 100 ≤ x) :
    (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ 2 * lg (lg x) + 102 := by
  have hfl : 100 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsplit : Icc 1 ⌊x⌋₊ = Icc 1 100 ∪ Ioc 100 ⌊x⌋₊ := by ext n; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint ((Icc 1 100).filter Nat.Prime) ((Ioc 100 ⌊x⌋₊).filter Nat.Prime) := by
    rw [disjoint_left]; intro p h1 h2; simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega
  rw [hsplit, filter_union, sum_union hdisj]
  have hsmall : (∑ p ∈ (Icc 1 100).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ 100 := by
    calc (∑ p ∈ (Icc 1 100).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        ≤ ∑ _p ∈ (Icc 1 100).filter Nat.Prime, (1 : ℝ) := sum_le_sum fun p hp =>
          div_le_one_of_le₀ (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1) (by positivity)
      _ ≤ ((Icc 1 100).card : ℝ) := by simp; exact_mod_cast card_filter_le _ _
      _ = 100 := by simp
  have habel := GoldbachMertensSum.abel_reciprocal_sum (a := 100) (b := x) (by norm_num) hx
  rw [show ⌊(100 : ℝ)⌋₊ = 100 by norm_num] at habel
  have hbase := GoldbachMertensSmooth.baseline (a := 100) (b := x) (by norm_num) hx
  have hlog100 : (1 : ℝ) < lg 100 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hll100 : 0 < lg (lg 100) := Real.log_pos hlog100
  have hint_le : (∫ t in (100 : ℝ)..x, GoldbachMertensSum.theta t * GoldbachMertensSum.g t) ≤
      2 * ∫ t in (100 : ℝ)..x, t * ((lg t + 1) / (t ^ 2 * (lg t) ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx (GoldbachMertensSum.theta_mul_g_integrable (by norm_num) hx)
      ((GoldbachMertensSmooth.baseline_integrable (by norm_num) hx).const_mul 2) fun t ht => ?_
    have hlt : 0 < lg t := Real.log_pos (by linarith [ht.1])
    have hg0 : 0 ≤ GoldbachMertensSum.g t := by rw [GoldbachMertensSum.g]; positivity
    calc GoldbachMertensSum.theta t * GoldbachMertensSum.g t
        ≤ (2 * t) * GoldbachMertensSum.g t := mul_le_mul_of_nonneg_right (theta_le_two_mul ht.1) hg0
      _ = 2 * (t * ((lg t + 1) / (t ^ 2 * (lg t) ^ 2))) := by rw [GoldbachMertensSum.g]; ring
  have h100w : (100 : ℝ) * (1 / (100 * lg 100)) ≤ 1 := by
    rw [show (100 : ℝ) * (1 / (100 * lg 100)) = 1 / lg 100 by field_simp]
    exact div_le_one_of_le₀ hlog100.le (by linarith)
  have hwx : 0 ≤ GoldbachMertensSum.w x := by
    rw [GoldbachMertensSum.w]; have := Real.log_pos (show (1 : ℝ) < x by linarith); positivity
  have ht100 : 0 ≤ GoldbachMertensSum.theta 100 * GoldbachMertensSum.w 100 := by
    have h1 : 0 ≤ GoldbachMertensSum.theta 100 := sum_nonneg fun p hp =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
    have h2 : 0 ≤ GoldbachMertensSum.w 100 := by rw [GoldbachMertensSum.w]; positivity
    exact mul_nonneg h1 h2
  have htx : GoldbachMertensSum.theta x * GoldbachMertensSum.w x ≤ 2 * (x * (1 / (x * lg x))) := by
    simpa [GoldbachMertensSum.w, mul_assoc] using mul_le_mul_of_nonneg_right (theta_le_two_mul hx) hwx
  rw [habel]; linarith


lemma harmonic_Icc_le (M : ℕ) :
    (∑ e ∈ Icc 1 M, (1 : ℝ) / (e : ℝ)) ≤ lg (M : ℝ) + 1 := by
  have h := harmonic_le_one_add_log M
  have hc : (∑ e ∈ Icc 1 M, (1 : ℝ) / (e : ℝ)) = (harmonic M : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; exact sum_congr rfl fun k _ => one_div _
  linarith


lemma sum_inv_sqrt_Icc_le (M : ℕ) :
    (∑ e ∈ Icc 1 M, (1 : ℝ) / Real.sqrt (e : ℝ)) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hsp, sum_insert (by simp)]
    have hm1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
      have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) by positivity)]
    have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hm1]; nlinarith [Real.sqrt_nonneg (m : ℝ)]
    linarith


lemma eventually_log_rpow_le_rpow (β α : ℝ) (hα : 0 < α) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, (lg (X : ℝ)) ^ β ≤ c * (X : ℝ) ^ α := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_rpow_atTop β hα).bound hc),
    eventually_ge_atTop (3 : ℕ)] with X hX hX3
  have hL : 0 < lg (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL.le β),
    abs_of_nonneg (Real.rpow_nonneg (show (0 : ℝ) ≤ (X : ℝ) by positivity) α)] using hX


lemma eventually_log_rpow_le_exp_log_rpow (β α : ℝ) (hα : 0 < α) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, (lg (X : ℝ)) ^ β ≤ rexp (c * (lg (X : ℝ)) ^ α) := by
  have hM : 0 < max β 0 + 1 := by linarith [le_max_right β 0]
  have hlo := (isLittleO_log_rpow_atTop hα).bound (show 0 < c / (max β 0 + 1) by positivity)
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually hlo,
    eventually_ge_atTop (100 : ℕ)] with X hX hX100
  have hL : (1 : ℝ) < lg (X : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    linarith [Real.exp_one_lt_d9]
  have hLL : 0 < lg (lg (X : ℝ)) := Real.log_pos hL
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos hLL,
    abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < lg (X : ℝ)) α)] at hX
  have hmul : (max β 0 + 1) * lg (lg (X : ℝ)) ≤ c * (lg (X : ℝ)) ^ α := by
    rwa [div_mul_eq_mul_div, le_div_iff₀' hM] at hX
  rw [Real.rpow_def_of_pos (by linarith : 0 < lg (X : ℝ))]
  exact Real.exp_le_exp.mpr (by nlinarith [le_max_left β 0])


def c2Fac (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1


lemma c2Fac_bounds (p : ℕ) : 0 < c2Fac p ∧ c2Fac p ≤ 1 := by
  unfold c2Fac; split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
    have hlt : 1 / ((p : ℝ) - 1) ^ 2 < 1 := by rw [div_lt_one (by nlinarith)]; nlinarith
    exact ⟨by linarith, by linarith [show 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 by positivity]⟩
  · exact ⟨zero_lt_one, le_rfl⟩


lemma hasProd_c2Fac : HasProd c2Fac (rexp (∑' p : ℕ, lg (c2Fac p))) := by
  have hsq : Summable (fun n : ℕ => (2 : ℝ) / ((n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 2 |>.congr (fun _ => by ring)
  have hshift : Summable (fun p : ℕ => (2 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.add_sub_cancel] using hsq)
  have hsum : Summable (fun p : ℕ => lg (c2Fac p)) := by
    refine Summable.of_norm_bounded hshift fun p => ?_
    rw [Real.norm_eq_abs]; unfold c2Fac; split_ifs with h
    · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      set u : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have hu : u ≤ 1 / 4 := by
        dsimp only [u]; rw [one_div_le_one_div (by nlinarith) (by norm_num)]; nlinarith
      have hpos : 0 < 1 - u := by linarith
      rw [abs_of_nonpos (Real.log_nonpos hpos.le (by linarith [show 0 ≤ u by positivity]))]
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hlog
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast, show (2 : ℝ) / ((p : ℝ) - 1) ^ 2 = 2 * u by dsimp only [u]; ring]
      have hb : (1 - u)⁻¹ - 1 ≤ 2 * u := by
        rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]; nlinarith [show 0 ≤ u by positivity]
      linarith
    · simp; positivity
  convert hsum.hasSum.rexp using 1; ext p; exact (Real.exp_log (c2Fac_bounds p).1).symm


lemma C2_pos_and_le_one : 0 < C2 ∧ C2 ≤ 1 := by
  have hC2 : C2 = rexp (∑' p : ℕ, lg (c2Fac p)) := hasProd_c2Fac.tprod_eq
  rw [hC2]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (tsum_nonpos fun p =>
    Real.log_nonpos (c2Fac_bounds p).1.le (c2Fac_bounds p).2)⟩


lemma Sbe_eq_Sstar_mul_rN {N e : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e) :
    (if Nat.Coprime e N ∧ Even (N * e) then
      ∏' p : ℕ, if Nat.Prime p then
        (if p ∣ N * e then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2)
      else 1
    else 0) = Sstar N * rN N e := by
  unfold Sstar rN rhoFn
  split_ifs with h
  · rcases h with ⟨hcop, heven⟩
    have hNe0 : N * e ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    let g : ℕ → ℝ := fun p =>
      if p = 2 then 2 else if Nat.Prime p ∧ 2 < p ∧ p ∣ N * e then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1
    have hmul : ∀ p : ℕ, (if Nat.Prime p then
        (if p ∣ N * e then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) = c2Fac p * g p := by
      intro p; unfold c2Fac; dsimp only [g]
      by_cases hp2 : p = 2
      · subst hp2; norm_num [Nat.prime_two, even_iff_two_dvd.mp heven]
      · by_cases hpr : Nat.Prime p
        · have hgt : 2 < p := lt_of_le_of_ne hpr.two_le (Ne.symm hp2)
          by_cases hdvd : p ∣ N * e
          · simp only [hpr, hgt, hdvd, hp2, and_self, ↓reduceIte]
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt
            field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]; ring
          · simp [hpr, hgt, hdvd, hp2]
        · simp [hpr, hp2]
    let S : Finset ℕ := insert 2 ((N * e).primeFactors.filter (fun p => 2 < p))
    have hg1 : ∀ p, p ∉ S → g p = 1 := fun p hp => by
      dsimp only [g]
      have h2 : p ≠ 2 := fun h => hp (by simp [S, h])
      have hn : ¬ (Nat.Prime p ∧ 2 < p ∧ p ∣ N * e) := fun ⟨a, b, c⟩ =>
        hp (by simp only [S, mem_insert, mem_filter, Nat.mem_primeFactors]; exact Or.inr ⟨⟨a, c, hNe0⟩, b⟩)
      simp [h2, hn]
    simp_rw [hmul]
    rw [hasProd_c2Fac.multipliable.tprod_mul (multipliable_of_ne_finset_one (s := S) hg1),
      tprod_eq_prod (s := S) hg1, prod_insert (by simp : 2 ∉ (N * e).primeFactors.filter (fun p => 2 < p))]
    have hpg : (∏ p ∈ (N * e).primeFactors.filter (fun p => 2 < p), g p) =
        ∏ p ∈ (N * e).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      prod_congr rfl fun p hp => by
        simp only [mem_filter, Nat.mem_primeFactors] at hp; dsimp only [g]
        simp [show p ≠ 2 by omega, hp.1.1, hp.2, hp.1.2.1]
    have hdisj : Disjoint (N.primeFactors.filter (fun p => 2 < p)) (e.primeFactors.filter (fun p => 2 < p)) := by
      rw [disjoint_left]; intro p h1 h2; simp only [mem_filter, Nat.mem_primeFactors] at h1 h2
      exact h1.1.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2.1.2.1 h1.1.2.1)
    rw [hpg, Nat.primeFactors_mul (by omega) (by omega), filter_union, prod_union hdisj]
    have hg2 : g 2 = 2 := by simp [g]
    rw [hg2]; change C2 * (2 * _) = _; ring
  · ring


lemma rhoFn_nonneg (n : ℕ) : 0 ≤ rhoFn n := by
  unfold rhoFn
  refine prod_nonneg fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
  exact div_nonneg (by linarith) (by linarith)


lemma Sstar_nonneg (N : ℕ) : 0 ≤ Sstar N :=
  mul_nonneg (mul_nonneg zero_le_two C2_pos_and_le_one.1.le) (rhoFn_nonneg N)


lemma rN_nonneg (N n : ℕ) : 0 ≤ rN N n := by unfold rN; split_ifs; exacts [rhoFn_nonneg n, le_rfl]


lemma rhoFn_le {n : ℕ} (hn : 1 ≤ n) : rhoFn n ≤ 2 * lg (n : ℝ) + 1 := by
  let S := n.primeFactors.filter (fun p => 2 < p)
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have hge : ∀ i : Fin S.card, (i : ℕ) + 3 ≤ e i := by
    intro ⟨i, hi⟩; induction i with
    | zero => have h0 := (mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨0, hi⟩)).2; dsimp only [e]; change 0 + 3 ≤ _; omega
    | succ j ih =>
      have hj : j < S.card := by omega
      have hlt : e ⟨j, hj⟩ < e ⟨j + 1, hi⟩ := e.strictMono (Nat.lt_succ_self j)
      have hp : j + 3 ≤ e ⟨j, hj⟩ := ih hj; change j + 1 + 3 ≤ _; omega
  have htel : ∀ k : ℕ, (∏ i : Fin k, ((i : ℝ) + 2) / ((i : ℝ) + 1)) = (k : ℝ) + 1 := fun k => by
    induction k with
    | zero => simp only [univ_eq_empty, prod_empty, Nat.cast_zero, zero_add]
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      rw [ih]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
  have hpeq : rhoFn n = ∏ i : Fin S.card, (((e i : ℝ) - 1) / ((e i : ℝ) - 2)) := by
    unfold rhoFn
    refine prod_bij' (fun p hp => (orderIsoOfFin S rfl).symm ⟨p, hp⟩) (fun i _ => e i)
      (fun _ _ => mem_univ _) (fun i _ => S.orderEmbOfFin_mem rfl i)
      (fun p hp => congrArg Subtype.val ((orderIsoOfFin S rfl).apply_symm_apply ⟨p, hp⟩))
      (fun i _ => (orderIsoOfFin S rfl).symm_apply_apply i)
      (fun p hp => by
        have hval : e ((orderIsoOfFin S rfl).symm ⟨p, hp⟩) = p :=
          congrArg Subtype.val ((orderIsoOfFin S rfl).apply_symm_apply ⟨p, hp⟩)
        rw [hval])
  have h1 : rhoFn n ≤ (S.card : ℝ) + 1 := by
    rw [hpeq, ← htel S.card]
    refine prod_le_prod₀ (fun i _ => by
      have : (3 : ℝ) ≤ (e i : ℝ) := by exact_mod_cast le_trans (by omega) (hge i)
      exact div_nonneg (by linarith) (by linarith)) fun i _ => by
      have : ((i : ℝ) + 3) ≤ (e i : ℝ) := by exact_mod_cast hge i
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
  have h2 : (n.primeFactors.card : ℝ) ≤ 2 * lg (n : ℝ) := by
    have hpow : 2 ^ n.primeFactors.card ≤ n :=
      calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    have hlg : (n.primeFactors.card : ℝ) * lg 2 ≤ lg (n : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    have hl2 : (1 : ℝ) / 2 < lg 2 := by
      rw [div_lt_iff₀ (by norm_num), mul_comm, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2),
        Real.lt_log_iff_exp_lt (by positivity)]
      rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; linarith [Real.exp_one_lt_d9]
    nlinarith [show (0 : ℝ) ≤ (n.primeFactors.card : ℝ) by positivity]
  have h3 : (S.card : ℝ) ≤ (n.primeFactors.card : ℝ) := by exact_mod_cast card_filter_le _ _
  linarith


lemma Sstar_le {N : ℕ} (hN : 1 ≤ N) : Sstar N ≤ 4 * lg (N : ℝ) + 2 := by
  unfold Sstar; change 2 * C2 * rhoFn N ≤ _; nlinarith [C2_pos_and_le_one, rhoFn_nonneg N, rhoFn_le hN]


lemma rN_mul_prime_eq_zero_of_dvd {N e q : ℕ} (hq : Nat.Prime q) (hqN : q ∣ N) :
    rN N (e * q) = 0 := by
  unfold rN; refine ite_eq_right_iff.mpr fun h => ?_
  exact (hq.not_dvd_one (h.1.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_left q e) hqN)).elim


lemma rN_mul_prime_of_not_dvd {N e q : ℕ} (he : 1 ≤ e) (hq : Nat.Prime q)
    (hq2 : 2 < q) (hqN : ¬ q ∣ N) :
    rN N (e * q) = if q ∣ e then rN N e else rN N e * (((q : ℝ) - 1) / ((q : ℝ) - 2)) := by
  unfold rN
  have hcop : Nat.Coprime (e * q) N ↔ Nat.Coprime e N := by
    rw [Nat.coprime_mul_iff_left]; have := hq.coprime_iff_not_dvd.mpr hqN; tauto
  have hev : Even (N * (e * q)) ↔ Even (N * e) := by
    rw [even_iff_two_dvd, even_iff_two_dvd, ← mul_assoc, Nat.Prime.dvd_mul Nat.prime_two]
    have h2q : ¬ 2 ∣ q := fun h2 => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2; omega
    tauto
  by_cases hc : Nat.Coprime e N ∧ Even (N * e)
  · have hc' : Nat.Coprime (e * q) N ∧ Even (N * (e * q)) := ⟨hcop.mpr hc.1, hev.mpr hc.2⟩
    have heq1 : (if Nat.Coprime (e * q) N ∧ Even (N * (e * q)) then rhoFn (e * q) else 0) = rhoFn (e * q) :=
      ite_eq_left_iff.mpr (fun h => (h hc').elim)
    have heq2 : (if Nat.Coprime e N ∧ Even (N * e) then rhoFn e else 0) = rhoFn e :=
      ite_eq_left_iff.mpr (fun h => (h hc).elim)
    rw [heq1, heq2]; unfold rhoFn
    rw [Nat.primeFactors_mul (by omega) hq.ne_zero, hq.primeFactors, union_singleton,
      filter_insert, ite_eq_left_iff.mpr (fun h => (h hq2).elim)]
    split_ifs with hqe
    · rw [insert_eq_of_mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqe, by omega⟩, hq2⟩)]
    · rw [prod_insert (by simp only [mem_filter, Nat.mem_primeFactors]; rintro ⟨⟨_, hd, _⟩, _⟩; exact hqe hd), mul_comm]
  · have hc' : ¬ (Nat.Coprime (e * q) N ∧ Even (N * (e * q))) := by rw [hcop, hev]; exact hc
    rw [ite_eq_right_iff.mpr (fun h => (hc' h).elim), ite_eq_right_iff.mpr (fun h => (hc h).elim)]
    split_ifs <;> ring


lemma maxPrimeFac_le_iff {n : ℕ} (y : ℝ) (hy : 1 ≤ y) :
    (maxPrimeFac n : ℝ) ≤ y ↔ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y := by
  unfold maxPrimeFac; split_ifs with h
  · exact ⟨fun hle p hp => le_trans (by exact_mod_cast le_max' _ _ hp) hle, fun hall => hall _ (max'_mem _ h)⟩
  · exact ⟨fun _ p hp => (h ⟨p, hp⟩).elim, fun _ => by norm_num; exact hy⟩


lemma sum_rpow_smooth_le_euler (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {α : ℝ} (hα : 0 < α) (M : ℕ) :
    ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n ∧ n ≤ M ∧ n.primeFactors ⊆ P) →
      (∑ n ∈ S, (n : ℝ) ^ (-α)) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-α))⁻¹ := by
  induction P using Finset.induction_on with
  | empty =>
    intro S hS
    have hsub : S ⊆ {1} := fun n hn => by
      rcases hS n hn with ⟨hn1, _, hpf⟩; rw [mem_singleton]; by_contra hne1
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne1
      exact notMem_empty p (hpf (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (by simp)
  | insert p P hpP ih =>
    intro S hS
    have hp := hP p (mem_insert_self p P)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    rw [prod_insert hpP]
    let fib : ℕ → Finset ℕ := fun k => (S.filter (fun n => n.factorization p = k)).image (fun n => n / p ^ k)
    have hfib : ∀ k, ∀ m ∈ fib k, 1 ≤ m ∧ m ≤ M ∧ m.primeFactors ⊆ P := by
      intro k m hm; rcases mem_image.mp hm with ⟨n, hn, rfl⟩
      rcases hS n (mem_filter.mp hn).1 with ⟨hn1, hnM, hpf⟩
      have hd : p ^ k ∣ n := (mem_filter.mp hn).2 ▸ Nat.ordProj_dvd n p
      refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.pow_pos hp.pos), le_trans (Nat.div_le_self _ _) hnM, fun q hq => ?_⟩
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hqm := Nat.dvd_of_mem_primeFactors hq
      rcases mem_insert.mp (hpf (Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hqm (Nat.div_dvd_of_dvd hd), by omega⟩)) with hqp | hqP
      · exfalso; subst hqp
        have hd2 : q ^ (k + 1) ∣ n := by rw [pow_succ, ← Nat.mul_div_cancel' hd]; exact mul_dvd_mul_left _ hqm
        have := (hq_pr.pow_dvd_iff_le_factorization (show n ≠ 0 by omega)).mp hd2
        have := (mem_filter.mp hn).2; omega
      · exact hqP
    have hpart : (∑ n ∈ S, (n : ℝ) ^ (-α)) =
        ∑ k ∈ range (M + 1), ∑ n ∈ S.filter (fun n => n.factorization p = k), (n : ℝ) ^ (-α) := by
      rw [← sum_fiberwise_of_maps_to (g := fun n => n.factorization p) (t := range (M + 1))]
      intro n hn; rcases hS n hn with ⟨hn1, hnM, _⟩; rw [mem_range]
      have h1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      have h2 := Nat.pow_le_pow_left hp.two_le (n.factorization p)
      have h3 := Nat.lt_two_pow_self (n := n.factorization p); omega
    have hfs : ∀ k, (∑ n ∈ S.filter (fun n => n.factorization p = k), (n : ℝ) ^ (-α)) =
        ((p : ℝ) ^ (-α)) ^ k * (∑ m ∈ fib k, (m : ℝ) ^ (-α)) := fun k => by
      rw [mul_sum]
      rw [sum_image (fun n1 h1 n2 h2 heq => by
        have hd1 : p ^ k ∣ n1 := (mem_filter.mp h1).2 ▸ Nat.ordProj_dvd n1 p
        have hd2 : p ^ k ∣ n2 := (mem_filter.mp h2).2 ▸ Nat.ordProj_dvd n2 p
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq])]
      refine sum_congr rfl fun n hn => ?_
      have hd : p ^ k ∣ n := (mem_filter.mp hn).2 ▸ Nat.ordProj_dvd n p
      have hm : (n : ℝ) = (p : ℝ) ^ k * ((n / p ^ k : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
      rw [hm, Real.mul_rpow (by positivity) (by positivity)]
      congr 1; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity), mul_comm]
    rw [hpart, sum_congr rfl fun k _ => hfs k]
    have hr1 : ∀ q, Nat.Prime q → (q : ℝ) ^ (-α) < 1 := fun q hq => by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      rw [Real.rpow_neg (by linarith)]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hα)
    calc (∑ k ∈ range (M + 1), ((p : ℝ) ^ (-α)) ^ k * (∑ m ∈ fib k, (m : ℝ) ^ (-α)))
        ≤ (∑ k ∈ range (M + 1), ((p : ℝ) ^ (-α)) ^ k) * (∏ q ∈ P, (1 - (q : ℝ) ^ (-α))⁻¹) := by
          rw [sum_mul]; exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih hP' (fib k) (hfib k)) (by positivity)
      _ ≤ (1 - (p : ℝ) ^ (-α))⁻¹ * (∏ q ∈ P, (1 - (q : ℝ) ^ (-α))⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun q hq => by have := hr1 q (hP' q hq); positivity)
          have hlt := hr1 p hp
          rw [geom_sum_eq hlt.ne, inv_eq_one_div,
            show ((p : ℝ) ^ (-α)) ^ (M + 1) - 1 = -(1 - ((p : ℝ) ^ (-α)) ^ (M + 1)) by ring,
            show (p : ℝ) ^ (-α) - 1 = -(1 - (p : ℝ) ^ (-α)) by ring, neg_div_neg_eq]
          exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ ((p : ℝ) ^ (-α)) ^ (M + 1) by positivity]) (by linarith)


lemma smooth_count_bound {M : ℕ} (hM : 1 ≤ M) {y : ℝ} (hy : 100 ≤ y)
    {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1) :
    (((Icc 1 M).filter (fun n => (maxPrimeFac n : ℝ) ≤ y)).card : ℝ) ≤
      (M : ℝ) ^ α * rexp (4 * y ^ (1 - α) * (2 * lg (lg y) + 102)) := by
  let S := (Icc 1 M).filter (fun n => (maxPrimeFac n : ℝ) ≤ y)
  let P := (Icc 1 ⌊y⌋₊).filter Nat.Prime
  have hs1 : (S.card : ℝ) ≤ (M : ℝ) ^ α * ∑ n ∈ S, ((n : ℝ) ^ (-α)) := by
    rw [mul_sum]; calc (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun n hn => by
        have hI := mem_Icc.mp (mem_filter.mp hn).1
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hI.1
        have hle := Real.rpow_le_rpow hnR.le (by exact_mod_cast hI.2 : (n : ℝ) ≤ (M : ℝ)) (by linarith)
        calc (1 : ℝ) = (n : ℝ) ^ α * (n : ℝ) ^ (-α) := by rw [← Real.rpow_add hnR, add_neg_cancel, Real.rpow_zero]
          _ ≤ (M : ℝ) ^ α * (n : ℝ) ^ (-α) := mul_le_mul_of_nonneg_right hle (by positivity)
  have hs2 : (∑ n ∈ S, (n : ℝ) ^ (-α)) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-α))⁻¹ :=
    sum_rpow_smooth_le_euler P (fun p hp => (mem_filter.mp hp).2) (by linarith) M S fun n hn => by
      have hI := mem_Icc.mp (mem_filter.mp hn).1
      refine ⟨hI.1, hI.2, fun p hp => mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
        Nat.le_floor ((maxPrimeFac_le_iff y (by linarith)).mp (mem_filter.mp hn).2 p hp)⟩,
        Nat.prime_of_mem_primeFactors hp⟩⟩
  have hs3 : (∏ p ∈ P, (1 - (p : ℝ) ^ (-α))⁻¹) ≤ rexp (4 * y ^ (1 - α) * (2 * lg (lg y) + 102)) := by
    have hle1 : (∏ p ∈ P, (1 - (p : ℝ) ^ (-α))⁻¹) ≤ ∏ p ∈ P, rexp (4 * ((p : ℝ) ^ (-α))) := by
      refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
        have : (p : ℝ) ^ (-α) < 1 := by rw [Real.rpow_neg (by linarith)]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
        positivity
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
        have h2a : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ α :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα0).trans (Real.rpow_le_rpow (by norm_num) hp2 (by linarith))
        have h43 : (4 : ℝ) / 3 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]; exact Real.sqrt_le_sqrt (by norm_num)
        have hu : (p : ℝ) ^ (-α) ≤ 3 / 4 := by rw [Real.rpow_neg (by linarith), inv_le_iff_one_le_mul₀' (by positivity)]; nlinarith
        have h1 : (1 - (p : ℝ) ^ (-α))⁻¹ ≤ 1 + 4 * (p : ℝ) ^ (-α) := by
          rw [inv_le_iff_one_le_mul₀' (by linarith)]; nlinarith [show 0 ≤ (p : ℝ) ^ (-α) by positivity]
        exact h1.trans (by linarith [Real.add_one_le_exp (4 * (p : ℝ) ^ (-α))])
    rw [← Real.exp_sum] at hle1
    refine hle1.trans (Real.exp_le_exp.mpr ((?_: _ ≤ _).trans (mul_le_mul_of_nonneg_left (mertens_upper_bound hy) (by positivity))))
    rw [mul_sum]; refine sum_le_sum fun p hp => ?_
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp hp).1).2
    have hid : (p : ℝ) ^ (-α) = (p : ℝ) ^ (1 - α) * ((1 : ℝ) / (p : ℝ)) := by
      rw [Real.rpow_sub (by linarith), Real.rpow_one, one_div, Real.rpow_neg (by linarith)]; field_simp [show (p : ℝ) ≠ 0 by linarith]
    rw [hid]
    have hpow := Real.rpow_le_rpow (by linarith) hpy (by linarith : 0 ≤ 1 - α)
    nlinarith [show 0 ≤ (1 : ℝ) / (p : ℝ) by positivity]
  exact hs1.trans (mul_le_mul_of_nonneg_left (hs2.trans hs3) (by positivity))


lemma factorial_mul_sum_powersetCard_prod_le {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) (r : ℕ) :
    (r.factorial : ℝ) * (∑ t ∈ s.powersetCard r, ∏ x ∈ t, f x) ≤ (∑ x ∈ s, f x) ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * (∑ t ∈ s.powersetCard (k + 1), ∏ x ∈ t, f x) ≤
        (∑ x ∈ s, f x) * (∑ u ∈ s.powersetCard k, ∏ y ∈ u, f y) := by
      have h1 : ((k + 1 : ℕ) : ℝ) * (∑ t ∈ s.powersetCard (k + 1), ∏ x ∈ t, f x) =
          ∑ x ∈ s, f x * ∑ u ∈ (s.erase x).powersetCard k, ∏ y ∈ u, f y := by
        calc ((k + 1 : ℕ) : ℝ) * (∑ t ∈ s.powersetCard (k + 1), ∏ x ∈ t, f x)
            = ∑ t ∈ s.powersetCard (k + 1), ∑ x ∈ s, if x ∈ t then ∏ y ∈ t, f y else 0 := by
              rw [mul_sum]; refine sum_congr rfl fun t ht => ?_
              rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp ht).1,
                sum_const, (mem_powersetCard.mp ht).2, nsmul_eq_mul]
          _ = ∑ x ∈ s, ∑ t ∈ (s.powersetCard (k + 1)).filter (fun t => x ∈ t), ∏ y ∈ t, f y := by
              rw [sum_comm]; exact sum_congr rfl fun x _ => (sum_filter _ _).symm
          _ = ∑ x ∈ s, f x * ∑ u ∈ (s.erase x).powersetCard k, ∏ y ∈ u, f y := by
              refine sum_congr rfl fun x hx => ?_; rw [mul_sum]
              refine sum_bij' (fun t _ => t.erase x) (fun u _ => insert x u) ?_ ?_ ?_ ?_ ?_
              · intro t ht; rw [mem_filter, mem_powersetCard] at ht; rw [mem_powersetCard]
                exact ⟨erase_subset_erase x ht.1.1, by rw [card_erase_of_mem ht.2, ht.1.2]; omega⟩
              · intro u hu; rw [mem_powersetCard] at hu
                have hxu : x ∉ u := fun h => (mem_erase.mp (hu.1 h)).1 rfl
                rw [mem_filter, mem_powersetCard]
                exact ⟨⟨insert_subset_iff.mpr ⟨hx, hu.1.trans (erase_subset x s)⟩,
                  by rw [card_insert_of_notMem hxu, hu.2]⟩, mem_insert_self x u⟩
              · intro t ht; exact insert_erase (mem_filter.mp ht).2
              · intro u hu; exact erase_insert (fun h => (mem_erase.mp ((mem_powersetCard.mp hu).1 h)).1 rfl)
              · intro t ht; exact (mul_prod_erase t f (mem_filter.mp ht).2).symm
      rw [h1, sum_mul]
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (powersetCard_mono (erase_subset x s))
          fun u hu _ => prod_nonneg fun y hy => hf y ((mem_powersetCard.mp hu).1 hy)) (hf x hx)
    calc ((k + 1).factorial : ℝ) * (∑ t ∈ s.powersetCard (k + 1), ∏ x ∈ t, f x)
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * (∑ t ∈ s.powersetCard (k + 1), ∏ x ∈ t, f x)) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ (∑ x ∈ s, f x) * ((k.factorial : ℝ) * (∑ u ∈ s.powersetCard k, ∏ y ∈ u, f y)) := by
          have := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ)); linarith
      _ ≤ (∑ x ∈ s, f x) ^ (k + 1) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih (sum_nonneg hf)


lemma multiples_in_Icc_card_le {a0 H0 d : ℕ} (hd : 1 ≤ d) (hdH : d ≤ H0) :
    (((Icc a0 (a0 + H0)).filter (fun N => d ∣ N)).card : ℝ) ≤ 2 * (H0 : ℝ) / (d : ℝ) := by
  let T := (Icc a0 (a0 + H0)).filter (fun N => d ∣ N)
  change (T.card : ℝ) ≤ _
  by_cases hne : T.Nonempty
  · let mn := T.min' hne; let mx := T.max' hne
    have hinj : Set.InjOn (fun m => m / d) (T : Set ℕ) := fun x hx y hy h => by
      dsimp only at h; rw [← Nat.mul_div_cancel' (mem_filter.mp hx).2, ← Nat.mul_div_cancel' (mem_filter.mp hy).2, h]
    have hsub : T.image (fun m => m / d) ⊆ Icc (mn / d) (mx / d) := fun q hq => by
      rcases mem_image.mp hq with ⟨m, hm, rfl⟩
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (min'_le _ _ hm), Nat.div_le_div_right (le_max' _ _ hm)⟩
    have hcard : T.card ≤ (mx / d - mn / d) + 1 := by
      have h1 := (card_image_of_injOn hinj).symm.trans_le (card_le_card hsub)
      rw [Nat.card_Icc] at h1; omega
    have hdm : (mx / d - mn / d) * d ≤ H0 := by
      rw [Nat.sub_mul, Nat.div_mul_cancel (mem_filter.mp (max'_mem _ hne)).2,
        Nat.div_mul_cancel (mem_filter.mp (min'_mem _ hne)).2]
      have := (mem_Icc.mp (mem_filter.mp (min'_mem _ hne)).1).1
      have := (mem_Icc.mp (mem_filter.mp (max'_mem _ hne)).1).2; omega
    have h1 : ((mx / d - mn / d : ℕ) : ℝ) ≤ (H0 : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast hdm
    have h2 : (1 : ℝ) ≤ (H0 : ℝ) / (d : ℝ) := by rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hdH
    have h3 : (T.card : ℝ) ≤ ((mx / d - mn / d : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    have h4 : 2 * (H0 : ℝ) / (d : ℝ) = (H0 : ℝ) / (d : ℝ) + (H0 : ℝ) / (d : ℝ) := by ring
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp; positivity


lemma prod_primes_dvd {s : Finset ℕ} {N : ℕ} (hs : ∀ p ∈ s, Nat.Prime p ∧ p ∣ N) :
    (∏ p ∈ s, p) ∣ N := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [prod_insert hps]
    have hp := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q ∧ q ∣ N := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp.1 (hs' q hq).1).mpr (fun h => hps (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd hp.2 (ih hs')


lemma ordinary_targets_bound (M2 : ℝ) (hM2 : 1 ≤ M2) :
    ∀ᶠ X : ℕ in atTop,
      ∀ a0 H0 : ℕ, X ≤ a0 → a0 + H0 ≤ 2 * X → (X : ℝ) ^ ((1 : ℝ) / 5) ≤ (H0 : ℝ) →
        (((Icc a0 (a0 + H0)).filter (fun N =>
          (lg (X : ℝ)) ^ (500 * M2) < (5 : ℝ) ^ (N.primeFactors.card))).card : ℝ) ≤
          2 * (H0 : ℝ) / (lg (X : ℝ)) ^ M2 := by
  have hev1 : ∀ᶠ X : ℕ in atTop, (1000 : ℝ) ≤ lg (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1000 : ℝ))
  have hev2 : ∀ᶠ X : ℕ in atTop, lg (200 * M2) + 200 ≤ lg (lg (X : ℝ)) :=
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (lg (200 * M2) + 200))
  have hev3 : ∀ᶠ X : ℕ in atTop, lg (100 : ℝ) * (200 * M2 * lg (lg (X : ℝ))) ≤ lg (X : ℝ) := by
    have hden : 0 < lg 100 * 200 * M2 + 1 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 100); positivity
    have hlo := (isLittleO_log_rpow_atTop zero_lt_one).bound (show 0 < 1 / (lg 100 * 200 * M2 + 1) by positivity)
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually hlo, hev1] with X hX hL
    have hLL : 0 < lg (lg (X : ℝ)) := Real.log_pos (by linarith)
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos hLL, Real.rpow_one,
      abs_of_pos (show 0 < lg (X : ℝ) by linarith)] at hX
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hden] at hX; nlinarith
  filter_upwards [hev1, hev2, hev3, eventually_ge_atTop (16 : ℕ)] with X hL hLL hY_exp hX16
  intro a0 H0 ha0 htop hH0
  set L : ℝ := lg (X : ℝ)
  have hLpos : 0 < L := by linarith
  have hLL200 : (200 : ℝ) ≤ lg L := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 200 * M2 by linarith)]
  set Y : ℝ := rexp (L / (200 * M2 * lg L))
  have hY100 : 100 ≤ Y := by rw [← Real.log_le_iff_le_exp (by norm_num), le_div_iff₀ (by positivity)]; exact hY_exp
  set r : ℕ := Nat.ceil (20 * M2 * lg L)
  have hr_ge : 20 * M2 * lg L ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos : 1 ≤ r := by exact_mod_cast (show (1 : ℝ) ≤ (r : ℝ) by nlinarith)
  have hr_le : (r : ℝ) ≤ 21 * M2 * lg L := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 20 * M2 * lg L by positivity); nlinarith
  have hYr : Y ^ r ≤ (H0 : ℝ) := by
    have hYr_eq : Y ^ r = rexp ((r : ℝ) * (L / (200 * M2 * lg L))) := by dsimp only [Y]; rw [← Real.exp_nat_mul]
    rw [hYr_eq]
    have hexp : (r : ℝ) * (L / (200 * M2 * lg L)) ≤ (1 / 5 : ℝ) * L := by
      have hden : 0 < 200 * M2 * lg L := by positivity
      calc (r : ℝ) * (L / (200 * M2 * lg L))
          ≤ (21 * M2 * lg L) * (L / (200 * M2 * lg L)) := mul_le_mul_of_nonneg_right hr_le (by positivity)
        _ = (21 / 200 : ℝ) * L := by field_simp [hden.ne']
        _ ≤ (1 / 5 : ℝ) * L := by linarith
    exact (Real.exp_le_exp.mpr hexp).trans (by
      rw [mul_comm, ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (X : ℝ))]; exact hH0)
  let P := (Icc 1 ⌊Y⌋₊).filter Nat.Prime
  let Bad := (Icc a0 (a0 + H0)).filter (fun N => L ^ (500 * M2) < (5 : ℝ) ^ N.primeFactors.card)
  have hbad : ∀ N ∈ Bad, 2 * r ≤ (N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y)).card := by
    intro N hN
    have hNI := (mem_filter.mp hN).1
    have hN1 : 1 ≤ N := by have := (mem_Icc.mp hNI).1; omega
    have hN2X : N ≤ 2 * X := le_trans (mem_Icc.mp hNI).2 htop
    let B : Finset ℕ := N.primeFactors.filter (fun p : ℕ => Y < (p : ℝ))
    let Aset : Finset ℕ := N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y)
    have hsp : N.primeFactors.card = Aset.card + B.card := by
      have h1 := card_filter_add_card_filter_not (s := N.primeFactors) (p := fun p : ℕ => (p : ℝ) ≤ Y)
      have hneg : N.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Y) = B := by ext p; simp [B]
      rw [hneg] at h1; exact h1.symm
    have hB : (B.card : ℝ) ≤ 201 * M2 * lg L := by
      have hprod : Y ^ B.card ≤ (N : ℝ) := by
        have hn1 : ∏ p ∈ B, p ≤ N := (prod_le_prod_of_subset_of_one_le (filter_subset _ _)
          fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le).trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N))
        calc Y ^ B.card = ∏ _p ∈ B, Y := by simp
          _ ≤ ∏ p ∈ B, (p : ℝ) := prod_le_prod₀ (fun _ _ => by linarith) fun p hp => (mem_filter.mp hp).2.le
          _ = ((∏ p ∈ B, p : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (N : ℝ) := by exact_mod_cast hn1
      have hlg : (B.card : ℝ) * (L / (200 * M2 * lg L)) ≤ (201 / 200 : ℝ) * L := by
        have h1 : Real.log (Y ^ B.card) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log (by positivity) (hprod.trans (by exact_mod_cast hN2X))
        rw [Real.log_pow, Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h1
        have hl2 : Real.log 2 ≤ 1 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
        linarith
      rw [mul_div_assoc', div_le_iff₀ (by positivity)] at hlg
      exact le_of_mul_le_mul_right (by linarith : (B.card : ℝ) * L ≤ (201 * M2 * lg L) * L) hLpos
    by_contra hlt; push Not at hlt
    have htot : (N.primeFactors.card : ℝ) ≤ 243 * M2 * lg L := by
      have : (N.primeFactors.card : ℝ) = (Aset.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hsp
      have : (Aset.card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hlt.le
      linarith
    have hlog5 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : rexp 2 = rexp 1 * rexp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_gt_d9]
    have hlp : Real.log ((5 : ℝ) ^ N.primeFactors.card) ≤ 500 * M2 * lg L := by
      rw [Real.log_pow]; nlinarith [mul_le_mul_of_nonneg_left hlog5 (show (0 : ℝ) ≤ (N.primeFactors.card : ℝ) by positivity)]
    have hple : (5 : ℝ) ^ N.primeFactors.card ≤ L ^ (500 * M2) := by
      rw [Real.rpow_def_of_pos hLpos, ← Real.exp_log (by positivity : (0 : ℝ) < (5 : ℝ) ^ N.primeFactors.card)]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith [(mem_filter.mp hN).2]
  have hcc : (Bad.card : ℝ) * ((Nat.choose (2 * r) r : ℕ) : ℝ) ≤
      ∑ S ∈ P.powersetCard r, (((Icc a0 (a0 + H0)).filter (fun N => (∏ p ∈ S, p) ∣ N)).card : ℝ) := by
    have h1 : Bad.card * Nat.choose (2 * r) r ≤
        ∑ N ∈ Icc a0 (a0 + H0), Nat.choose ((N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y)).card) r :=
      calc Bad.card * Nat.choose (2 * r) r = ∑ _N ∈ Bad, Nat.choose (2 * r) r := by simp
        _ ≤ ∑ N ∈ Bad, Nat.choose ((N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y)).card) r :=
              sum_le_sum fun N hN => Nat.choose_le_choose r (hbad N hN)
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have h2 : (∑ N ∈ Icc a0 (a0 + H0), Nat.choose ((N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y)).card) r) =
        ∑ S ∈ P.powersetCard r, ((Icc a0 (a0 + H0)).filter (fun N => (∏ p ∈ S, p) ∣ N)).card := by
      have ht : ∀ N ∈ Icc a0 (a0 + H0), Nat.choose ((N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y)).card) r =
          ((P.powersetCard r).filter (fun S => (∏ p ∈ S, p) ∣ N)).card := fun N hN => by
        have hN0 : N ≠ 0 := by have := (mem_Icc.mp hN).1; omega
        rw [← card_powersetCard]; apply congrArg Finset.card; ext S
        simp only [mem_powersetCard, mem_filter]
        refine ⟨fun ⟨hs, hc⟩ => ⟨⟨fun p hp => ?_, hc⟩, prod_primes_dvd fun p hp => ?_⟩,
          fun ⟨⟨hs, hc⟩, hd⟩ => ⟨fun p hp => ?_, hc⟩⟩
        · have h := hs hp; simp only [mem_filter, Nat.mem_primeFactors] at h
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1.1.one_lt.le, Nat.le_floor h.2⟩, h.1.1⟩
        · have h := (mem_filter.mp (hs hp)).1
          exact ⟨Nat.prime_of_mem_primeFactors h, Nat.dvd_of_mem_primeFactors h⟩
        · have h := mem_filter.mp (hs hp)
          exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.2, dvd_trans (dvd_prod_of_mem _ hp) hd, hN0⟩,
            (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp h.1).2⟩
      rw [sum_congr rfl ht]; simp_rw [card_filter]; exact sum_comm
    exact_mod_cast (h1.trans_eq h2)
  have hsp : (∑ S ∈ P.powersetCard r, (((Icc a0 (a0 + H0)).filter (fun N => (∏ p ∈ S, p) ∣ N)).card : ℝ)) ≤
      2 * (H0 : ℝ) * (∑ S ∈ P.powersetCard r, ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
    rw [mul_sum]; refine sum_le_sum fun S hS => ?_
    have hSs := (mem_powersetCard.mp hS).1
    have hd1 : 1 ≤ ∏ p ∈ S, p := one_le_prod fun p hp => (mem_filter.mp (hSs hp)).2.one_lt.le
    have hdH : ∏ p ∈ S, p ≤ H0 := by
      have hR : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (H0 : ℝ) := by
        calc ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, (p : ℝ) := by push_cast; rfl
          _ ≤ ∏ _p ∈ S, Y := prod_le_prod₀ (fun _ _ => by positivity) fun p hp =>
                (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp (hSs hp)).1).2
          _ = Y ^ r := by rw [prod_const, (mem_powersetCard.mp hS).2]
          _ ≤ (H0 : ℝ) := hYr
      exact_mod_cast hR
    have hm := multiples_in_Icc_card_le (a0 := a0) hd1 hdH
    have hprod_inv : (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      simp only [Nat.cast_prod, one_div, prod_inv_distrib]
    rwa [div_eq_mul_one_div, hprod_inv] at hm
  have hcomb : (Bad.card : ℝ) * (r : ℝ) ^ r ≤ 2 * (H0 : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r := by
    have hdesc : (r : ℝ) ^ r ≤ ((Nat.choose (2 * r) r : ℕ) : ℝ) * (r.factorial : ℝ) := by
      have h1 : r ^ r ≤ r.factorial * Nat.choose (2 * r) r := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        calc r ^ r = ∏ _i ∈ range r, r := by simp
          _ ≤ ∏ i ∈ range r, (2 * r - i) := prod_le_prod fun i hi => by rw [mem_range] at hi; omega
      have h2 : (r : ℝ) ^ r ≤ (r.factorial : ℝ) * ((Nat.choose (2 * r) r : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    calc (Bad.card : ℝ) * (r : ℝ) ^ r
        ≤ (r.factorial : ℝ) * ((Bad.card : ℝ) * ((Nat.choose (2 * r) r : ℕ) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hdesc (show (0 : ℝ) ≤ (Bad.card : ℝ) by positivity); linarith
      _ ≤ 2 * (H0 : ℝ) * ((r.factorial : ℝ) * (∑ S ∈ P.powersetCard r, ∏ p ∈ S, (1 : ℝ) / (p : ℝ))) := by
          have := mul_le_mul_of_nonneg_left (hcc.trans hsp) (show (0 : ℝ) ≤ (r.factorial : ℝ) by positivity); linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_mul_sum_powersetCard_prod_le P _ (fun _ _ => by positivity) r) (by positivity)
  have hmert : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ 3 * lg L := by
    have h1 := mertens_upper_bound hY100
    have hlY : lg Y ≤ L := by dsimp only [Y, lg, rexp]; rw [Real.log_exp]; exact div_le_self hLpos.le (by nlinarith)
    linarith [Real.log_le_log (Real.log_pos (by linarith : (1 : ℝ) < Y)) hlY]
  have hrat : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) / (r : ℝ) ≤ rexp (-1) := by
    rw [div_le_iff₀ (by exact_mod_cast hr_pos : (0 : ℝ) < (r : ℝ))]
    have hex : (3 : ℝ) / 20 ≤ rexp (-1) := by
      dsimp only [rexp]; rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; linarith [Real.exp_one_lt_d9]
    nlinarith [mul_le_mul_of_nonneg_right hex (show (0 : ℝ) ≤ (r : ℝ) by positivity)]
  rw [← le_div_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) ^ r), mul_div_assoc, ← div_pow] at hcomb
  calc (Bad.card : ℝ) ≤ 2 * (H0 : ℝ) * (rexp (-1)) ^ r :=
        hcomb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat r) (by positivity))
    _ = 2 * (H0 : ℝ) * rexp (-(r : ℝ)) := by congr 1; dsimp only [rexp]; rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ 2 * (H0 : ℝ) * rexp (-M2 * lg L) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    _ = 2 * (H0 : ℝ) / L ^ M2 := by rw [div_eq_mul_inv, Real.rpow_def_of_pos hLpos, ← Real.exp_neg]; congr 2; ring


def eExp (x : ℝ) : ℂ := cexp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))


lemma norm_eExp (x : ℝ) : ‖eExp x‖ = 1 := by
  unfold eExp
  rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ)) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _


lemma eExp_add (x y : ℝ) : eExp (x + y) = eExp x * eExp y := by
  unfold eExp; rw [← Complex.exp_add]; congr 1; push_cast; ring


lemma eExp_int (k : ℤ) : eExp (k : ℝ) = 1 := by
  unfold eExp; rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k


lemma eExp_add_int (x : ℝ) (k : ℤ) : eExp (x + (k : ℝ)) = eExp x := by
  rw [eExp_add, eExp_int, mul_one]


lemma eExp_hasDerivAt (c t : ℝ) :
    HasDerivAt (fun x : ℝ => eExp (c * x)) ((2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) * eExp (c * t)) t := by
  unfold eExp
  have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ))).cexp
  convert h1 using 1
  · ext x; congr 1; simp only [Complex.ofRealCLM_apply]; push_cast; ring
  · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; push_cast; ring


def ramanujanSum (d N : ℕ) : ℂ :=
  ∑ a ∈ range d, if Nat.Coprime a d then cexp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ)) else 0


lemma ramanujanSum_neg_eq {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    (∑ a ∈ (range d).filter (fun a => Nat.Coprime a d), eExp (-((N : ℝ) * (a : ℝ) / (d : ℝ)))) = ramanujanSum d N := by
  have : NeZero d := ⟨by omega⟩
  unfold ramanujanSum; rw [← sum_filter]
  refine sum_bij' (fun a _ => (-(a : ZMod d)).val) (fun a _ => (-(a : ZMod d)).val) ?_ ?_ ?_ ?_ ?_
  · intro a ha; rw [mem_filter, mem_range] at ha ⊢
    refine ⟨ZMod.val_lt _, (ZMod.isUnit_iff_coprime _ d).mp ?_⟩
    rw [ZMod.natCast_zmod_val]; exact ((ZMod.isUnit_iff_coprime a d).mpr ha.2).neg
  · intro a ha; rw [mem_filter, mem_range] at ha ⊢
    refine ⟨ZMod.val_lt _, (ZMod.isUnit_iff_coprime _ d).mp ?_⟩
    rw [ZMod.natCast_zmod_val]; exact ((ZMod.isUnit_iff_coprime a d).mpr ha.2).neg
  · intro a ha; rw [mem_filter, mem_range] at ha
    rw [ZMod.natCast_zmod_val, neg_neg, ZMod.val_natCast_of_lt ha.1]
  · intro a ha; rw [mem_filter, mem_range] at ha
    rw [ZMod.natCast_zmod_val, neg_neg, ZMod.val_natCast_of_lt ha.1]
  · intro a _
    have hzd : (d : ℤ) ∣ (((-(a : ZMod d)).val : ℤ) * (N : ℤ) + (N : ℤ) * (a : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp; ring
    rcases hzd with ⟨q, hq⟩
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have harg : -((N : ℝ) * (a : ℝ) / (d : ℝ)) + (q : ℝ) = (((((-(a : ZMod d)).val * N : ℕ) : ℝ)) / (d : ℝ)) := by
      have hqR : (((-(a : ZMod d)).val : ℝ) * (N : ℝ) + (N : ℝ) * (a : ℝ)) = (d : ℝ) * (q : ℝ) := by exact_mod_cast hq
      push_cast; field_simp [hd0]; linarith
    rw [← eExp_add_int _ q, harg]; unfold eExp; congr 1; push_cast; ring


lemma ramanujanSum_one_eq_moebius {d : ℕ} (hd : 1 ≤ d) :
    ramanujanSum d 1 = (μ d : ℂ) := by
  have hsum : ∀ n : ℕ, 0 < n → (∑ m ∈ n.divisors, ramanujanSum m 1) = if n = 1 then 1 else 0 := by
    intro n hn
    have hgeom : (∑ k ∈ range n, eExp ((k : ℝ) / (n : ℝ))) = if n = 1 then 1 else 0 := by
      let w : ℂ := eExp (1 / (n : ℝ))
      have hp : ∀ k : ℕ, eExp ((k : ℝ) / (n : ℝ)) = w ^ k := fun k => by
        dsimp only [w, eExp]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      simp_rw [hp]
      by_cases hn1 : n = 1
      · subst hn1; simp
      · simp only [hn1, ↓reduceIte]
        have hwn : w ^ n = 1 := by rw [← hp n, div_self (by positivity : (n : ℝ) ≠ 0)]; exact eExp_int 1
        have hwne : w ≠ 1 := fun hw1 => by
          rw [show w = cexp (2 * (Real.pi : ℂ) * Complex.I * ((1 / (n : ℝ) : ℝ) : ℂ)) from rfl,
            Complex.exp_eq_one_iff] at hw1
          rcases hw1 with ⟨z, hz⟩
          have h1 : ((1 / (n : ℝ) : ℝ) : ℂ) = (z : ℂ) := mul_left_cancel₀
            (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0) (by linear_combination hz)
          have h2 : (1 : ℝ) = (z : ℝ) * (n : ℝ) := (div_eq_iff (by positivity)).mp (by exact_mod_cast h1)
          have h3 : (n : ℤ) ∣ 1 := ⟨z, by exact_mod_cast (by linarith : (1 : ℝ) = (n : ℝ) * (z : ℝ))⟩
          have := Int.natAbs_le_of_dvd_ne_zero h3 (by norm_num); omega
        exact (mul_eq_zero.mp (by rw [geom_sum_mul, hwn, sub_self])).resolve_right (sub_ne_zero.mpr hwne)
    have hfib : (∑ m ∈ n.divisors, ∑ k ∈ (range n).filter (fun k => n / Nat.gcd k n = m), eExp ((k : ℝ) / (n : ℝ))) =
        ∑ k ∈ range n, eExp ((k : ℝ) / (n : ℝ)) :=
      sum_fiberwise_of_maps_to (g := fun k => n / Nat.gcd k n) (t := n.divisors)
        (fun k _ => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k n), by omega⟩) _
    rw [← hgeom, ← hfib]
    refine sum_congr rfl fun m hm => ?_
    have hmd := Nat.dvd_of_mem_divisors hm; have hmp := Nat.pos_of_mem_divisors hm
    let g := n / m; have hgp : 0 < g := Nat.div_pos (Nat.le_of_dvd (by omega) hmd) hmp
    have hmg : g * m = n := Nat.div_mul_cancel hmd
    unfold ramanujanSum; rw [← sum_filter]
    refine sum_bij' (fun r _ => r * g) (fun k _ => k / g) ?_ ?_ ?_ ?_ ?_
    · intro r hr; rw [mem_filter, mem_range] at hr ⊢
      refine ⟨by nlinarith, ?_⟩
      have hgc : Nat.gcd (r * g) n = g := by rw [← hmg, mul_comm g m, Nat.gcd_mul_right, hr.2.gcd_eq_one, one_mul]
      rw [hgc]; exact Nat.div_eq_of_eq_mul_left hgp (by linarith)
    · intro k hk; rw [mem_filter, mem_range] at hk ⊢
      have hgc : Nat.gcd k n = g := Nat.eq_of_mul_eq_mul_right hmp
        (by rw [← hk.2, Nat.mul_div_cancel' (Nat.gcd_dvd_right k n), hk.2, hmg])
      refine ⟨(Nat.div_lt_iff_lt_mul hgp).mpr (by linarith [hk.1]), ?_⟩
      have hcop := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right k (by omega) : 0 < Nat.gcd k n)
      have hng : n / g = m := Nat.div_eq_of_eq_mul_left hgp (by linarith)
      rwa [hgc, hng] at hcop
    · intro r _; exact Nat.mul_div_cancel r hgp
    · intro k hk; rw [mem_filter] at hk
      have hgc : Nat.gcd k n = g := Nat.eq_of_mul_eq_mul_right hmp
        (by rw [← hk.2, Nat.mul_div_cancel' (Nat.gcd_dvd_right k n), hk.2, hmg])
      exact Nat.div_mul_cancel (hgc ▸ Nat.gcd_dvd_left k n)
    · intro r _; unfold eExp; congr 1
      have hnC : (n : ℂ) = (g : ℂ) * (m : ℂ) := by exact_mod_cast hmg.symm
      have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hgp.ne'
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hmp.ne'
      push_cast; rw [hnC]; field_simp [hg0, hm0]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
    (f := fun m => ramanujanSum m 1) (g := fun n => if n = 1 then (1 : ℂ) else 0)).mp hsum d hd
  rw [← hinv, Nat.sum_divisorsAntidiagonal' (fun x y => (μ x : ℂ) * (if y = 1 then (1 : ℂ) else 0)),
    sum_eq_single 1 (fun _ _ hb => by simp [hb]) (fun h => (h (Nat.one_mem_divisors.mpr (by omega))).elim)]
  simp


lemma ramanujanSum_coprime_mul {d : ℕ} (hd : 1 ≤ d) (a : ℤ) (hcop : Nat.Coprime a.natAbs d) :
    (∑ r ∈ (range d).filter (fun r => Nat.Coprime r d), eExp ((a : ℝ) * (r : ℝ) / (d : ℝ))) = (μ d : ℂ) := by
  have : NeZero d := ⟨by omega⟩
  rw [← ramanujanSum_one_eq_moebius hd]; unfold ramanujanSum; rw [← sum_filter]
  have hau : IsUnit (a : ZMod d) := by
    have hval : ((a : ZMod d).val : ZMod d) = (a : ZMod d) := ZMod.natCast_zmod_val _
    rw [← hval, ZMod.isUnit_iff_coprime]
    have hzd : (d : ℤ) ∣ a - ((a : ZMod d).val : ℤ) := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
    have hcopZ : IsCoprime a (d : ℤ) := by
      have hn := Nat.isCoprime_iff_coprime.mpr hcop
      rcases Int.natAbs_eq a with h | h <;> rw [h]
      · exact_mod_cast hn
      · exact (by exact_mod_cast hn : IsCoprime (a.natAbs : ℤ) (d : ℤ)).neg_left
    rcases hzd with ⟨q, hq⟩; rcases hcopZ with ⟨u, v, huv⟩
    have hcopN : IsCoprime (((a : ZMod d).val : ℕ) : ℤ) (d : ℤ) :=
      ⟨u, v + u * q, by linear_combination huv - u * hq⟩
    exact Nat.isCoprime_iff_coprime.mp hcopN
  obtain ⟨u, hu⟩ := hau
  refine sum_bij' (fun r _ => ((u : ZMod d) * (r : ZMod d)).val)
    (fun s _ => ((u⁻¹ : (ZMod d)ˣ) * (s : ZMod d)).val) ?_ ?_ ?_ ?_ ?_
  · intro r hr; rw [mem_filter, mem_range] at hr ⊢
    refine ⟨ZMod.val_lt _, (ZMod.isUnit_iff_coprime _ d).mp ?_⟩
    rw [ZMod.natCast_zmod_val]; exact u.isUnit.mul ((ZMod.isUnit_iff_coprime r d).mpr hr.2)
  · intro s hs; rw [mem_filter, mem_range] at hs ⊢
    refine ⟨ZMod.val_lt _, (ZMod.isUnit_iff_coprime _ d).mp ?_⟩
    rw [ZMod.natCast_zmod_val]; exact u⁻¹.isUnit.mul ((ZMod.isUnit_iff_coprime s d).mpr hs.2)
  · intro r hr; rw [mem_filter, mem_range] at hr
    rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.inv_mul, one_mul, ZMod.val_natCast_of_lt hr.1]
  · intro s hs; rw [mem_filter, mem_range] at hs
    rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul, ZMod.val_natCast_of_lt hs.1]
  · intro r _
    have hzd : (d : ℤ) ∣ (a * (r : ℤ) - (((u : ZMod d) * (r : ZMod d)).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hu]
    rcases hzd with ⟨q, hq⟩
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have harg : (a : ℝ) * (r : ℝ) / (d : ℝ) = ((((u : ZMod d) * (r : ZMod d)).val : ℝ) / (d : ℝ)) + (q : ℝ) := by
      have hqR : (a : ℝ) * (r : ℝ) - (((u : ZMod d) * (r : ZMod d)).val : ℝ) = (d : ℝ) * (q : ℝ) := by exact_mod_cast hq
      field_simp [hd0]; linarith
    rw [harg, eExp_add_int]; unfold eExp; congr 1; push_cast; ring


lemma abel_ap_vonMangoldt_approx
    (C_ap : ℝ) (hCap : 0 < C_ap)
    (hgrh : ∀ q a M : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ M →
      |(∑ k ∈ (range (M + 1)).filter (fun k => k % q = a % q), Λ k) - (M : ℝ) / (φ q : ℝ)| ≤
        C_ap * Real.sqrt (M : ℝ) * (lg (2 * (q : ℝ) * (M : ℝ))) ^ 2)
    (d r : ℕ) (hd : 1 ≤ d) (hcop : Nat.Coprime r d)
    (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v)
    (Ψ Ψ' : ℝ → ℂ) (hderiv : ∀ t ∈ Set.Icc u v, HasDerivAt Ψ (Ψ' t) t)
    (hcont' : ContinuousOn Ψ' (Set.Icc u v))
    (M0 M1 : ℝ) (hM0 : ∀ t ∈ Set.Icc u v, ‖Ψ t‖ ≤ M0) (hM1 : (∫ t in u..v, ‖Ψ' t‖) ≤ M1) :
    ‖(∑ k ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun k => k % d = r % d), Ψ (k : ℝ) * (Λ k : ℂ)) -
      ((1 / (φ d : ℝ) : ℝ) : ℂ) * (∫ t in u..v, Ψ t)‖ ≤
      (2 * M0 + M1) * (C_ap * Real.sqrt v * (lg (2 * (d : ℝ) * v)) ^ 2 + 1) := by
  let c : ℕ → ℂ := fun k => if k % d = r % d then (Λ k : ℂ) else 0
  let S : ℝ → ℂ := fun t => ∑ k ∈ Icc 0 ⌊t⌋₊, c k
  let E : ℝ → ℂ := fun t => S t - ((t / (φ d : ℝ) : ℝ) : ℂ)
  let B : ℝ := C_ap * Real.sqrt v * (lg (2 * (d : ℝ) * v)) ^ 2 + 1
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hB0 : 0 ≤ B := by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (d : ℝ) * v by nlinarith); dsimp only [B]; positivity
  have hEb : ∀ t ∈ Set.Icc u v, ‖E t‖ ≤ B := fun t ht => by
    have hfl2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; linarith [ht.1])
    have hfl2R : (2 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hfl2
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith [ht.1])
    have hfl_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have hSr : S t = ((∑ k ∈ (range (⌊t⌋₊ + 1)).filter (fun k => k % d = r % d), Λ k : ℝ) : ℂ) := by
      dsimp only [S, c]; rw [sum_filter, show Icc 0 ⌊t⌋₊ = range (⌊t⌋₊ + 1) by ext k; simp only [mem_Icc, mem_range]; omega]
      push_cast; exact sum_congr rfl fun k _ => by split_ifs <;> simp
    have hEr : ‖E t‖ = |(∑ k ∈ (range (⌊t⌋₊ + 1)).filter (fun k => k % d = r % d), Λ k) - t / (φ d : ℝ)| := by
      dsimp only [E]; rw [hSr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hEr]
    have htot1 : (1 : ℝ) ≤ (φ d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hdiff : |(⌊t⌋₊ : ℝ) / (φ d : ℝ) - t / (φ d : ℝ)| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_nonpos (by linarith), abs_of_pos (by linarith), div_le_one (by linarith)]; linarith
    have hmon : C_ap * Real.sqrt (⌊t⌋₊ : ℝ) * (lg (2 * (d : ℝ) * (⌊t⌋₊ : ℝ))) ^ 2 ≤
        C_ap * Real.sqrt v * (lg (2 * (d : ℝ) * v)) ^ 2 := by
      have h1 : 0 ≤ lg (2 * (d : ℝ) * (⌊t⌋₊ : ℝ)) := Real.log_nonneg (by nlinarith)
      have h2 : lg (2 * (d : ℝ) * (⌊t⌋₊ : ℝ)) ≤ lg (2 * (d : ℝ) * v) :=
        Real.log_le_log (by nlinarith) (by nlinarith [ht.2])
      have h3 : Real.sqrt (⌊t⌋₊ : ℝ) ≤ Real.sqrt v := Real.sqrt_le_sqrt (hfl_le.trans ht.2)
      gcongr
    have htri := abs_sub_le (∑ k ∈ (range (⌊t⌋₊ + 1)).filter (fun k => k % d = r % d), Λ k)
      ((⌊t⌋₊ : ℝ) / (φ d : ℝ)) (t / (φ d : ℝ))
    linarith [hgrh d r ⌊t⌋₊ hd hcop hfl2]
  have hdiff : ∀ t ∈ Set.Icc u v, DifferentiableAt ℝ Ψ t := fun t ht => (hderiv t ht).differentiableAt
  have hdeq : ∀ t ∈ Set.Icc u v, deriv Ψ t = Ψ' t := fun t ht => (hderiv t ht).deriv
  have habel := sum_mul_eq_sub_sub_integral_mul c (show 0 ≤ u by linarith) huv hdiff
    (hcont'.integrableOn_Icc.congr_fun (fun t ht => (hdeq t ht).symm) measurableSet_Icc)
  rw [← intervalIntegral.integral_of_le huv] at habel
  have hcontΨ : ContinuousOn Ψ (Set.Icc u v) := fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
  have hΨi : IntervalIntegrable Ψ volume u v := hcontΨ.intervalIntegrable_of_Icc huv
  have htΨi : IntervalIntegrable (fun t : ℝ => (t : ℂ) * Ψ' t) volume u v :=
    (Complex.continuous_ofReal.continuousOn.mul hcont').intervalIntegrable_of_Icc huv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
    (f := fun x : ℝ => (x : ℂ) * Ψ x) (f' := fun t : ℝ => Ψ t + (t : ℂ) * Ψ' t)
    (fun t ht => by
      rw [Set.uIcc_of_le huv] at ht
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).fun_mul (hderiv t ht))
    (hΨi.add htΨi)
  rw [intervalIntegral.integral_add hΨi htΨi] at hftc
  have hmain : ((1 / (φ d : ℝ) : ℝ) : ℂ) * (∫ t in u..v, Ψ t) =
      Ψ v * (((v / (φ d : ℝ) : ℝ) : ℂ)) - Ψ u * (((u / (φ d : ℝ) : ℝ) : ℂ)) -
        ∫ t in u..v, Ψ' t * (((t / (φ d : ℝ) : ℝ) : ℂ)) := by
    have h1 : (∫ t in u..v, Ψ t) = (v : ℂ) * Ψ v - (u : ℂ) * Ψ u - ∫ t in u..v, (t : ℂ) * Ψ' t := by linear_combination hftc
    have h2 : (∫ t in u..v, ((1 / (φ d : ℝ) : ℝ) : ℂ) * ((t : ℂ) * Ψ' t)) =
        ∫ t in u..v, Ψ' t * (((t / (φ d : ℝ) : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun t _ => by push_cast; ring
    rw [h1, mul_sub, mul_sub, ← intervalIntegral.integral_const_mul, h2]
    push_cast; ring
  have hdSi : IntervalIntegrable (fun t : ℝ => Ψ' t * S t) volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    exact integrableOn_mul_sum_Icc (m := 0) c (show 0 ≤ u by linarith) hcont'.integrableOn_Icc
  have hdli : IntervalIntegrable (fun t : ℝ => Ψ' t * (((t / (φ d : ℝ) : ℝ) : ℂ))) volume u v :=
    (hcont'.mul (Complex.continuous_ofReal.continuousOn.comp (continuous_id.div_const _).continuousOn
      (fun _ _ => Set.mem_univ _))).intervalIntegrable_of_Icc huv
  have hdid : (∑ k ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun k => k % d = r % d), Ψ (k : ℝ) * (Λ k : ℂ)) -
      ((1 / (φ d : ℝ) : ℝ) : ℂ) * (∫ t in u..v, Ψ t) =
      Ψ v * E v - Ψ u * E u - ∫ t in u..v, Ψ' t * E t := by
    have hse : (∑ k ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun k => k % d = r % d), Ψ (k : ℝ) * (Λ k : ℂ)) =
        ∑ k ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, Ψ (k : ℝ) * c k := by
      rw [sum_filter]; exact sum_congr rfl fun k _ => by dsimp only [c]; split_ifs <;> simp
    have hia : (∫ t in u..v, deriv Ψ t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) = ∫ t in u..v, Ψ' t * S t :=
      intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le huv] at ht; rw [hdeq t ht]
    rw [hse, habel, hia, hmain, show (∫ t in u..v, Ψ' t * E t) = (∫ t in u..v, Ψ' t * S t) -
      ∫ t in u..v, Ψ' t * (((t / (φ d : ℝ) : ℝ) : ℂ)) by
        rw [← intervalIntegral.integral_sub hdSi hdli]
        exact intervalIntegral.integral_congr fun t _ => by dsimp only [E]; ring]
    dsimp only [E]; ring
  rw [hdid]
  have hni : ‖∫ t in u..v, Ψ' t * E t‖ ≤ M1 * B := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le huv (g := fun t => ‖Ψ' t‖ * B)
      (Filter.Eventually.of_forall fun t ht => by
        rw [norm_mul (Ψ' t) (E t)]
        exact mul_le_mul_of_nonneg_left (hEb t ⟨ht.1.le, ht.2⟩) (norm_nonneg _))
      ((hcont'.norm.mul_const B).intervalIntegrable_of_Icc (μ := volume) huv)
    rw [intervalIntegral.integral_mul_const] at hle; exact hle.trans (mul_le_mul_of_nonneg_right hM1 hB0)
  have h1 : ‖Ψ v * E v‖ ≤ M0 * B := by
    rw [norm_mul]; exact mul_le_mul (hM0 v ⟨huv, le_rfl⟩) (hEb v ⟨huv, le_rfl⟩) (norm_nonneg _) ((norm_nonneg _).trans (hM0 v ⟨huv, le_rfl⟩))
  have h2 : ‖Ψ u * E u‖ ≤ M0 * B := by
    rw [norm_mul]; exact mul_le_mul (hM0 u ⟨le_rfl, huv⟩) (hEb u ⟨le_rfl, huv⟩) (norm_nonneg _) ((norm_nonneg _).trans (hM0 u ⟨le_rfl, huv⟩))
  calc ‖Ψ v * E v - Ψ u * E u - ∫ t in u..v, Ψ' t * E t‖
      ≤ ‖Ψ v * E v - Ψ u * E u‖ + ‖∫ t in u..v, Ψ' t * E t‖ := norm_sub_le _ _
    _ ≤ (‖Ψ v * E v‖ + ‖Ψ u * E u‖) + ‖∫ t in u..v, Ψ' t * E t‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (2 * M0 + M1) * B := by linarith


lemma nonprime_primePow_card_le {v : ℝ} (hv : 2 ≤ v) :
    (((Icc 1 ⌊v⌋₊).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k)).card : ℝ) ≤
      Real.sqrt v * (2 * lg v + 1) := by
  let S := (Icc 1 ⌊v⌋₊).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k)
  let A := Icc 1 ⌊Real.sqrt v⌋₊; let B := Icc 2 (⌊2 * lg v⌋₊ + 1)
  have hsub : S ⊆ (A ×ˢ B).image (fun pm => pm.1 ^ pm.2) := fun k hk => by
    rw [mem_filter, mem_Icc] at hk
    rcases (isPrimePow_nat_iff k).mp hk.2.1 with ⟨p, m, hp, hmpos, rfl⟩
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      rw [hm1, pow_one] at hk; exact hk.2.2 hp
    have hkv : (p : ℝ) ^ m ≤ v := by exact_mod_cast (Nat.le_floor_iff (by linarith)).mp hk.1.2
    have hp_le : p ≤ ⌊Real.sqrt v⌋₊ := Nat.le_floor (by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (p : ℝ))]
      exact Real.sqrt_le_sqrt ((pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hm2).trans hkv))
    have hm_le : m ≤ ⌊2 * lg v⌋₊ + 1 := by
      have hlg : (m : ℝ) * lg 2 ≤ lg v := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) ((pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) m).trans hkv)
      have hl2 : (1 : ℝ) / 2 < lg 2 := by
        rw [div_lt_iff₀ (by norm_num), mul_comm, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2),
          Real.lt_log_iff_exp_lt (by positivity), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; linarith [Real.exp_one_lt_d9]
      have := Nat.le_floor (show (m : ℝ) ≤ 2 * lg v by nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]); omega
    exact mem_image.mpr ⟨(p, m), mem_product.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, hp_le⟩, mem_Icc.mpr ⟨hm2, hm_le⟩⟩, rfl⟩
  have hc : (S.card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_image_le.trans_eq (card_product A B))
  have hA : (A.card : ℝ) ≤ Real.sqrt v := by
    dsimp only [A]; rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (Real.sqrt_nonneg v)
  have hB : (B.card : ℝ) ≤ 2 * lg v + 1 := by
    dsimp only [B]; rw [Nat.card_Icc]
    have hfl : (⌊2 * lg v⌋₊ : ℝ) ≤ 2 * lg v := Nat.floor_le (by have := Real.log_nonneg (show (1 : ℝ) ≤ v by linarith); positivity)
    have hcast : ((⌊2 * lg v⌋₊ + 1 + 1 - 2 : ℕ) : ℝ) ≤ (⌊2 * lg v⌋₊ : ℝ) := by exact_mod_cast (show ⌊2 * lg v⌋₊ + 1 + 1 - 2 ≤ ⌊2 * lg v⌋₊ by omega)
    linarith
  exact hc.trans (mul_le_mul hA hB (by positivity) (Real.sqrt_nonneg v))


lemma prime_power_diff_bound {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v)
    (P : ℕ → Prop) (f : ℕ → ℂ) (hf : ∀ k ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, ‖f k‖ ≤ 1) :
    ‖(∑ q ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun q => Nat.Prime q ∧ P q), f q) -
      (∑ k ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter P, (f k / (lg (k : ℝ) : ℂ)) * (Λ k : ℂ))‖ ≤
      Real.sqrt v * (2 * lg v + 1) := by
  have h1 : (∑ q ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun q => Nat.Prime q ∧ P q), f q) =
      ∑ k ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter P, if Nat.Prime k then (f k / (lg (k : ℝ) : ℂ)) * (Λ k : ℂ) else 0 := by
    rw [← sum_filter, filter_filter, show (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun q => Nat.Prime q ∧ P q) =
      (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun k => P k ∧ Nat.Prime k) by ext k; simp only [mem_filter]; tauto]
    refine sum_congr rfl fun k hk => ?_
    have hpr := (mem_filter.mp hk).2.2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
    have h0 : ((lg (k : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
    field_simp [h0]
  rw [h1, ← sum_sub_distrib]
  have h2 : (∑ k ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter P,
      ((if Nat.Prime k then (f k / (lg (k : ℝ) : ℂ)) * (Λ k : ℂ) else 0) - (f k / (lg (k : ℝ) : ℂ)) * (Λ k : ℂ))) =
      - ∑ k ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun k => P k ∧ IsPrimePow k ∧ ¬ Nat.Prime k),
        (f k / (lg (k : ℝ) : ℂ)) * (Λ k : ℂ) := by
    rw [← sum_neg_distrib]
    symm
    have hf2 : (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun k => P k ∧ IsPrimePow k ∧ ¬ Nat.Prime k) =
        ((Ioc ⌊u⌋₊ ⌊v⌋₊).filter P).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k) := by rw [filter_filter]
    rw [hf2, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases hpr : Nat.Prime k
    · simp [hpr]
    · by_cases hpp : IsPrimePow k
      · simp [hpr, hpp]
      · simp [hpr, hpp, ArithmeticFunction.vonMangoldt_apply]
  rw [h2, norm_neg]
  calc ‖∑ k ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun k => P k ∧ IsPrimePow k ∧ ¬ Nat.Prime k),
        (f k / (lg (k : ℝ) : ℂ)) * (Λ k : ℂ)‖
      ≤ ∑ k ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun k => P k ∧ IsPrimePow k ∧ ¬ Nat.Prime k), (1 : ℝ) :=
        (norm_sum_le _ _).trans (sum_le_sum fun k hk => by
          have hkI := (mem_filter.mp hk).1
          have hfl2 : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by norm_num; linarith)
          have hk2 : 2 ≤ k := by have := (mem_Ioc.mp hkI).1; omega
          have hlp : 0 < lg (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
          rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hlp, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, div_mul_eq_mul_div, mul_div_assoc]
          exact (mul_le_mul (hf k hkI) ((div_le_one hlp).mpr ArithmeticFunction.vonMangoldt_le_log) (by positivity) zero_le_one).trans (by norm_num))
    _ ≤ (((Icc 1 ⌊v⌋₊).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k)).card : ℝ) := by
          simp; exact_mod_cast card_le_card fun k hk => by
            rw [mem_filter, mem_Ioc] at hk; rw [mem_filter, mem_Icc]; exact ⟨⟨by omega, hk.1.2⟩, hk.2.2⟩
    _ ≤ Real.sqrt v * (2 * lg v + 1) := nonprime_primePow_card_le (by linarith)


def TInt (X' β : ℝ) : ℂ := ∫ t in X'..(2 * X'), eExp (β * t)


def TeInt (N0 e : ℕ) (lo hi β : ℝ) : ℂ :=
  if lo ≤ hi then ∫ t in lo..hi, ((1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t) : ℝ) : ℂ) * eExp (β * (e : ℝ) * t) else 0


def IeInt (N0 e : ℕ) (a b : ℝ) : ℝ :=
  if a ≤ b then ∫ t in a..b, 1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t) else 0


lemma norm_TInt_le_X' {X' : ℝ} (hX' : 0 ≤ X') (β : ℝ) : ‖TInt X' β‖ ≤ X' := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := X') (b := 2 * X') (C := 1)
    (f := fun t => eExp (β * t)) (fun t _ => by rw [norm_eExp])
  rw [abs_of_nonneg (by linarith : 0 ≤ 2 * X' - X')] at h; unfold TInt; linarith


lemma norm_TInt_le_inv {X' : ℝ} {β : ℝ} (hβ : β ≠ 0) : ‖TInt X' β‖ ≤ 1 / (Real.pi * |β|) := by
  unfold TInt
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)
  have hc : c ≠ 0 := by dsimp only [c]; simp [Real.pi_ne_zero, Complex.I_ne_zero, hβ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => eExp (β * x) / c)
    (fun t _ => by convert (eExp_hasDerivAt β t).div_const c using 1; dsimp only [c]; field_simp [hc, hβ, Real.pi_ne_zero, Complex.I_ne_zero])
    ((by unfold eExp; fun_prop : Continuous fun t : ℝ => eExp (β * t)).intervalIntegrable _ _), ← sub_div, norm_div]
  have hnum : ‖eExp (β * (2 * X')) - eExp (β * X')‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_eExp, norm_eExp]; norm_num)
  have hden : ‖c‖ = 2 * Real.pi * |β| := by
    dsimp only [c]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; ring
  rw [hden]
  calc ‖eExp (β * (2 * X')) - eExp (β * X')‖ / (2 * Real.pi * |β|)
      ≤ 2 / (2 * Real.pi * |β|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (Real.pi * |β|) := by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hβ]


lemma inv_log_prod_deriv_and_tv {N0 e : ℕ} (he : 1 ≤ e) {lo hi : ℝ} (hlo_hi : lo ≤ hi)
    (hlo : rexp 1 ≤ lo) (hhi : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * hi) :
    let h : ℝ → ℝ := fun t => 1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t)
    let h' : ℝ → ℝ := fun t =>
      (e : ℝ) / (((N0 : ℝ) - (e : ℝ) * t) * (lg ((N0 : ℝ) - (e : ℝ) * t)) ^ 2 * lg t) -
        1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * t * (lg t) ^ 2)
    (∀ t ∈ Set.Icc lo hi, HasDerivAt h (h' t) t) ∧ ContinuousOn h' (Set.Icc lo hi) ∧
    (∀ t ∈ Set.Icc lo hi, 0 ≤ h t ∧ h t ≤ 1) ∧ (∫ t in lo..hi, |h' t|) ≤ 2 := by
  intro h h'
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hex1 : (2 : ℝ) < rexp 1 := by linarith [Real.exp_one_gt_d9]
  have hpos : ∀ t ∈ Set.Icc lo hi, rexp 1 ≤ t ∧ rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * t ∧
      1 ≤ lg t ∧ 1 ≤ lg ((N0 : ℝ) - (e : ℝ) * t) := fun t ht => by
    have h1 : rexp 1 ≤ t := hlo.trans ht.1
    have h2 : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * t := by nlinarith [ht.2]
    exact ⟨h1, h2, by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h1,
      by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h2⟩
  have hd_logN : ∀ t ∈ Set.Icc lo hi,
      HasDerivAt (fun x : ℝ => lg ((N0 : ℝ) - (e : ℝ) * x)) (-(e : ℝ) / ((N0 : ℝ) - (e : ℝ) * t)) t := fun t ht => by
    obtain ⟨_, h2, _, _⟩ := hpos t ht
    have hlin : HasDerivAt (fun x : ℝ => (N0 : ℝ) - (e : ℝ) * x) (-(e : ℝ)) t := by
      simpa using (hasDerivAt_const t (N0 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul (e : ℝ))
    have hc := (Real.hasDerivAt_log (by linarith : (N0 : ℝ) - (e : ℝ) * t ≠ 0)).comp t hlin
    convert hc using 1
    · rfl
    · rw [div_eq_mul_inv, mul_comm]
  have hderiv : ∀ t ∈ Set.Icc lo hi, HasDerivAt h (h' t) t := fun t ht => by
    obtain ⟨h1, h2, hl1, hl2⟩ := hpos t ht
    have hd := (hasDerivAt_const t (1 : ℝ)).fun_div ((hd_logN t ht).fun_mul (Real.hasDerivAt_log (by linarith)))
      (mul_ne_zero (by linarith) (by linarith))
    convert hd using 1; dsimp only [h']
    field_simp [show (N0 : ℝ) - (e : ℝ) * t ≠ 0 by linarith, show t ≠ 0 by linarith,
      show lg t ≠ 0 by linarith, show lg ((N0 : ℝ) - (e : ℝ) * t) ≠ 0 by linarith]; ring
  have hcN : ∀ t ∈ Set.Icc lo hi, ContinuousAt (fun x : ℝ => lg ((N0 : ℝ) - (e : ℝ) * x)) t := fun t ht =>
    (hd_logN t ht).continuousAt
  have hcont' : ContinuousOn h' (Set.Icc lo hi) := fun t ht => by
    obtain ⟨h1, h2, hl1, hl2⟩ := hpos t ht
    have hL2 := Real.continuousAt_log (show t ≠ 0 by linarith)
    have hL1 := hcN t ht
    have hA : ContinuousAt (fun x : ℝ => ((N0 : ℝ) - (e : ℝ) * x) * lg ((N0 : ℝ) - (e : ℝ) * x) ^ 2 * lg x) t :=
      (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul (hL1.pow 2)).mul hL2)
    have hB : ContinuousAt (fun x : ℝ => lg ((N0 : ℝ) - (e : ℝ) * x) * x * lg x ^ 2) t :=
      ((hL1.mul continuousAt_id).mul (hL2.pow 2))
    exact ((continuousAt_const.div hA (mul_ne_zero (mul_ne_zero (by linarith) (pow_ne_zero 2 (by linarith))) (by linarith))).sub
      (continuousAt_const.div hB (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (pow_ne_zero 2 (by linarith))))).continuousWithinAt
  have hbound : ∀ t ∈ Set.Icc lo hi, 0 ≤ h t ∧ h t ≤ 1 := fun t ht => by
    obtain ⟨_, _, hl1, hl2⟩ := hpos t ht
    exact ⟨div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith)), div_le_one_of_le₀ (by nlinarith) (by nlinarith)⟩
  let g1 : ℝ → ℝ := fun t => (e : ℝ) / (((N0 : ℝ) - (e : ℝ) * t) * (lg ((N0 : ℝ) - (e : ℝ) * t)) ^ 2)
  let g2 : ℝ → ℝ := fun t => 1 / (t * (lg t) ^ 2)
  have hg1i : IntervalIntegrable g1 volume lo hi := ContinuousOn.intervalIntegrable_of_Icc hlo_hi fun t ht => by
    obtain ⟨_, h2, _, hl2⟩ := hpos t ht
    have hnt0 : (N0 : ℝ) - (e : ℝ) * t ≠ 0 := by linarith
    have hln0 : lg ((N0 : ℝ) - (e : ℝ) * t) ≠ 0 := by linarith
    have hden : ((N0 : ℝ) - (e : ℝ) * t) * lg ((N0 : ℝ) - (e : ℝ) * t) ^ 2 ≠ 0 := mul_ne_zero hnt0 (pow_ne_zero 2 hln0)
    exact (continuousAt_const.div ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul ((hcN t ht).pow 2)) hden).continuousWithinAt
  have hg2i : IntervalIntegrable g2 volume lo hi := ContinuousOn.intervalIntegrable_of_Icc hlo_hi fun t ht => by
    obtain ⟨h1, _, hl1, _⟩ := hpos t ht
    have ht0 : t ≠ 0 := by linarith
    have hl0 : lg t ≠ 0 := by linarith
    have hden : t * lg t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hl0)
    exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) hden).continuousWithinAt
  have htv : (∫ t in lo..hi, |h' t|) ≤ 2 := by
    have hdom : ∀ t ∈ Set.Icc lo hi, |h' t| ≤ g1 t + g2 t := fun t ht => by
      obtain ⟨h1, h2, hl1, hl2⟩ := hpos t ht
      have hp1 : 0 < ((N0 : ℝ) - (e : ℝ) * t) * lg ((N0 : ℝ) - (e : ℝ) * t) ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (by linarith))
      have hp2 : 0 < t * lg t ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (by linarith))
      dsimp only [h', g1, g2]
      calc |_| ≤ |(e : ℝ) / (((N0 : ℝ) - (e : ℝ) * t) * lg ((N0 : ℝ) - (e : ℝ) * t) ^ 2 * lg t)| +
              |1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * t * lg t ^ 2)| := abs_sub _ _
        _ = (e : ℝ) / (((N0 : ℝ) - (e : ℝ) * t) * lg ((N0 : ℝ) - (e : ℝ) * t) ^ 2 * lg t) +
              1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * t * lg t ^ 2) := by
            rw [abs_of_nonneg (div_nonneg (by linarith) (mul_nonneg hp1.le (by linarith))),
              abs_of_nonneg (div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)))]
        _ ≤ _ := add_le_add (div_le_div_of_nonneg_left (by linarith) hp1 (by nlinarith))
            (div_le_div_of_nonneg_left zero_le_one hp2 (by nlinarith))
    have hle := intervalIntegral.integral_mono_on hlo_hi (hcont'.abs.intervalIntegrable_of_Icc hlo_hi) (hg1i.add hg2i) hdom
    rw [intervalIntegral.integral_add hg1i hg2i,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => 1 / lg ((N0 : ℝ) - (e : ℝ) * x))
        (fun t ht => by
          rw [Set.uIcc_of_le hlo_hi] at ht; obtain ⟨_, h2, _, hl2⟩ := hpos t ht
          convert (hasDerivAt_const t (1 : ℝ)).fun_div (hd_logN t ht) (by linarith) using 1
          dsimp only [g1]; field_simp [show (N0 : ℝ) - (e : ℝ) * t ≠ 0 by linarith, show lg ((N0 : ℝ) - (e : ℝ) * t) ≠ 0 by linarith]; ring) hg1i,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(1 / lg x))
        (fun t ht => by
          rw [Set.uIcc_of_le hlo_hi] at ht; obtain ⟨h1, _, hl1, _⟩ := hpos t ht
          convert ((hasDerivAt_const t (1 : ℝ)).fun_div (Real.hasDerivAt_log (by linarith)) (by linarith)).neg using 1
          dsimp only [g2]; field_simp [show t ≠ 0 by linarith, show lg t ≠ 0 by linarith]; ring) hg2i] at hle
    obtain ⟨_, _, hl_lo, hln_lo⟩ := hpos lo ⟨le_rfl, hlo_hi⟩
    obtain ⟨_, _, hl_hi, hln_hi⟩ := hpos hi ⟨hlo_hi, le_rfl⟩
    have ha1 : 1 / lg ((N0 : ℝ) - (e : ℝ) * hi) ≤ 1 := div_le_one_of_le₀ hln_hi (by linarith)
    have ha2 : 0 ≤ 1 / lg ((N0 : ℝ) - (e : ℝ) * lo) := div_nonneg zero_le_one (by linarith)
    have hb1 : 1 / lg lo ≤ 1 := div_le_one_of_le₀ hl_lo (by linarith)
    have hb2 : 0 ≤ 1 / lg hi := div_nonneg zero_le_one (by linarith)
    linarith
  exact ⟨hderiv, hcont', hbound, htv⟩


lemma norm_TeInt_le_len {N0 e : ℕ} (he : 1 ≤ e) {lo hi : ℝ} (hlo_hi : lo ≤ hi)
    (hlo : rexp 1 ≤ lo) (hhi : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * hi) (β : ℝ) :
    ‖TeInt N0 e lo hi β‖ ≤ hi - lo := by
  unfold TeInt; simp only [hlo_hi, ↓reduceIte]
  obtain ⟨_, _, hbound, _⟩ := inv_log_prod_deriv_and_tv (N0 := N0) he hlo_hi hlo hhi
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := lo) (b := hi) (C := 1)
    (f := fun t => ((1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t) : ℝ) : ℂ) * eExp (β * (e : ℝ) * t))
    (fun t ht => by
      rw [Set.uIoc_of_le hlo_hi] at ht; have hb := hbound t ⟨ht.1.le, ht.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1, norm_eExp, mul_one]; exact hb.2)
  rwa [abs_of_nonneg (sub_nonneg.mpr hlo_hi), one_mul] at h


lemma norm_TeInt_le_inv {N0 e : ℕ} (he : 1 ≤ e) {lo hi : ℝ} (hlo_hi : lo ≤ hi)
    (hlo : rexp 1 ≤ lo) (hhi : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * hi) {β : ℝ} (hβ : β ≠ 0) :
    ‖TeInt N0 e lo hi β‖ ≤ 1 / ((e : ℝ) * |β|) := by
  unfold TeInt; simp only [hlo_hi, ↓reduceIte]
  obtain ⟨hderiv, hcont', hbound, htv⟩ := inv_log_prod_deriv_and_tv (N0 := N0) he hlo_hi hlo hhi
  let h : ℝ → ℝ := fun t => 1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t)
  let h' : ℝ → ℝ := fun t =>
    (e : ℝ) / (((N0 : ℝ) - (e : ℝ) * t) * (lg ((N0 : ℝ) - (e : ℝ) * t)) ^ 2 * lg t) -
      1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * t * (lg t) ^ 2)
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((β * (e : ℝ)) : ℂ)
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have he0 : e ≠ 0 := by omega
  have hc : c ≠ 0 := by dsimp only [c]; simp [Real.pi_ne_zero, Complex.I_ne_zero, hβ, he0]
  have hE : ∀ t : ℝ, HasDerivAt (fun x : ℝ => eExp (β * (e : ℝ) * x) / c) (eExp (β * (e : ℝ) * t)) t := fun t => by
    convert (eExp_hasDerivAt (β * (e : ℝ)) t).div_const c using 1
    dsimp only [c]; push_cast; field_simp [hc, hβ, hepos.ne', Real.pi_ne_zero, Complex.I_ne_zero]
  have hch : ContinuousOn (fun x : ℝ => (h x : ℂ)) (Set.Icc lo hi) :=
    fun t ht => (hderiv t ht).ofReal_comp.continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun x : ℝ => (h' x : ℂ) * (eExp (β * (e : ℝ) * x) / c)) volume lo hi :=
    ((Complex.continuous_ofReal.continuousOn.comp hcont' (fun _ _ => Set.mem_univ _)).mul
      (by unfold eExp; fun_prop : Continuous fun x : ℝ => eExp (β * (e : ℝ) * x) / c).continuousOn).intervalIntegrable_of_Icc hlo_hi
  have hint2 : IntervalIntegrable (fun x : ℝ => (h x : ℂ) * eExp (β * (e : ℝ) * x)) volume lo hi :=
    (hch.mul (by unfold eExp; fun_prop : Continuous fun x : ℝ => eExp (β * (e : ℝ) * x)).continuousOn).intervalIntegrable_of_Icc hlo_hi
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := lo) (b := hi)
    (f := fun x : ℝ => (h x : ℂ) * (eExp (β * (e : ℝ) * x) / c))
    (fun t ht => by rw [Set.uIcc_of_le hlo_hi] at ht; exact (hderiv t ht).ofReal_comp.fun_mul (hE t))
    (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hid : (∫ t in lo..hi, (h t : ℂ) * eExp (β * (e : ℝ) * t)) =
      (h hi : ℂ) * (eExp (β * (e : ℝ) * hi) / c) - (h lo : ℂ) * (eExp (β * (e : ℝ) * lo) / c) -
        ∫ t in lo..hi, (h' t : ℂ) * (eExp (β * (e : ℝ) * t) / c) := by linear_combination hftc
  change ‖∫ t in lo..hi, (h t : ℂ) * eExp (β * (e : ℝ) * t)‖ ≤ _
  rw [hid]
  have hcn : ‖c‖ = 2 * Real.pi * (e : ℝ) * |β| := by
    dsimp only [c]; rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos hepos]; ring
  have hEn : ∀ t : ℝ, ‖eExp (β * (e : ℝ) * t) / c‖ = 1 / (2 * Real.pi * (e : ℝ) * |β|) := fun t => by
    rw [norm_div, norm_eExp, hcn]
  have hhb : ∀ t ∈ Set.Icc lo hi, ‖(h t : ℂ) * (eExp (β * (e : ℝ) * t) / c)‖ ≤ 1 / (2 * Real.pi * (e : ℝ) * |β|) := fun t ht => by
    rw [norm_mul, hEn t, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbound t ht).1]
    nlinarith [(hbound t ht).2, show 0 < 1 / (2 * Real.pi * (e : ℝ) * |β|) by positivity]
  have hib : ‖∫ t in lo..hi, (h' t : ℂ) * (eExp (β * (e : ℝ) * t) / c)‖ ≤ 2 / (2 * Real.pi * (e : ℝ) * |β|) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le hlo_hi
      (g := fun t => |h' t| * (1 / (2 * Real.pi * (e : ℝ) * |β|)))
      (Filter.Eventually.of_forall fun t _ => by
        rw [norm_mul ((h' t : ℂ)) (eExp (β * (e : ℝ) * t) / c), Complex.norm_real, Real.norm_eq_abs, hEn t])
      ((hcont'.abs.mul_const _).intervalIntegrable_of_Icc (μ := volume) hlo_hi)
    rw [intervalIntegral.integral_mul_const] at hle
    have hmul2 := mul_le_mul_of_nonneg_right htv (show 0 ≤ 1 / (2 * Real.pi * (e : ℝ) * |β|) by positivity)
    have h2eq : 2 * (1 / (2 * Real.pi * (e : ℝ) * |β|)) = 2 / (2 * Real.pi * (e : ℝ) * |β|) := by ring
    linarith
  have htot : ‖(h hi : ℂ) * (eExp (β * (e : ℝ) * hi) / c) - (h lo : ℂ) * (eExp (β * (e : ℝ) * lo) / c) -
      ∫ t in lo..hi, (h' t : ℂ) * (eExp (β * (e : ℝ) * t) / c)‖ ≤ 4 / (2 * Real.pi * (e : ℝ) * |β|) := by
    have hsum4 : 4 / (2 * Real.pi * (e : ℝ) * |β|) =
        1 / (2 * Real.pi * (e : ℝ) * |β|) + 1 / (2 * Real.pi * (e : ℝ) * |β|) + 2 / (2 * Real.pi * (e : ℝ) * |β|) := by ring
    calc ‖_‖ ≤ (‖(h hi : ℂ) * (eExp (β * (e : ℝ) * hi) / c)‖ + ‖(h lo : ℂ) * (eExp (β * (e : ℝ) * lo) / c)‖) +
          ‖∫ t in lo..hi, (h' t : ℂ) * (eExp (β * (e : ℝ) * t) / c)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by linarith [hhb hi ⟨hlo_hi, le_rfl⟩, hhb lo ⟨le_rfl, hlo_hi⟩]
  refine htot.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_gt_three, show 0 < (e : ℝ) * |β| by positivity]


lemma continuous_TInt (X' : ℝ) : Continuous (TInt X') :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by unfold eExp; fun_prop : Continuous fun p : ℝ × ℝ => eExp (p.1 * p.2)) X' (2 * X')


lemma continuous_TeInt {N0 e : ℕ} (he : 1 ≤ e) {lo hi : ℝ}
    (hlo : rexp 1 ≤ lo) (hhi : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * hi) :
    Continuous (TeInt N0 e lo hi) := by
  unfold TeInt; split_ifs with hlo_hi
  · obtain ⟨hderiv, _, hbound, _⟩ := inv_log_prod_deriv_and_tv (N0 := N0) he hlo_hi hlo hhi
    have hch : ContinuousOn (fun t : ℝ => ((1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t) : ℝ) : ℂ)) (Set.Icc lo hi) :=
      fun t ht => (hderiv t ht).ofReal_comp.continuousAt.continuousWithinAt
    refine continuous_iff_continuousAt.mpr fun β0 => intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ => (1 : ℝ)) (Filter.Eventually.of_forall fun β =>
        (hch.mul (by unfold eExp; fun_prop : Continuous fun t : ℝ => eExp (β * (e : ℝ) * t)).continuousOn).aestronglyMeasurable
          measurableSet_Icc |>.mono_set (by rw [Set.uIoc_of_le hlo_hi]; exact Set.Ioc_subset_Icc_self))
      (Filter.Eventually.of_forall fun β => Filter.Eventually.of_forall fun t ht => by
        rw [Set.uIoc_of_le hlo_hi] at ht; have hb := hbound t ⟨ht.1.le, ht.2⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1, norm_eExp, mul_one]; exact hb.2)
      intervalIntegrable_const (Filter.Eventually.of_forall fun t _ =>
        (by unfold eExp; fun_prop : Continuous fun β : ℝ => _).continuousAt)
  · exact continuous_const


lemma integrable_TInt_mul_TeInt {X' : ℝ} (hX' : 0 < X') {N0 e : ℕ} (he : 1 ≤ e)
    {lo hi : ℝ} (hlo_hi : lo ≤ hi) (hlo : rexp 1 ≤ lo) (hhi : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * hi) :
    Integrable (fun β : ℝ => TInt X' β * TeInt N0 e lo hi β) := by
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  let C0 : ℝ := 2 * max (X' * (hi - lo)) (1 / (Real.pi * (e : ℝ)))
  refine (integrable_inv_one_add_sq.const_mul C0).mono'
    ((continuous_TInt X').mul (continuous_TeInt he hlo hhi)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun β => ?_)
  rw [norm_mul]
  have hm1 : X' * (hi - lo) ≤ max (X' * (hi - lo)) (1 / (Real.pi * (e : ℝ))) := le_max_left _ _
  have hm2 : 1 / (Real.pi * (e : ℝ)) ≤ max (X' * (hi - lo)) (1 / (Real.pi * (e : ℝ))) := le_max_right _ _
  have hm0 : 0 ≤ max (X' * (hi - lo)) (1 / (Real.pi * (e : ℝ))) := le_trans (by positivity) hm2
  by_cases h1 : |β| ≤ 1
  · have hsq : 1 + β ^ 2 ≤ 2 := by nlinarith [sq_abs β, abs_nonneg β]
    have hinv : (1 : ℝ) / 2 ≤ (1 + β ^ 2)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (by linarith [sq_nonneg β])]; exact hsq
    calc ‖TInt X' β‖ * ‖TeInt N0 e lo hi β‖ ≤ X' * (hi - lo) :=
          mul_le_mul (norm_TInt_le_X' hX'.le β) (norm_TeInt_le_len he hlo_hi hlo hhi β) (norm_nonneg _) hX'.le
      _ ≤ C0 * (1 / 2) := by dsimp only [C0]; linarith
      _ ≤ C0 * (1 + β ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (by dsimp only [C0]; positivity)
  · push Not at h1
    have hβ0 : β ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
    have hsq : 1 + β ^ 2 ≤ 2 * β ^ 2 := by nlinarith [sq_abs β]
    have hinv : (1 : ℝ) / (2 * β ^ 2) ≤ (1 + β ^ 2)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]; exact hsq
    calc ‖TInt X' β‖ * ‖TeInt N0 e lo hi β‖
        ≤ (1 / (Real.pi * |β|)) * (1 / ((e : ℝ) * |β|)) :=
          mul_le_mul (norm_TInt_le_inv hβ0) (norm_TeInt_le_inv he hlo_hi hlo hhi hβ0) (norm_nonneg _) (by positivity)
      _ = (1 / (Real.pi * (e : ℝ))) * (2 * (1 / (2 * β ^ 2))) := by
          have : |β| * |β| = β ^ 2 := by rw [← sq, sq_abs]
          field_simp [Real.pi_ne_zero, hepos.ne', hβ0, abs_ne_zero.mpr hβ0]; linarith
      _ ≤ C0 * (1 + β ^ 2)⁻¹ := by
          have := mul_le_mul hm2 (mul_le_mul_of_nonneg_left hinv zero_le_two) (by positivity) hm0
          dsimp only [C0]; linarith


lemma fourier_inversion_T_Te {X' : ℝ} (hX' : 0 < X') {N0 e : ℕ} (he : 1 ≤ e)
    {lo hi : ℝ} (hlo_hi : lo ≤ hi) (hlo : rexp 1 ≤ lo) (hhi : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * hi) (N : ℕ) :
    let a := max lo (((N : ℝ) - 2 * X') / (e : ℝ))
    let b := min hi (((N : ℝ) - X') / (e : ℝ))
    Integrable (fun β : ℝ => TInt X' β * TeInt N0 e lo hi β * eExp (-(N : ℝ) * β)) ∧
    (∫ β : ℝ, TInt X' β * TeInt N0 e lo hi β * eExp (-(N : ℝ) * β)) = (IeInt N0 e a b : ℂ) := by
  intro a b
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast hepos.ne'
  have hpi := integrable_TInt_mul_TeInt hX' he hlo_hi hlo hhi
  have hint_m : Integrable (fun β : ℝ => TInt X' β * TeInt N0 e lo hi β * eExp (-(N : ℝ) * β)) :=
    hpi.norm.mono' (hpi.aestronglyMeasurable.mul (by unfold eExp; fun_prop : Continuous fun β : ℝ => eExp (-(N : ℝ) * β)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun β => by rw [norm_mul, norm_eExp, mul_one])
  refine ⟨hint_m, ?_⟩
  let F1 : ℝ → ℂ := (Set.Ioc X' (2 * X')).indicator (fun _ => (1 : ℂ))
  let F2 : ℝ → ℂ := (Set.Ioc ((e : ℝ) * lo) ((e : ℝ) * hi)).indicator (fun v =>
    ((1 / ((e : ℝ) * lg ((N0 : ℝ) - v) * lg (v / (e : ℝ))) : ℝ) : ℂ))
  have hF1i : Integrable F1 := (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  obtain ⟨hderiv, _, _, _⟩ := inv_log_prod_deriv_and_tv (N0 := N0) he hlo_hi hlo hhi
  have hF2i : Integrable F2 := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    have hch : ContinuousOn (fun t : ℝ => ((1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t) : ℝ) : ℂ)) (Set.Icc lo hi) :=
      fun t ht => (hderiv t ht).ofReal_comp.continuousAt.continuousWithinAt
    have hc2 : ContinuousOn (fun v : ℝ => ((1 / ((e : ℝ) * lg ((N0 : ℝ) - v) * lg (v / (e : ℝ))) : ℝ) : ℂ))
        (Set.Icc ((e : ℝ) * lo) ((e : ℝ) * hi)) := by
      refine ((hch.comp (continuous_id.div_const (e : ℝ)).continuousOn (fun v hv => by
        have h := Set.mem_Icc.mp hv; exact ⟨(le_div_iff₀' hepos).mpr h.1, (div_le_iff₀' hepos).mpr h.2⟩)).div_const (e : ℂ)).congr fun v _ => ?_
      dsimp only [Function.comp_apply, id_eq]; rw [mul_div_cancel₀ v hepos.ne']; push_cast; field_simp [heC]
    exact hc2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hscale : ∀ (u v : ℝ) (g : ℝ → ℂ), u ≤ v →
      (∫ x in ((e : ℝ) * u)..((e : ℝ) * v), g x) = (e : ℂ) * ∫ t in u..v, g ((e : ℝ) * t) := fun u v g _ => by
    have h1 := congrArg (fun z : ℂ => (e : ℂ) * z)
      (intervalIntegral.integral_comp_mul_left g (a := u) (b := v) (c := (e : ℝ)) hepos.ne')
    simp only [Complex.real_smul, ← mul_assoc, Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ heC, one_mul] at h1
    exact h1.symm
  have hFT1 : ∀ ξ : ℝ, FourierTransform.fourier F1 ξ = TInt X' (-ξ) := fun ξ => by
    rw [Real.fourier_eq']; dsimp only [F1, TInt]
    simp_rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [show (fun x : ℝ => cexp (↑(-2 * Real.pi * (ξ * x)) * Complex.I) * (Set.Ioc X' (2 * X')).indicator (fun _ => (1 : ℂ)) x) =
      (Set.Ioc X' (2 * X')).indicator (fun x => eExp ((-ξ) * x)) by
        ext x; by_cases hx : x ∈ Set.Ioc X' (2 * X')
        · simp only [Set.indicator_of_mem hx, mul_one]; unfold eExp; congr 1; push_cast; ring
        · simp [Set.indicator_of_notMem hx],
      integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hFT2 : ∀ ξ : ℝ, FourierTransform.fourier F2 ξ = TeInt N0 e lo hi (-ξ) := fun ξ => by
    rw [Real.fourier_eq']; dsimp only [F2, TeInt]; simp only [hlo_hi, ↓reduceIte]
    simp_rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [show (fun v : ℝ => cexp (↑(-2 * Real.pi * (ξ * v)) * Complex.I) *
        (Set.Ioc ((e : ℝ) * lo) ((e : ℝ) * hi)).indicator (fun v => ((1 / ((e : ℝ) * lg ((N0 : ℝ) - v) * lg (v / (e : ℝ))) : ℝ) : ℂ)) v) =
      (Set.Ioc ((e : ℝ) * lo) ((e : ℝ) * hi)).indicator (fun v =>
        ((1 / ((e : ℝ) * lg ((N0 : ℝ) - v) * lg (v / (e : ℝ))) : ℝ) : ℂ) * eExp ((-ξ) * v)) by
        ext v; by_cases hv : v ∈ Set.Ioc ((e : ℝ) * lo) ((e : ℝ) * hi)
        · simp only [Set.indicator_of_mem hv]; rw [mul_comm]; congr 1; unfold eExp; congr 1; push_cast; ring
        · simp [Set.indicator_of_notMem hv],
      integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hlo_hi hepos.le),
      hscale lo hi _ hlo_hi, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_div_cancel_left₀ t hepos.ne', show (-ξ) * ((e : ℝ) * t) = (-ξ) * (e : ℝ) * t by ring]
    push_cast; field_simp [heC]
  let conv : ℝ → ℂ := convolution F1 F2 (ContinuousLinearMap.mul ℂ ℂ) volume
  have hFTc : ∀ ξ : ℝ, FourierTransform.fourier conv ξ = TInt X' (-ξ) * TeInt N0 e lo hi (-ξ) := fun ξ => by
    rw [Real.fourier_mul_convolution_eq hF1i hF2i ξ, hFT1 ξ, hFT2 ξ]
  have hce : ∀ x : ℝ, conv x = ∫ v in (x - 2 * X')..(x - X'), F2 v := fun x => by
    dsimp only [conv]; rw [convolution_def]; simp only [ContinuousLinearMap.mul_apply']
    rw [show (∫ t : ℝ, F1 t * F2 (x - t)) = ∫ v : ℝ, F1 (x - v) * F2 v by
      simpa only [sub_sub_cancel] using (integral_sub_left_eq_self (fun t : ℝ => F1 t * F2 (x - t)) volume x).symm]
    rw [show (fun v : ℝ => F1 (x - v) * F2 v) = (Set.Ico (x - 2 * X') (x - X')).indicator F2 by
      ext v; dsimp only [F1]; by_cases hv : v ∈ Set.Ico (x - 2 * X') (x - X')
      · have hxv : x - v ∈ Set.Ioc X' (2 * X') := ⟨by linarith [hv.2], by linarith [hv.1]⟩
        simp [Set.indicator_of_mem hv, Set.indicator_of_mem hxv]
      · have hxv : x - v ∉ Set.Ioc X' (2 * X') := fun h => hv ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [Set.indicator_of_notMem hv, Set.indicator_of_notMem hxv],
      integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hcc : Continuous conv := by
    have hpr := intervalIntegral.continuous_primitive (fun _ _ => hF2i.intervalIntegrable) 0
    have hconv_sub : conv = fun x => (∫ v in (0 : ℝ)..(x - X'), F2 v) - (∫ v in (0 : ℝ)..(x - 2 * X'), F2 v) := by
      ext x; rw [hce x, ← intervalIntegral.integral_interval_sub_left hF2i.intervalIntegrable hF2i.intervalIntegrable]
    rw [hconv_sub]
    exact (hpr.comp (continuous_id.sub continuous_const)).sub (hpr.comp (continuous_id.sub continuous_const))
  have hinv := (hF1i.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hF2i).fourierInv_fourier_eq
    (by rw [show FourierTransform.fourier conv = fun ξ => TInt X' (-ξ) * TeInt N0 e lo hi (-ξ) from funext hFTc]; exact hpi.comp_neg)
    (hcc.continuousAt (x := (N : ℝ)))
  have hlhs : FourierTransform.fourierInv (FourierTransform.fourier conv) (N : ℝ) =
      ∫ β : ℝ, TInt X' β * TeInt N0 e lo hi β * eExp (-(N : ℝ) * β) := by
    rw [Real.fourierInv_eq']; simp_rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, hFTc]
    rw [← integral_neg_eq_self (fun β : ℝ => TInt X' β * TeInt N0 e lo hi β * eExp (-(N : ℝ) * β)) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    rw [mul_comm]; unfold eExp; push_cast; ring
  rw [← hlhs, hinv]; change conv (N : ℝ) = _
  rw [hce (N : ℝ), intervalIntegral.integral_of_le (by linarith : (N : ℝ) - 2 * X' ≤ (N : ℝ) - X'),
    ← integral_indicator measurableSet_Ioc]
  dsimp only [F2]
  rw [Set.indicator_indicator, show Set.Ioc ((N : ℝ) - 2 * X') ((N : ℝ) - X') ∩ Set.Ioc ((e : ℝ) * lo) ((e : ℝ) * hi) =
    Set.Ioc ((e : ℝ) * a) ((e : ℝ) * b) by
      ext v; simp only [Set.mem_inter_iff, Set.mem_Ioc]; dsimp only [a, b]
      rw [mul_max_of_nonneg _ _ hepos.le, mul_min_of_nonneg _ _ hepos.le, mul_div_cancel₀ _ hepos.ne', mul_div_cancel₀ _ hepos.ne']
      simp only [max_lt_iff, le_min_iff]; tauto,
    integral_indicator measurableSet_Ioc]
  unfold IeInt; by_cases hab : a ≤ b
  · simp only [hab, ↓reduceIte]
    rw [← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hepos.le),
      hscale a b _ hab, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_div_cancel_left₀ t hepos.ne']; push_cast; field_simp [heC]
  · simp only [hab, ↓reduceIte, Complex.ofReal_zero]
    rw [Set.Ioc_eq_empty (not_lt.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hab) hepos.le)), setIntegral_empty]


lemma tail_integral_T_Te_bound {X' δ : ℝ} (hX' : 0 < X') (hδ : 0 < δ)
    {N0 e : ℕ} (he : 1 ≤ e) {lo hi : ℝ} (hlo_hi : lo ≤ hi) (hlo : rexp 1 ≤ lo)
    (hhi : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * hi) (N : ℕ) :
    let a := max lo (((N : ℝ) - 2 * X') / (e : ℝ))
    let b := min hi (((N : ℝ) - X') / (e : ℝ))
    ‖(∫ β in (-δ)..δ, TInt X' β * TeInt N0 e lo hi β * eExp (-(N : ℝ) * β)) - (IeInt N0 e a b : ℂ)‖ ≤
      2 / (Real.pi * (e : ℝ) * δ) := by
  intro a b
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  obtain ⟨hint, hinv⟩ := fourier_inversion_T_Te hX' he hlo_hi hlo hhi N
  let G : ℝ → ℂ := fun β => TInt X' β * TeInt N0 e lo hi β * eExp (-(N : ℝ) * β)
  change ‖(∫ β in (-δ)..δ, G β) - (IeInt N0 e a b : ℂ)‖ ≤ _; rw [← hinv]
  have hsp : (∫ β in (-δ)..δ, G β) - (∫ β : ℝ, G β) = -(∫ β in (Set.Ioc (-δ) δ)ᶜ, G β) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hadd : (∫ β in Set.Ioc (-δ) δ, G β) + (∫ β in (Set.Ioc (-δ) δ)ᶜ, G β) = ∫ β : ℝ, G β :=
      integral_add_compl (s := Set.Ioc (-δ) δ) measurableSet_Ioc hint
    rw [← hadd]; ring
  have hcpl : (Set.Ioc (-δ) δ)ᶜ = Set.Iic (-δ) ∪ Set.Ioi δ := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    exact ⟨fun h => by by_cases hx : x ≤ -δ; exact Or.inl hx; exact Or.inr (by linarith [not_and.mp h (by linarith)]),
      fun h ⟨h3, h4⟩ => by rcases h with h1 | h2 <;> linarith⟩
  rw [hsp, norm_neg, hcpl, setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => by linarith [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2])
    measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hbt : ∀ β : ℝ, δ ≤ |β| → ‖G β‖ ≤ (1 / (Real.pi * (e : ℝ))) * |β| ^ (-2 : ℝ) := fun β hβ => by
    have hβ0 : β ≠ 0 := fun h => by rw [h, abs_zero] at hβ; linarith
    dsimp only [G]; rw [norm_mul, norm_mul, norm_eExp, mul_one]
    calc ‖TInt X' β‖ * ‖TeInt N0 e lo hi β‖
        ≤ (1 / (Real.pi * |β|)) * (1 / ((e : ℝ) * |β|)) :=
          mul_le_mul (norm_TInt_le_inv hβ0) (norm_TeInt_le_inv he hlo_hi hlo hhi hβ0) (norm_nonneg _) (by positivity)
      _ = (1 / (Real.pi * (e : ℝ))) * |β| ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg β), Real.rpow_natCast]
          field_simp [Real.pi_ne_zero, hepos.ne', abs_ne_zero.mpr hβ0]
  have hri : IntegrableOn (fun β : ℝ => (1 / (Real.pi * (e : ℝ))) * β ^ (-2 : ℝ)) (Set.Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ).const_mul _
  have hval : (∫ β in Set.Ioi δ, (1 / (Real.pi * (e : ℝ))) * β ^ (-2 : ℝ)) = 1 / (Real.pi * (e : ℝ) * δ) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hδ, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp [Real.pi_ne_zero, hepos.ne', hδ.ne']
  have hp : ‖∫ β in Set.Ioi δ, G β‖ ≤ 1 / (Real.pi * (e : ℝ) * δ) :=
    (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint.norm.integrableOn hri measurableSet_Ioi fun β hβ => by
      have h := hbt β (by rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hβ])]; exact (Set.mem_Ioi.mp hβ).le)
      rwa [abs_of_pos (by linarith [Set.mem_Ioi.mp hβ])] at h).trans_eq hval)
  have hn : ‖∫ β in Set.Iic (-δ), G β‖ ≤ 1 / (Real.pi * (e : ℝ) * δ) := by
    have hsub : (∫ β in Set.Iic (-δ), ‖G β‖) = ∫ β in Set.Ioi δ, ‖G (-β)‖ := by
      rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
        ← integral_neg_eq_self]
      congr 1; ext β; by_cases hβ : δ ≤ β
      · rw [Set.indicator_of_mem (show -β ∈ Set.Iic (-δ) by simp [hβ]), Set.indicator_of_mem hβ]
      · rw [Set.indicator_of_notMem (show -β ∉ Set.Iic (-δ) by simp [hβ]), Set.indicator_of_notMem hβ]
    refine (norm_integral_le_integral_norm _).trans (by rw [hsub]; exact
      (setIntegral_mono_on hint.comp_neg.norm.integrableOn hri measurableSet_Ioi fun β hβ => by
        have h := hbt (-β) (by rw [abs_neg, abs_of_pos (by linarith [Set.mem_Ioi.mp hβ])]; exact (Set.mem_Ioi.mp hβ).le)
        rwa [abs_neg, abs_of_pos (by linarith [Set.mem_Ioi.mp hβ])] at h).trans_eq hval)
  have hsum2 : 2 / (Real.pi * (e : ℝ) * δ) = 1 / (Real.pi * (e : ℝ) * δ) + 1 / (Real.pi * (e : ℝ) * δ) := by ring
  calc ‖(∫ β in Set.Iic (-δ), G β) + (∫ β in Set.Ioi δ, G β)‖
      ≤ ‖∫ β in Set.Iic (-δ), G β‖ + ‖∫ β in Set.Ioi δ, G β‖ := norm_add_le _ _
    _ ≤ 2 / (Real.pi * (e : ℝ) * δ) := by linarith


def ell (X' t : ℝ) : ℝ :=
  if X' / 2 ≤ t ∧ t < 4 * X' then 1 / lg t else 0


def gFun (w : Statistic) (X' y : ℝ) (N0 : ℕ) (n : ℤ) : ℂ :=
  if 2 ≤ n ∧ n < (N0 : ℤ) then
    if y < (maxPrimeFac n.toNat : ℝ) then
      ((evalStat w n.toNat * ell X' ((N0 : ℝ) - (n.toNat : ℝ)) : ℝ) : ℂ)
    else 0
  else 0


def qLoEff (w : Statistic) (e : ℕ) (y : ℝ) (N0 : ℕ) (X' : ℝ) : ℝ :=
  max (max (w.qLo e) y) (max (maxPrimeFac e : ℝ) (((N0 : ℝ) - 4 * X') / (e : ℝ)))


def qHiEff (w : Statistic) (e : ℕ) (N0 : ℕ) (X' : ℝ) : ℝ :=
  if w.qUpperUnbdd e then ((N0 : ℝ) - X' / 2) / (e : ℝ)
  else min (w.qHi e) (((N0 : ℝ) - X' / 2) / (e : ℝ))


lemma expSum_eq_sum {c : ℤ → ℂ} {s : Finset ℤ} (hs : ∀ n, n ∉ s → c n = 0) (ϑ : ℝ) :
    expSum c ϑ = ∑ n ∈ s, c n * eExp ((n : ℝ) * ϑ) := by
  unfold expSum
  rw [tsum_eq_sum (s := s) (fun n hn => by simp [hs n hn])]
  refine sum_congr rfl fun n _ => ?_; unfold eExp; congr 2; push_cast; ring


lemma expSum_continuous {c : ℤ → ℂ} {s : Finset ℤ} (hs : ∀ n, n ∉ s → c n = 0) :
    Continuous (expSum c) := by
  have heq : expSum c = fun ϑ => ∑ n ∈ s, c n * eExp ((n : ℝ) * ϑ) := funext (expSum_eq_sum hs)
  rw [heq]; unfold eExp; fun_prop

end
end MAM
end KcAAS
