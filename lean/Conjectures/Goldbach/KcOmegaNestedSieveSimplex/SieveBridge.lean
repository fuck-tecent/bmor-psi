import Mathlib
import Conjectures.Goldbach.KcOmegaTwoLinearSieve
import Conjectures.Goldbach.KcOmegaMertensSums
import Conjectures.Goldbach.KcOmegaMertensSums.Helpers

namespace KcOmegaNested

noncomputable section

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Lower bound on the twin-prime constant and singular series factor -/

private def twinF (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private def logTwin (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2) else 0

private lemma twinF_pos (p : ℕ) : 0 < twinF p := by
  unfold twinF
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  · norm_num

private lemma exp_logTwin (p : ℕ) : Real.exp (logTwin p) = twinF p := by
  unfold logTwin twinF
  split_ifs with h
  · have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
      have := twinF_pos p
      unfold twinF at this
      simp only [h, and_self, ↓reduceIte] at this
      exact this
    exact Real.exp_log hpos
  · exact Real.exp_zero

private lemma summable_logTwin : Summable logTwin := by
  have hdom : Summable (fun p : ℕ => (8 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 8
  refine Summable.of_norm_bounded hdom fun p => ?_
  unfold logTwin
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have hppos : 0 < (p : ℝ) := by linarith
    set u : ℝ := 1 / ((p : ℝ) - 1) ^ 2
    have hu_pos : 0 < u := by positivity
    have hu_le : u ≤ 1 / 4 := by
      dsimp only [u]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h1mu_pos : 0 < 1 - u := by linarith
    have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1mu_pos.le (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_neg]
    have hinv_le : -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
    have hfrac_le : (1 - u)⁻¹ - 1 ≤ 2 * u := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1mu_pos]
      nlinarith
    have h2u_le : 2 * u ≤ 8 * (1 / (p : ℝ) ^ 2) := by
      dsimp only [u]
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · rw [norm_zero]
    positivity

private lemma prod_one_sub_inv_sq (N : ℕ) (hN : 2 ≤ N) :
    ∏ k ∈ Finset.Icc 2 N, (1 - 1 / (k : ℝ) ^ 2) = ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 2 2 = {2} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hIcc, Finset.prod_singleton]
    norm_num
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 2 m := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert hnot, ih]
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    push_cast
    field_simp [hmpos.ne', hm1pos.ne']
    ring

private lemma half_le_C2 :
    (1 / 2 : ℝ) ≤ ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  have hsum := summable_logTwin.hasSum
  have hprod : HasProd twinF (Real.exp (∑' p, logTwin p)) := by
    have hcomp := Real.continuous_exp.continuousAt.tendsto.comp hsum
    have heq : (fun s : Finset ℕ => Real.exp (∑ p ∈ s, logTwin p)) =
        (fun s : Finset ℕ => ∏ p ∈ s, twinF p) := by
      funext s
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun p _ => exp_logTwin p
    rw [Function.comp_def, heq] at hcomp
    exact hcomp
  have hC2eq : (∏' p : ℕ, twinF p) = Real.exp (∑' p, logTwin p) := hprod.tprod_eq
  have hrange : Filter.Tendsto (fun M : ℕ => ∏ p ∈ Finset.range M, twinF p)
      Filter.atTop (nhds (∏' p : ℕ, twinF p)) := by
    rw [hC2eq]
    exact hprod.comp Filter.tendsto_finset_range
  have hge : ∀ᶠ M : ℕ in Filter.atTop, (1 / 2 : ℝ) ≤ ∏ p ∈ Finset.range M, twinF p := by
    refine (Filter.eventually_ge_atTop 2).mono fun M hM => ?_
    set F := (Finset.range M).filter (fun p => Nat.Prime p ∧ 2 < p)
    set S := F.image (fun p => p - 1)
    have hfilt : ∏ p ∈ Finset.range M, twinF p =
        ∏ p ∈ F, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun p _ => ?_
      unfold twinF
      split_ifs <;> rfl
    have hinj : Set.InjOn (fun p : ℕ => p - 1) (F : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := (Finset.mem_filter.mp ha).2.2
      have hb' := (Finset.mem_filter.mp hb).2.2
      omega
    have himg : ∏ p ∈ F, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
        ∏ k ∈ S, (1 - 1 / (k : ℝ) ^ 2) := by
      symm
      rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := by
        have := (Finset.mem_filter.mp hp).2.2
        omega
      rw [Nat.cast_sub hp1, Nat.cast_one]
    have hsub : S ⊆ Finset.Icc 2 M := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hpM, _, hp2⟩ := Finset.mem_filter.mp hp
      have hp_lt := Finset.mem_range.mp hpM
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsplit : ∏ k ∈ Finset.Icc 2 M, (1 - 1 / (k : ℝ) ^ 2) =
        (∏ k ∈ S, (1 - 1 / (k : ℝ) ^ 2)) *
        (∏ k ∈ Finset.Icc 2 M \ S, (1 - 1 / (k : ℝ) ^ 2)) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
    have hfac_bounds : ∀ k ∈ Finset.Icc 2 M, 0 ≤ 1 - 1 / (k : ℝ) ^ 2 ∧ 1 - 1 / (k : ℝ) ^ 2 ≤ 1 := by
      intro k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hsq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hpos : (0 : ℝ) < (k : ℝ) ^ 2 := by linarith
      have hinv : 1 / (k : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
      exact ⟨by linarith, by linarith [div_nonneg zero_le_one hpos.le]⟩
    have hS_nn : 0 ≤ ∏ k ∈ S, (1 - 1 / (k : ℝ) ^ 2) :=
      Finset.prod_nonneg fun k hk => (hfac_bounds k (hsub hk)).1
    have hcomp_le : ∏ k ∈ Finset.Icc 2 M \ S, (1 - 1 / (k : ℝ) ^ 2) ≤ 1 := by
      calc ∏ k ∈ Finset.Icc 2 M \ S, (1 - 1 / (k : ℝ) ^ 2)
          ≤ ∏ _k ∈ Finset.Icc 2 M \ S, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun k hk => (hfac_bounds k (Finset.mem_sdiff.mp hk).1).1)
              (fun k hk => (hfac_bounds k (Finset.mem_sdiff.mp hk).1).2)
        _ = 1 := Finset.prod_const_one
    have hIcc_le : ∏ k ∈ Finset.Icc 2 M, (1 - 1 / (k : ℝ) ^ 2) ≤
        ∏ k ∈ S, (1 - 1 / (k : ℝ) ^ 2) := by
      rw [hsplit]
      exact mul_le_of_le_one_right hS_nn hcomp_le
    have hhalf_le : (1 / 2 : ℝ) ≤ ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    rw [hfilt, himg]
    exact hhalf_le.trans ((prod_one_sub_inv_sq M hM).symm.trans_le hIcc_le)
  exact ge_of_tendsto hrange hge

theorem Sstar_ge_one (b : ℤ) :
    let C2 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    (1 : ℝ) ≤ 2 * C2 * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  dsimp only
  have hC2 := half_le_C2
  have hrho : (1 : ℝ) ≤ ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have h := KcOMS.rhoFn_ge_one (Int.natAbs b)
    unfold KcOMS.rhoFn at h
    exact h.trans_eq (Finset.prod_congr (by ext p; simp only [Finset.mem_filter]) (fun _ _ => rfl))
  nlinarith

/-! ### Part 2: Elementary arithmetic and combinatorics helpers -/

private lemma card_primeFactors_le_two_log {n : ℕ} {y : ℝ} (hy : 1 ≤ y) (hny : (n : ℝ) ≤ y) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log y := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [Nat.primeFactors_zero, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hy)
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have h2pow : 2 ^ n.primeFactors.card ≤ n := by
      calc 2 ^ n.primeFactors.card
          = ∏ _p ∈ n.primeFactors, 2 := (Finset.prod_const 2).symm
        _ ≤ ∏ p ∈ n.primeFactors, p :=
            Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ n := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n)
    have h2R : (2 : ℝ) ^ n.primeFactors.card ≤ y := le_trans (by exact_mod_cast h2pow) hny
    have hlog := Real.log_le_log (by positivity) h2R
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith

private lemma list_prod_le_pow_length {l : List ℕ} {q : ℕ} (hl : ∀ p ∈ l, p ≤ q) :
    l.prod ≤ q ^ l.length := by
  induction l with
  | nil => simp only [List.prod_nil, List.length_nil, pow_zero, le_rfl]
  | cons a t ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hl a List.mem_cons_self)
      (ih fun p hp => hl p (List.mem_cons_of_mem a hp))

private lemma le_pow_cardFactors_of_primeFactors_le {d q : ℕ} (hd : 1 ≤ d)
    (hle : ∀ p ∈ d.primeFactors, p ≤ q) :
    d ≤ q ^ (ArithmeticFunction.cardFactors d) := by
  have hd0 : d ≠ 0 := by omega
  have hprod : d.primeFactorsList.prod = d := Nat.prod_primeFactorsList hd0
  have hlen : d.primeFactorsList.length = ArithmeticFunction.cardFactors d :=
    (ArithmeticFunction.cardFactors_apply (n := d)).symm
  calc d = d.primeFactorsList.prod := hprod.symm
    _ ≤ q ^ d.primeFactorsList.length := list_prod_le_pow_length fun p hp => hle p <|
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,
          Nat.dvd_of_mem_primeFactorsList hp, hd0⟩
    _ = q ^ ArithmeticFunction.cardFactors d := by rw [hlen]

private lemma inner_q_sum_le_card (X1 : ℝ) (d : ℕ) (hd : 1 ≤ d)
    (b σ : ℤ) (r : ℕ) (P : ℕ → Prop)
    (dec : DecidablePred (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ))))) :
    (∑ q ∈ Finset.range (Nat.floor X1 + 1),
      if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
         ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
      then (1 : ℝ) else 0) ≤
    ((@Finset.filter ℕ (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))) dec
      (Finset.range (Nat.floor (X1 / (d : ℝ)) + 1))).card : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub :
      (Finset.range (Nat.floor X1 + 1)).filter
        (fun q => 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
          ArithmeticFunction.cardFactors d = r ∧ P d ∧
          Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))) ⊆
      @Finset.filter ℕ (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))) dec
        (Finset.range (Nat.floor (X1 / (d : ℝ)) + 1)) := by
    intro q hq
    obtain ⟨_, _, hqp, _, hdq, _, _, hbp⟩ := Finset.mem_filter.mp hq
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_le : (q : ℝ) ≤ X1 / (d : ℝ) := by
      rw [le_div_iff₀ hdpos, mul_comm]
      exact hdq
    have hq_fl : q ≤ Nat.floor (X1 / (d : ℝ)) := Nat.le_floor hq_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp, hbp⟩
  exact_mod_cast Finset.card_le_card hsub

private lemma partA_bound {x X1 : ℝ} {b σ : ℤ} {r : ℕ} {P : ℕ → Prop}
    (hx : 100 ≤ x) (hb0 : b ≠ 0) (hbx : (Int.natAbs b : ℝ) ≤ x)
    (hσ : σ = 1 ∨ σ = -1) :
    (∑ d ∈ (Finset.range (Nat.floor X1 + 1)).filter
        (fun d => ¬ (Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)))),
      ∑ q ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
           ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
        then (1 : ℝ) else 0) ≤
    4 * (Real.log x) ^ 2 + 6 * Real.log x + 5 := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  set N := Nat.floor X1 + 1
  set goodPair : ℕ × ℕ → Prop := fun dq =>
    1 ≤ dq.1 ∧ Nat.Prime dq.2 ∧ (∀ p ∈ dq.1.primeFactors, p ≤ dq.2) ∧
      (dq.1 : ℝ) * (dq.2 : ℝ) ≤ X1 ∧ ArithmeticFunction.cardFactors dq.1 = r ∧ P dq.1 ∧
      Nat.Prime (Int.toNat (b + σ * (dq.1 : ℤ) * (dq.2 : ℤ)))
  set A1 := ((Finset.range N) ×ˢ (Finset.range N)).filter
    (fun dq => ¬ Nat.Coprime dq.1 (Int.natAbs b) ∧ goodPair dq)
  set A2 := ((Finset.range N) ×ˢ (Finset.range N)).filter
    (fun dq => ¬ Even (b * (dq.1 : ℤ)) ∧ goodPair dq)
  have hsum_le_card :
      (∑ d ∈ (Finset.range N).filter (fun d => ¬ (Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)))),
        ∑ q ∈ Finset.range N, if goodPair (d, q) then (1 : ℝ) else 0) ≤
      (A1.card : ℝ) + (A2.card : ℝ) := by
    have hprod_sum :
        (∑ d ∈ (Finset.range N).filter (fun d => ¬ (Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)))),
          ∑ q ∈ Finset.range N, if goodPair (d, q) then (1 : ℝ) else 0) =
        ((((Finset.range N ×ˢ Finset.range N).filter
          (fun dq => ¬ (Nat.Coprime dq.1 (Int.natAbs b) ∧ Even (b * (dq.1 : ℤ))) ∧ goodPair dq)).card : ℕ) : ℝ) := by
      rw [Finset.sum_filter]
      trans (∑ d ∈ Finset.range N, ∑ q ∈ Finset.range N,
          if ¬ (Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ))) ∧ goodPair (d, q) then (1 : ℝ) else 0)
      · refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : ¬ (Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)))
        · rw [ite_eq_left hd]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [hd, not_false_eq_true, true_and]
        · rw [ite_eq_right hd]
          symm
          exact Finset.sum_eq_zero fun q _ => by simp only [hd, false_and, ↓reduceIte]
      · rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hprod_sum]
    have hsub : (Finset.range N ×ˢ Finset.range N).filter
        (fun dq => ¬ (Nat.Coprime dq.1 (Int.natAbs b) ∧ Even (b * (dq.1 : ℤ))) ∧ goodPair dq) ⊆
        A1 ∪ A2 := by
      intro dq hdq
      obtain ⟨hmem, hnot, hgood⟩ := Finset.mem_filter.mp hdq
      rw [not_and_or] at hnot
      rcases hnot with hnc | hne
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hnc, hgood⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, hne, hgood⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le A1 A2)
    exact_mod_cast hcard
  have hσ_abs : Int.natAbs σ = 1 := by
    rcases hσ with rfl | rfl <;> decide
  have hA1_card : (A1.card : ℝ) ≤ 4 * Real.log x * (Real.log x + 1) := by
    let mp : ℕ → ℕ := fun p => Int.natAbs ((p : ℤ) - b)
    have hA1_sub : A1 ⊆ (Int.natAbs b).primeFactors.biUnion
        (fun p => (mp p).primeFactors.image (fun q => (mp p / q, q))) := by
      intro dq hdq
      obtain ⟨_, hnc, hd1, hqp, _, _, _, _, hbp⟩ := Finset.mem_filter.mp hdq
      set g := Nat.gcd dq.1 (Int.natAbs b)
      have hg_ne1 : g ≠ 1 := hnc
      set p := g.minFac
      have hp_pr : Nat.Prime p := Nat.minFac_prime hg_ne1
      have hp_dvd_g : p ∣ g := Nat.minFac_dvd g
      have hp_dvd_d : p ∣ dq.1 := hp_dvd_g.trans (Nat.gcd_dvd_left _ _)
      have hp_dvd_b : p ∣ Int.natAbs b := hp_dvd_g.trans (Nat.gcd_dvd_right _ _)
      have hp_mem : p ∈ (Int.natAbs b).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_b, Int.natAbs_ne_zero.mpr hb0⟩
      have hp_dvd_int : (p : ℤ) ∣ b + σ * (dq.1 : ℤ) * (dq.2 : ℤ) := by
        have h1 : (p : ℤ) ∣ b := Int.ofNat_dvd_left.mpr hp_dvd_b
        have h2 : (p : ℤ) ∣ (dq.1 : ℤ) := Int.ofNat_dvd.mpr hp_dvd_d
        obtain ⟨t, ht⟩ := h2
        exact dvd_add h1 ⟨σ * t * (dq.2 : ℤ), by rw [ht]; ring⟩
      set n := Int.toNat (b + σ * (dq.1 : ℤ) * (dq.2 : ℤ))
      have hn_pos : 0 < b + σ * (dq.1 : ℤ) * (dq.2 : ℤ) := by
        by_contra hle
        push Not at hle
        exact hbp.ne_zero (Int.toNat_of_nonpos hle)
      have hn_eq : (n : ℤ) = b + σ * (dq.1 : ℤ) * (dq.2 : ℤ) := Int.toNat_of_nonneg hn_pos.le
      have hp_dvd_n : p ∣ n := Int.ofNat_dvd.mp (hn_eq.symm ▸ hp_dvd_int)
      have hnp : n = p := ((hbp.eq_one_or_self_of_dvd p hp_dvd_n).resolve_left hp_pr.ne_one).symm
      have hlin : σ * ((dq.1 : ℤ) * (dq.2 : ℤ)) = (p : ℤ) - b := by
        have : (p : ℤ) = b + σ * (dq.1 : ℤ) * (dq.2 : ℤ) := by rw [← hnp, hn_eq]
        linarith
      have hmul_eq : dq.1 * dq.2 = mp p := by
        have h1 := congrArg Int.natAbs hlin
        rw [Int.natAbs_mul, hσ_abs, one_mul, Int.natAbs_mul, Int.natAbs_natCast,
          Int.natAbs_natCast] at h1
        exact h1
      have hmp_ne0 : mp p ≠ 0 := by
        rw [← hmul_eq]
        exact mul_ne_zero (by omega) hqp.ne_zero
      have hq_mem : dq.2 ∈ (mp p).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hqp, ⟨dq.1, by rw [← hmul_eq, mul_comm]⟩, hmp_ne0⟩
      have hd_eq : mp p / dq.2 = dq.1 := by
        rw [← hmul_eq]
        exact Nat.mul_div_cancel dq.1 hqp.pos
      exact Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_image.mpr ⟨dq.2, hq_mem, Prod.ext hd_eq rfl⟩⟩
    have hcard_le : A1.card ≤ ∑ p ∈ (Int.natAbs b).primeFactors, (mp p).primeFactors.card := by
      refine (Finset.card_le_card hA1_sub).trans ((Finset.card_biUnion_le).trans ?_)
      exact Finset.sum_le_sum fun p _ => Finset.card_image_le
    have hcardR : (A1.card : ℝ) ≤ ∑ p ∈ (Int.natAbs b).primeFactors, ((mp p).primeFactors.card : ℝ) := by
      exact_mod_cast hcard_le
    have hterm : ∀ p ∈ (Int.natAbs b).primeFactors,
        ((mp p).primeFactors.card : ℝ) ≤ 2 * (Real.log x + 1) := by
      intro p hp
      have hp_le_b : p ≤ Int.natAbs b :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hb0) (Nat.dvd_of_mem_primeFactors hp)
      have hmp_le : (mp p : ℝ) ≤ 2 * x := by
        have h1 : mp p ≤ p + Int.natAbs b := by
          dsimp only [mp]
          have := Int.natAbs_sub_le (p : ℤ) b
          rw [Int.natAbs_natCast] at this
          exact this
        have h2 : mp p ≤ 2 * Int.natAbs b := by omega
        have h3 : (mp p : ℝ) ≤ 2 * (Int.natAbs b : ℝ) := by exact_mod_cast h2
        linarith
      have hlog2x : Real.log (2 * x) ≤ Real.log x + 1 := by
        rw [Real.log_mul (by norm_num) hxpos.ne']
        linarith [Real.log_two_lt_d9]
      exact (card_primeFactors_le_two_log (by linarith) hmp_le).trans (by linarith)
    have hsum_bd : ∑ p ∈ (Int.natAbs b).primeFactors, ((mp p).primeFactors.card : ℝ) ≤
        ((Int.natAbs b).primeFactors.card : ℝ) * (2 * (Real.log x + 1)) := by
      calc ∑ p ∈ (Int.natAbs b).primeFactors, ((mp p).primeFactors.card : ℝ)
          ≤ ∑ _p ∈ (Int.natAbs b).primeFactors, (2 * (Real.log x + 1)) := Finset.sum_le_sum hterm
        _ = ((Int.natAbs b).primeFactors.card : ℝ) * (2 * (Real.log x + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hb_pf : ((Int.natAbs b).primeFactors.card : ℝ) ≤ 2 * Real.log x :=
      card_primeFactors_le_two_log hx1 hbx
    calc (A1.card : ℝ)
        ≤ ((Int.natAbs b).primeFactors.card : ℝ) * (2 * (Real.log x + 1)) := hcardR.trans hsum_bd
      _ ≤ (2 * Real.log x) * (2 * (Real.log x + 1)) :=
          mul_le_mul_of_nonneg_right hb_pf (by linarith)
      _ = 4 * Real.log x * (Real.log x + 1) := by ring
  have hA2_card : (A2.card : ℝ) ≤ 2 * Real.log x + 5 := by
    let m2 : ℕ := Int.natAbs ((2 : ℤ) - b)
    have hA2_sub : A2 ⊆ insert (1, 2) (m2.primeFactors.image (fun q => (m2 / q, q))) := by
      intro dq hdq
      obtain ⟨_, hne, hd1, hqp, hpf_le, _, _, _, hbp⟩ := Finset.mem_filter.mp hdq
      have hb_not_even : ¬ Even b := fun hb_ev => hne (hb_ev.mul_right (dq.1 : ℤ))
      have hd_not_even : ¬ Even (dq.1 : ℤ) := fun hd_ev => hne (hd_ev.mul_left b)
      have hd_not_even_nat : ¬ Even dq.1 := fun ⟨k, hk⟩ => hd_not_even ⟨(k : ℤ), by omega⟩
      by_cases hq2 : dq.2 = 2
      · have hd_eq1 : dq.1 = 1 := by
          by_contra hd_ne1
          set p := dq.1.minFac
          have hp_pr : Nat.Prime p := Nat.minFac_prime hd_ne1
          have hp_mem : p ∈ dq.1.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp_pr, Nat.minFac_dvd dq.1, by omega⟩
          have hp_le2 : p ≤ 2 := hq2 ▸ hpf_le p hp_mem
          have hp2 : p = 2 := by have := hp_pr.two_le; omega
          have h2_dvd : 2 ∣ dq.1 := hp2 ▸ Nat.minFac_dvd dq.1
          exact hd_not_even_nat (even_iff_two_dvd.mpr h2_dvd)
        have hdq_eq : dq = (1, 2) := Prod.ext hd_eq1 hq2
        rw [hdq_eq]
        exact Finset.mem_insert_self _ _
      · have hq_odd : Odd dq.2 := hqp.odd_of_ne_two hq2
        have hq_not_even : ¬ Even (dq.2 : ℤ) := by
          intro ⟨k, hk⟩
          obtain ⟨m, hm⟩ := hq_odd
          omega
        have hσ_not_even : ¬ Even σ := by
          rcases hσ with rfl | rfl
          · intro ⟨k, hk⟩; omega
          · intro ⟨k, hk⟩; omega
        have hprod_not_even : ¬ Even (σ * (dq.1 : ℤ) * (dq.2 : ℤ)) := by
          intro h_ev
          rw [Int.even_mul, Int.even_mul] at h_ev
          tauto
        have hsum_even : Even (b + σ * (dq.1 : ℤ) * (dq.2 : ℤ)) := by
          obtain ⟨k1, hk1⟩ := Int.not_even_iff_odd.mp hb_not_even
          obtain ⟨k2, hk2⟩ := Int.not_even_iff_odd.mp hprod_not_even
          exact ⟨k1 + k2 + 1, by omega⟩
        set n := Int.toNat (b + σ * (dq.1 : ℤ) * (dq.2 : ℤ))
        have hn_pos : 0 < b + σ * (dq.1 : ℤ) * (dq.2 : ℤ) := by
          by_contra hle
          push Not at hle
          exact hbp.ne_zero (Int.toNat_of_nonpos hle)
        have hn_eq : (n : ℤ) = b + σ * (dq.1 : ℤ) * (dq.2 : ℤ) := Int.toNat_of_nonneg hn_pos.le
        have h2_dvd_n : 2 ∣ n := by
          obtain ⟨t, ht⟩ := hsum_even
          have h2z : (2 : ℤ) ∣ (n : ℤ) := ⟨t, by omega⟩
          exact Int.ofNat_dvd.mp h2z
        have hn2 : n = 2 := ((hbp.eq_one_or_self_of_dvd 2 h2_dvd_n).resolve_left (by decide)).symm
        have hlin : σ * ((dq.1 : ℤ) * (dq.2 : ℤ)) = (2 : ℤ) - b := by
          have h2eq : (n : ℤ) = 2 := by exact_mod_cast hn2
          linarith
        have hmul_eq : dq.1 * dq.2 = m2 := by
          have h1 := congrArg Int.natAbs hlin
          rw [Int.natAbs_mul, hσ_abs, one_mul, Int.natAbs_mul, Int.natAbs_natCast,
            Int.natAbs_natCast] at h1
          exact h1
        have hm2_ne0 : m2 ≠ 0 := by
          rw [← hmul_eq]
          exact mul_ne_zero (by omega) hqp.ne_zero
        have hq_mem : dq.2 ∈ m2.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqp, ⟨dq.1, by rw [← hmul_eq, mul_comm]⟩, hm2_ne0⟩
        have hd_eq : m2 / dq.2 = dq.1 := by
          rw [← hmul_eq]
          exact Nat.mul_div_cancel dq.1 hqp.pos
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨dq.2, hq_mem, Prod.ext hd_eq rfl⟩)
    have hcard_le : A2.card ≤ 1 + m2.primeFactors.card := by
      calc A2.card ≤ (insert (1, 2) (m2.primeFactors.image (fun q => (m2 / q, q)))).card :=
            Finset.card_le_card hA2_sub
        _ ≤ (m2.primeFactors.image (fun q => (m2 / q, q))).card + 1 := Finset.card_insert_le _ _
        _ ≤ m2.primeFactors.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = 1 + m2.primeFactors.card := Nat.add_comm _ _
    have hm2_le : (m2 : ℝ) ≤ 3 * x := by
      have h1 : m2 ≤ 2 + Int.natAbs b := Int.natAbs_sub_le (2 : ℤ) b
      have h2 : (m2 : ℝ) ≤ 2 + (Int.natAbs b : ℝ) := by exact_mod_cast h1
      linarith
    have hlog3x : Real.log (3 * x) ≤ Real.log x + 2 := by
      rw [Real.log_mul (by norm_num) hxpos.ne']
      have hlog3 : Real.log 3 ≤ 2 := by
        calc Real.log 3 ≤ Real.log ((2 : ℝ) ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
          _ = 2 * Real.log 2 := by rw [Real.log_pow]; ring
          _ ≤ 2 := by linarith [Real.log_two_lt_d9]
      linarith
    have hpf : (m2.primeFactors.card : ℝ) ≤ 2 * (Real.log x + 2) :=
      (card_primeFactors_le_two_log (by linarith) hm2_le).trans (by linarith)
    have hcardR : (A2.card : ℝ) ≤ 1 + (m2.primeFactors.card : ℝ) := by exact_mod_cast hcard_le
    linarith
  linarith

/-! ### Part 3: Separated bounds for Parts A, B, and C -/

private lemma partA_le_eps_H {x X1 L L2 Sstar η ε M_A : ℝ} {b σ : ℤ} {r varpi r' : ℕ}
    {P : ℕ → Prop}
    (hx100 : 100 ≤ x) (hL_eq : L = Real.log x) (hL100 : 100 ≤ L) (hL2_ge1 : 1 ≤ L2)
    (hη0 : 0 < η) (hε : 0 < ε) (hSstar : 1 ≤ Sstar)
    (hX1_lo : η * x ≤ X1) (hb0 : b ≠ 0) (hbx : (Int.natAbs b : ℝ) ≤ x)
    (hσ : σ = 1 ∨ σ = -1) (hvarpi : varpi ≤ 1)
    (hMA_eq : M_A = (360 * (Nat.factorial r' : ℝ) / (ε * η)) * 160000)
    (hx_partA : (max M_A 1) ^ (2 : ℕ) ≤ x) :
    (∑ d ∈ (Finset.range (Nat.floor X1 + 1)).filter
        (fun d => ¬ (Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)))),
      ∑ q ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
           ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
        then (1 : ℝ) else 0) ≤
    (ε / 12) * ((1 / (2 : ℝ) ^ varpi) * Sstar * X1 * L2 ^ r' / ((Nat.factorial r' : ℝ) * L ^ 2)) := by
  have hxpos : (0 : ℝ) < x := by linarith only [hx100]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx100]
  have hLpos : (0 : ℝ) < L := by linarith only [hL100]
  have hfac_pos : (0 : ℝ) < (Nat.factorial r' : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r')
  have hA1 : (∑ d ∈ (Finset.range (Nat.floor X1 + 1)).filter
        (fun d => ¬ (Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)))),
      ∑ q ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
           ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
        then (1 : ℝ) else 0) ≤ 4 * L ^ 2 + 6 * L + 5 := by
    rw [hL_eq]
    exact partA_bound hx100 hb0 hbx hσ
  have hA2 : 4 * L ^ 2 + 6 * L + 5 ≤ 15 * L ^ 2 := by nlinarith only [hL100]
  have hL_rpow : L ≤ 20 * x ^ (1 / 20 : ℝ) := by
    have := KcOMS.log_le_twenty_rpow x hxpos
    rw [hL_eq]; linarith only [this]
  have hL4 : L ^ 4 ≤ 160000 * x ^ (1 / 5 : ℝ) := by
    have h1 := pow_le_pow_left₀ hLpos.le hL_rpow 4
    have h2 : (20 * x ^ (1 / 20 : ℝ)) ^ 4 = 160000 * x ^ (1 / 5 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 20 : ℝ)) 4, ← Real.rpow_mul hxpos.le]
      norm_num
    linarith only [h1, h2]
  have hMA_le : M_A ≤ x ^ (4 / 5 : ℝ) := by
    have h1 : max M_A 1 ≤ x ^ (1 / 2 : ℝ) := by
      have hpos_m : 0 ≤ max M_A 1 := by positivity
      calc max M_A 1 = ((max M_A 1) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_m]; norm_num
        _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hx_partA (by norm_num)
    have h2 : x ^ (1 / 2 : ℝ) ≤ x ^ (4 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    exact (le_max_left M_A 1).trans (h1.trans h2)
  have h15L4 : 15 * L ^ 4 ≤ (ε / 12) * (1 / 2) * (η * x) / (Nat.factorial r' : ℝ) := by
    have hcoef : (ε * η / (24 * (Nat.factorial r' : ℝ))) * M_A = 15 * 160000 := by
      rw [hMA_eq]
      field_simp [hε.ne', hη0.ne', hfac_pos.ne']
      ring
    have hmul : 15 * (160000 * x ^ (1 / 5 : ℝ)) =
        (ε * η / (24 * (Nat.factorial r' : ℝ))) * (M_A * x ^ (1 / 5 : ℝ)) := by
      calc 15 * (160000 * x ^ (1 / 5 : ℝ))
          = (15 * 160000) * x ^ (1 / 5 : ℝ) := by ring
        _ = ((ε * η / (24 * (Nat.factorial r' : ℝ))) * M_A) * x ^ (1 / 5 : ℝ) := by rw [hcoef]
        _ = (ε * η / (24 * (Nat.factorial r' : ℝ))) * (M_A * x ^ (1 / 5 : ℝ)) := by ring
    have hpow_mul : M_A * x ^ (1 / 5 : ℝ) ≤ x := by
      calc M_A * x ^ (1 / 5 : ℝ)
          ≤ x ^ (4 / 5 : ℝ) * x ^ (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right hMA_le (Real.rpow_nonneg hxpos.le _)
        _ = x ^ ((4 / 5 : ℝ) + 1 / 5) := (Real.rpow_add hxpos _ _).symm
        _ = x := by norm_num
    have hstep : (ε * η / (24 * (Nat.factorial r' : ℝ))) * (M_A * x ^ (1 / 5 : ℝ)) ≤
        (ε / 12) * (1 / 2) * (η * x) / (Nat.factorial r' : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hpow_mul
        (show 0 ≤ ε * η / (24 * (Nat.factorial r' : ℝ)) by positivity)
      have heq : ε * η / (24 * (Nat.factorial r' : ℝ)) * x =
          (ε / 12) * (1 / 2) * (η * x) / (Nat.factorial r' : ℝ) := by ring
      linarith only [h1, heq]
    linarith only [hL4, hmul, hstep]
  have h15L2 : 15 * L ^ 2 ≤ (ε / 12) * (1 / 2) * (η * x) / ((Nat.factorial r' : ℝ) * L ^ 2) := by
    rw [le_div_iff₀ (by positivity : 0 < (Nat.factorial r' : ℝ) * L ^ 2)]
    have h2 := (le_div_iff₀ hfac_pos).mp h15L4
    have heq : 15 * L ^ 2 * ((Nat.factorial r' : ℝ) * L ^ 2) = 15 * L ^ 4 * (Nat.factorial r' : ℝ) := by ring
    linarith only [h2, heq]
  have hH_lo : (1 / 2 : ℝ) * (η * x) / ((Nat.factorial r' : ℝ) * L ^ 2) ≤
      (1 / (2 : ℝ) ^ varpi) * Sstar * X1 * L2 ^ r' / ((Nat.factorial r' : ℝ) * L ^ 2) := by
    have h2v : (1 / 2 : ℝ) ≤ 1 / (2 : ℝ) ^ varpi := by
      have hpow : (2 : ℝ) ^ varpi ≤ 2 := by
        calc (2 : ℝ) ^ varpi ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hvarpi
          _ = 2 := pow_one 2
      exact one_div_le_one_div_of_le (by positivity) hpow
    have hL2pow : (1 : ℝ) ≤ L2 ^ r' := one_le_pow₀ hL2_ge1
    have h1 : (1 / 2 : ℝ) * 1 ≤ (1 / (2 : ℝ) ^ varpi) * Sstar :=
      mul_le_mul h2v hSstar zero_le_one (by positivity)
    have hX1_pos : (0 : ℝ) < X1 := lt_of_lt_of_le (mul_pos hη0 hxpos) hX1_lo
    have hSstar_pos : (0 : ℝ) < Sstar := by linarith only [hSstar]
    have h2 : (1 / 2 : ℝ) * (η * x) ≤ (1 / (2 : ℝ) ^ varpi) * Sstar * X1 := by
      have := mul_le_mul h1 hX1_lo (by positivity) (by positivity)
      linarith only [this]
    have hnum : (1 / 2 : ℝ) * (η * x) ≤ (1 / (2 : ℝ) ^ varpi) * Sstar * X1 * L2 ^ r' :=
      h2.trans (le_mul_of_one_le_right (by positivity) hL2pow)
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have h15_H : 15 * L ^ 2 ≤ (ε / 12) *
      ((1 / (2 : ℝ) ^ varpi) * Sstar * X1 * L2 ^ r' / ((Nat.factorial r' : ℝ) * L ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hH_lo (show 0 ≤ ε / 12 by positivity)
    have heq : (ε / 12) * ((1 / 2 : ℝ) * (η * x) / ((Nat.factorial r' : ℝ) * L ^ 2)) =
        (ε / 12) * (1 / 2) * (η * x) / ((Nat.factorial r' : ℝ) * L ^ 2) := by ring
    linarith only [h15L2, this, heq]
  linarith only [hA1, hA2, h15_H]

private lemma partB_bound {x X1 L Sstar η ε σ1 X0_B A_B : ℝ} {b σ : ℤ} {r : ℕ} {P : ℕ → Prop}
    (hx100 : 100 ≤ x) (hL_eq : L = Real.log x) (hLpos : 0 < L)
    (hη0 : 0 < η) (hε : 0 < ε) (hσ1_pos : 0 < σ1) (hσ1_le : σ1 ≤ 1 / 10)
    (hσ1_eps : σ1 ≤ ε / (100 * (4 + ε)))
    (hSstar_pos : 0 < Sstar) (hX1_lo : η * x ≤ X1)
    (hX0B_le : X0_B ≤ A_B) (hAB_pos : 0 < A_B)
    (hx_sieveB : (A_B / η) ^ (2 : ℕ) ≤ x)
    (hlogη_bd : 2 * (|Real.log η| + 1) ≤ σ1 * L)
    (hSieveB : ∀ X : ℝ, X0_B ≤ X → ∀ (e : ℕ), 1 ≤ e → Nat.Coprime e (Int.natAbs b) →
      Even (b * (e : ℤ)) →
      ((@Finset.filter ℕ (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (e : ℤ) * (q : ℤ))))
        (fun _ => Classical.propDecidable _) (Finset.range (Nat.floor X + 1))).card : ℝ) ≤
      (4 + ε / 16) * Sstar * KcOMS.rhoFn e * X / (Real.log X) ^ 2) :
    (∑ d ∈ ((Finset.range (Nat.floor X1 + 1)).filter
          (fun d : ℕ => Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)))).filter
          (fun d : ℕ => (d : ℝ) ≤ x ^ σ1),
      ∑ q ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
           ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
        then (1 : ℝ) else 0) ≤
    (4 + ε / 4) * Sstar * X1 / L ^ 2 *
      KcOMS.MrDef r b ((Finset.range (Nat.floor x + 1)).filter P) := by
  have hxpos : (0 : ℝ) < x := by linarith only [hx100]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx100]
  have hX1_pos : (0 : ℝ) < X1 := lt_of_lt_of_le (mul_pos hη0 hxpos) hX1_lo
  have hconst_le : (4 + ε / 16) / (1 - 2 * σ1) ^ 2 ≤ 4 + ε / 4 := by
    have h1m : (0 : ℝ) < 1 - 2 * σ1 := by linarith only [hσ1_le]
    rw [div_le_iff₀ (sq_pos_of_pos h1m)]
    have hsq : 1 - 4 * σ1 ≤ (1 - 2 * σ1) ^ 2 := by nlinarith only [hσ1_pos]
    have h1 : 4 * (4 + ε / 4) * σ1 ≤ (3 / 16 : ℝ) * ε := by
      have h4e_pos : 0 < 4 + ε := by linarith only [hε]
      have ha : 4 * (4 + ε / 4) ≤ 4 * (4 + ε) := by linarith only [hε]
      calc 4 * (4 + ε / 4) * σ1
          ≤ 4 * (4 + ε) * (ε / (100 * (4 + ε))) :=
            mul_le_mul ha hσ1_eps hσ1_pos.le (by positivity)
        _ = (4 / 100 : ℝ) * ε := by field_simp [h4e_pos.ne']
        _ ≤ (3 / 16 : ℝ) * ε := by linarith only [hε]
    nlinarith only [hsq, h1, hε]
  set D_B := ((Finset.range (Nat.floor X1 + 1)).filter
    (fun d : ℕ => Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)))).filter
    (fun d : ℕ => (d : ℝ) ≤ x ^ σ1)
  have hB_term : ∀ d ∈ D_B,
      (∑ q ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
           ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
        then (1 : ℝ) else 0) ≤
      (4 + ε / 4) * Sstar * X1 / L ^ 2 *
        (if ArithmeticFunction.cardFactors d = r ∧ P d then KcOMS.rfunDef b d / (d : ℝ) else 0) := by
    intro d hd
    obtain ⟨hd_good, hd_le⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hd_cop, hd_ev⟩ := Finset.mem_filter.mp hd_good
    by_cases hcond : 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r ∧ P d
    · obtain ⟨hd1, hd_cf, hdP⟩ := hcond
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hXd_ge_AB : A_B ≤ X1 / (d : ℝ) := by
        have h1 : A_B / η ≤ x ^ (1 / 2 : ℝ) := by
          have hnn : 0 ≤ A_B / η := by positivity
          calc A_B / η = ((A_B / η) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
            _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hx_sieveB (by norm_num)
        have h2 : x ^ (1 / 2 : ℝ) ≤ x ^ (1 - σ1) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hσ1_le])
        have h3 : A_B ≤ η * x ^ (1 - σ1) := by
          have := (div_le_iff₀ hη0).mp (h1.trans h2)
          linarith only [this]
        have h4 : η * x ^ (1 - σ1) ≤ X1 / (d : ℝ) := by
          rw [le_div_iff₀ hdpos]
          calc η * x ^ (1 - σ1) * (d : ℝ)
              ≤ η * x ^ (1 - σ1) * x ^ σ1 :=
                mul_le_mul_of_nonneg_left hd_le (by positivity)
            _ = η * (x ^ (1 - σ1) * x ^ σ1) := by ring
            _ = η * x := by rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
            _ ≤ X1 := hX1_lo
        exact h3.trans h4
      have hlog_Xd : (1 - 2 * σ1) * L ≤ Real.log (X1 / (d : ℝ)) := by
        have hlog_X1 : Real.log η + L ≤ Real.log X1 := by
          rw [hL_eq, ← Real.log_mul hη0.ne' hxpos.ne']
          exact Real.log_le_log (mul_pos hη0 hxpos) hX1_lo
        have hlog_d : Real.log (d : ℝ) ≤ σ1 * L := by
          calc Real.log (d : ℝ) ≤ Real.log (x ^ σ1) := Real.log_le_log hdpos hd_le
            _ = σ1 * L := by rw [hL_eq]; exact Real.log_rpow hxpos σ1
        rw [Real.log_div hX1_pos.ne' hdpos.ne']
        have habs := (abs_le.mp (le_refl |Real.log η|)).1
        have hσL_pos : (0 : ℝ) < σ1 * L := mul_pos hσ1_pos hLpos
        linarith only [hlog_X1, hlog_d, hlogη_bd, habs, hσL_pos]
      have h1mL_pos : (0 : ℝ) < (1 - 2 * σ1) * L := mul_pos (by linarith only [hσ1_le]) hLpos
      have hsieve := hSieveB (X1 / (d : ℝ)) (hX0B_le.trans hXd_ge_AB) d hd1 hd_cop hd_ev
      have hf_le := inner_q_sum_le_card X1 d hd1 b σ r P (fun _ => Classical.propDecidable _)
      have hstep := hf_le.trans hsieve
      have hlog_sq : ((1 - 2 * σ1) * L) ^ 2 ≤ (Real.log (X1 / (d : ℝ))) ^ 2 :=
        pow_le_pow_left₀ h1mL_pos.le hlog_Xd 2
      have hrho_pos : 0 < KcOMS.rhoFn d := lt_of_lt_of_le zero_lt_one (KcOMS.rhoFn_ge_one d)
      have hdiv_le : (4 + ε / 16) * Sstar * KcOMS.rhoFn d * (X1 / (d : ℝ)) /
          (Real.log (X1 / (d : ℝ))) ^ 2 ≤
          (4 + ε / 16) * Sstar * KcOMS.rhoFn d * (X1 / (d : ℝ)) / ((1 - 2 * σ1) * L) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1mL_pos) hlog_sq
      have hrfun : KcOMS.rfunDef b d = KcOMS.rhoFn d := by
        unfold KcOMS.rfunDef; exact ite_eq_left ⟨hd_cop, hd_ev⟩
      rw [ite_eq_left ⟨hd_cf, hdP⟩, hrfun]
      have hrew : (4 + ε / 16) * Sstar * KcOMS.rhoFn d * (X1 / (d : ℝ)) / ((1 - 2 * σ1) * L) ^ 2 =
          ((4 + ε / 16) / (1 - 2 * σ1) ^ 2) * (Sstar * X1 / L ^ 2 * (KcOMS.rhoFn d / (d : ℝ))) := by
        have h1m_ne : 1 - 2 * σ1 ≠ 0 := by linarith only [hσ1_le]
        field_simp [h1m_ne, hLpos.ne', hdpos.ne']
      have hfinal : ((4 + ε / 16) / (1 - 2 * σ1) ^ 2) *
          (Sstar * X1 / L ^ 2 * (KcOMS.rhoFn d / (d : ℝ))) ≤
          (4 + ε / 4) * (Sstar * X1 / L ^ 2 * (KcOMS.rhoFn d / (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hconst_le (by positivity)
      have hrew2 : (4 + ε / 4) * (Sstar * X1 / L ^ 2 * (KcOMS.rhoFn d / (d : ℝ))) =
          (4 + ε / 4) * Sstar * X1 / L ^ 2 * (KcOMS.rhoFn d / (d : ℝ)) := by ring
      linarith only [hstep, hdiv_le, hrew, hfinal, hrew2]
    · have hf0 : (∑ q ∈ Finset.range (Nat.floor X1 + 1),
          if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
             ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
          then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [ite_eq_right]
        intro hq
        exact hcond ⟨hq.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1⟩
      rw [hf0]
      split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (KcOMS.rfunDef_nonneg b d) (Nat.cast_nonneg d))
      · rw [mul_zero]
  have hB_sum := Finset.sum_le_sum hB_term
  rw [← Finset.mul_sum] at hB_sum
  have hsub_sum : ∑ d ∈ D_B, (if ArithmeticFunction.cardFactors d = r ∧ P d
        then KcOMS.rfunDef b d / (d : ℝ) else 0) ≤
      KcOMS.MrDef r b ((Finset.range (Nat.floor x + 1)).filter P) := by
    rw [← Finset.sum_filter]
    unfold KcOMS.MrDef
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ =>
      div_nonneg (KcOMS.rfunDef_nonneg b d) (Nat.cast_nonneg d))
    intro d hd
    obtain ⟨hdB, hd_cf, hdP⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hd_le⟩ := Finset.mem_filter.mp hdB
    have hxs_le : x ^ σ1 ≤ x := by
      calc x ^ σ1 ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hσ1_le])
        _ = x := Real.rpow_one x
    have hd_le_x : d ≤ Nat.floor x := Nat.le_floor (hd_le.trans hxs_le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdP⟩, hd_cf⟩
  exact hB_sum.trans (mul_le_mul_of_nonneg_left hsub_sum (by positivity))

private lemma partC_bound {x X1 L L2 Sstar η ε σ1 σ0 X0_C A_C Km : ℝ} {b σ : ℤ} {r varpi r' : ℕ}
    {P : ℕ → Prop}
    (hx100 : 100 ≤ x) (hL_eq : L = Real.log x) (hL2_eq : L2 = Real.log L)
    (hL100 : 100 ≤ L) (hL2_100 : 100 ≤ L2)
    (hη0 : 0 < η) (hε : 0 < ε) (hσ1_pos : 0 < σ1) (hσ1_le : σ1 ≤ 1 / 10)
    (hσ0_eq : σ0 = σ1 / 2)
    (hSstar_pos : 0 < Sstar) (hX1_lo : η * x ≤ X1) (hX1_hi : X1 ≤ 3 * x)
    (hb0 : b ≠ 0) (hbx : (Int.natAbs b : ℝ) ≤ x)
    (hvarpi_eq : varpi = KcOMS.varpiDef b) (hr'_eq : r' = r - varpi) (hvr : varpi ≤ r)
    (hKm_eq : Km = KcOMS.KConst r σ0 1) (hx_X0m : KcOMS.X0Const r σ0 1 ≤ x)
    (hX0C_le : X0_C ≤ A_C) (hAC_pos : 0 < A_C)
    (hx_sieveC : A_C ^ (r + 1) / η ≤ x)
    (hx_two : (2 : ℝ) ^ (1 / σ1) ≤ x)
    (hlogη_bd : 2 * (|Real.log η| + 1) ≤ σ1 * L)
    (hL2_big : 240 * ((r + 1 : ℕ) : ℝ) ^ 2 * Km * (2 : ℝ) ^ r * (Nat.factorial r' : ℝ) / ε ≤ L2)
    (hSieveC : ∀ X : ℝ, X0_C ≤ X → ∀ (e : ℕ), 1 ≤ e → Nat.Coprime e (Int.natAbs b) →
      Even (b * (e : ℤ)) →
      ((@Finset.filter ℕ (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (e : ℤ) * (q : ℤ))))
        (fun _ => Classical.propDecidable _) (Finset.range (Nat.floor X + 1))).card : ℝ) ≤
      5 * Sstar * KcOMS.rhoFn e * X / (Real.log X) ^ 2) :
    (∑ d ∈ ((Finset.range (Nat.floor X1 + 1)).filter
          (fun d : ℕ => Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)))).filter
          (fun d : ℕ => ¬ (d : ℝ) ≤ x ^ σ1),
      ∑ q ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
           ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
        then (1 : ℝ) else 0) ≤
    (ε / 12) * ((1 / (2 : ℝ) ^ varpi) * Sstar * X1 * L2 ^ r' / ((Nat.factorial r' : ℝ) * L ^ 2)) := by
  have hxpos : (0 : ℝ) < x := by linarith only [hx100]
  have hLpos : (0 : ℝ) < L := by linarith only [hL100]
  have hL2_pos : (0 : ℝ) < L2 := by linarith only [hL2_100]
  have hX1_pos : (0 : ℝ) < X1 := lt_of_lt_of_le (mul_pos hη0 hxpos) hX1_lo
  have hσ0_pos : 0 < σ0 := by rw [hσ0_eq]; positivity
  have hσ0_le : σ0 ≤ 1 / 5 := by rw [hσ0_eq]; linarith only [hσ1_le]
  have hKm_pos : 0 < Km := by rw [hKm_eq]; exact KcOMS.KConst_pos r hσ0_pos hσ0_le le_rfl
  set D_C := ((Finset.range (Nat.floor X1 + 1)).filter
    (fun d : ℕ => Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)))).filter
    (fun d : ℕ => ¬ (d : ℝ) ≤ x ^ σ1)
  by_cases hr'0 : r' = 0
  · have hC0 : (∑ d ∈ D_C, ∑ q ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
           ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
        then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      obtain ⟨hd_good, hd_gt⟩ := Finset.mem_filter.mp hd
      obtain ⟨_, _, hd_ev⟩ := Finset.mem_filter.mp hd_good
      push Not at hd_gt
      have h2_le_xs : (2 : ℝ) ≤ x ^ σ1 := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / σ1)) ^ σ1 := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hσ1_pos.ne', Real.rpow_one]
          _ ≤ x ^ σ1 := Real.rpow_le_rpow (by positivity) hx_two hσ1_pos.le
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [ite_eq_right]
      intro hq
      obtain ⟨hd1, _, _, _, hd_cf, _, _⟩ := hq
      have hd_le2 : (d : ℝ) ≤ 2 := by
        by_cases hbe : Even b
        · have hv0 : varpi = 0 := by rw [hvarpi_eq]; unfold KcOMS.varpiDef; exact ite_eq_left hbe
          have hr0 : r = 0 := by omega
          have hd_eq1 : d = 1 := by
            by_contra hne1
            have hpf_ne : d.primeFactorsList ≠ [] := by
              intro hnil
              have := Nat.prod_primeFactorsList (by omega : d ≠ 0)
              rw [hnil, List.prod_nil] at this
              exact hne1 this.symm
            have hlen_pos : 0 < d.primeFactorsList.length := List.length_pos_iff.mpr hpf_ne
            rw [ArithmeticFunction.cardFactors_apply] at hd_cf
            omega
          rw [hd_eq1, Nat.cast_one]; norm_num
        · have hv1 : varpi = 1 := by rw [hvarpi_eq]; unfold KcOMS.varpiDef; exact ite_eq_right hbe
          have hr1 : r = 1 := by omega
          have h2d : 2 ∣ d := by
            obtain ⟨t, ht⟩ := hd_ev
            have h2bd : (2 : ℤ) ∣ b * (d : ℤ) := ⟨t, by omega⟩
            have h2b : ¬ (2 : ℤ) ∣ b := fun ⟨u, hu⟩ => hbe ⟨u, by omega⟩
            exact Int.ofNat_dvd.mp ((Int.prime_two.dvd_or_dvd h2bd).resolve_left h2b)
          have hd_pr : Nat.Prime d := by
            rw [ArithmeticFunction.cardFactors_apply] at hd_cf
            have hlen1 : d.primeFactorsList.length = 1 := by omega
            obtain ⟨p, hp_eq⟩ := List.length_eq_one_iff.mp hlen1
            have hp_pr : Nat.Prime p :=
              Nat.prime_of_mem_primeFactorsList (hp_eq.symm ▸ List.mem_singleton_self p)
            have hd_eqp : d = p := by
              have := Nat.prod_primeFactorsList (by omega : d ≠ 0)
              rw [hp_eq, List.prod_singleton] at this
              exact this.symm
            exact hd_eqp ▸ hp_pr
          have hd2 : d = 2 := ((hd_pr.eq_one_or_self_of_dvd 2 h2d).resolve_left (by decide)).symm
          rw [hd2, Nat.cast_ofNat]
      linarith only [hd_gt, h2_le_xs, hd_le2]
    rw [hC0]
    positivity
  · have hr'1 : 1 ≤ r' := by omega
    have hC_term : ∀ d ∈ D_C,
        (∑ q ∈ Finset.range (Nat.floor X1 + 1),
          if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
             ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
          then (1 : ℝ) else 0) ≤
        20 * ((r + 1 : ℕ) : ℝ) ^ 2 * Sstar * X1 / L ^ 2 *
          (if ArithmeticFunction.cardFactors d = r then KcOMS.rfunDef b d / (d : ℝ) else 0) := by
      intro d hd
      obtain ⟨hd_good, _⟩ := Finset.mem_filter.mp hd
      obtain ⟨_, hd_cop, hd_ev⟩ := Finset.mem_filter.mp hd_good
      by_cases hne : ∃ q ∈ Finset.range (Nat.floor X1 + 1),
          1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
          ArithmeticFunction.cardFactors d = r ∧ P d ∧
          Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
      · obtain ⟨q0, _, hd1, _, hpf_le, hdq0, hd_cf, _, _⟩ := hne
        have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hd_le_qr : (d : ℝ) ≤ (q0 : ℝ) ^ r := by
          have := le_pow_cardFactors_of_primeFactors_le hd1 hpf_le
          rw [hd_cf] at this
          exact_mod_cast this
        have hdr1_le : (d : ℝ) ^ (r + 1) ≤ X1 ^ r := by
          calc (d : ℝ) ^ (r + 1) = (d : ℝ) ^ r * (d : ℝ) := pow_succ (d : ℝ) r
            _ ≤ (d : ℝ) ^ r * (q0 : ℝ) ^ r := mul_le_mul_of_nonneg_left hd_le_qr (by positivity)
            _ = ((d : ℝ) * (q0 : ℝ)) ^ r := (mul_pow (d : ℝ) (q0 : ℝ) r).symm
            _ ≤ X1 ^ r := pow_le_pow_left₀ (by positivity) hdq0 r
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
        have hXd_rpow : X1 ^ (1 / ((r + 1 : ℕ) : ℝ)) ≤ X1 / (d : ℝ) := by
          have hpow : X1 ≤ (X1 / (d : ℝ)) ^ (r + 1) := by
            rw [div_pow, le_div_iff₀ (pow_pos hdpos (r + 1))]
            calc X1 * (d : ℝ) ^ (r + 1) ≤ X1 * X1 ^ r :=
                  mul_le_mul_of_nonneg_left hdr1_le hX1_pos.le
              _ = X1 ^ (r + 1) := (pow_succ' X1 r).symm
          calc X1 ^ (1 / ((r + 1 : ℕ) : ℝ))
              ≤ ((X1 / (d : ℝ)) ^ (r + 1)) ^ (1 / ((r + 1 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow hX1_pos.le hpow (by positivity)
            _ = X1 / (d : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hX1_pos.le hdpos.le),
                  mul_one_div_cancel hr1_pos.ne', Real.rpow_one]
        have hXd_ge_AC : A_C ≤ X1 / (d : ℝ) := by
          have hAC_pow : A_C ^ (r + 1) ≤ X1 :=
            ((div_le_iff₀ hη0).mp hx_sieveC).trans (by rw [mul_comm]; exact hX1_lo)
          calc A_C = (A_C ^ (r + 1)) ^ (1 / ((r + 1 : ℕ) : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hAC_pos.le,
                  mul_one_div_cancel hr1_pos.ne', Real.rpow_one]
            _ ≤ X1 ^ (1 / ((r + 1 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hAC_pow (by positivity)
            _ ≤ X1 / (d : ℝ) := hXd_rpow
        have hlog_Xd : (1 / (2 * ((r + 1 : ℕ) : ℝ))) * L ≤ Real.log (X1 / (d : ℝ)) := by
          have hlog_X1 : (1 / 2 : ℝ) * L ≤ Real.log X1 := by
            have h1 : Real.log η + L ≤ Real.log X1 := by
              rw [hL_eq, ← Real.log_mul hη0.ne' hxpos.ne']
              exact Real.log_le_log (mul_pos hη0 hxpos) hX1_lo
            have habs := (abs_le.mp (le_refl |Real.log η|)).1
            have h2 : |Real.log η| ≤ (1 / 2 : ℝ) * L := by nlinarith only [hlogη_bd, hσ1_le, hLpos]
            linarith only [h1, habs, h2]
          calc (1 / (2 * ((r + 1 : ℕ) : ℝ))) * L
              = (1 / ((r + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) * L) := by ring
            _ ≤ (1 / ((r + 1 : ℕ) : ℝ)) * Real.log X1 :=
                mul_le_mul_of_nonneg_left hlog_X1 (by positivity)
            _ = Real.log (X1 ^ (1 / ((r + 1 : ℕ) : ℝ))) := (Real.log_rpow hX1_pos _).symm
            _ ≤ Real.log (X1 / (d : ℝ)) := Real.log_le_log (by positivity) hXd_rpow
        have hlo_pos : (0 : ℝ) < (1 / (2 * ((r + 1 : ℕ) : ℝ))) * L := by positivity
        have hsieve := hSieveC (X1 / (d : ℝ)) (hX0C_le.trans hXd_ge_AC) d hd1 hd_cop hd_ev
        have hf_le := inner_q_sum_le_card X1 d hd1 b σ r P (fun _ => Classical.propDecidable _)
        have hstep := hf_le.trans hsieve
        have hlog_sq : ((1 / (2 * ((r + 1 : ℕ) : ℝ))) * L) ^ 2 ≤ (Real.log (X1 / (d : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hlo_pos.le hlog_Xd 2
        have hrho_pos : 0 < KcOMS.rhoFn d := lt_of_lt_of_le zero_lt_one (KcOMS.rhoFn_ge_one d)
        have hdiv_le : 5 * Sstar * KcOMS.rhoFn d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 ≤
            5 * Sstar * KcOMS.rhoFn d * (X1 / (d : ℝ)) / ((1 / (2 * ((r + 1 : ℕ) : ℝ))) * L) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlo_pos) hlog_sq
        have hrfun : KcOMS.rfunDef b d = KcOMS.rhoFn d := by
          unfold KcOMS.rfunDef; exact ite_eq_left ⟨hd_cop, hd_ev⟩
        rw [ite_eq_left hd_cf, hrfun]
        have hrew : 5 * Sstar * KcOMS.rhoFn d * (X1 / (d : ℝ)) /
            ((1 / (2 * ((r + 1 : ℕ) : ℝ))) * L) ^ 2 =
            20 * ((r + 1 : ℕ) : ℝ) ^ 2 * Sstar * X1 / L ^ 2 * (KcOMS.rhoFn d / (d : ℝ)) := by
          field_simp [hr1_pos.ne', hLpos.ne', hdpos.ne']
          ring
        linarith only [hstep, hdiv_le, hrew]
      · have hf0 : (∑ q ∈ Finset.range (Nat.floor X1 + 1),
            if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
               ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
            then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [ite_eq_right]
          intro hcond
          exact hne ⟨q, hq, hcond⟩
        rw [hf0]
        split_ifs
        · exact mul_nonneg (by positivity) (div_nonneg (KcOMS.rfunDef_nonneg b d) (Nat.cast_nonneg d))
        · rw [mul_zero]
    have hC_sum := Finset.sum_le_sum hC_term
    rw [← Finset.mul_sum] at hC_sum
    have hDC_sub : D_C ⊆ (Finset.range (Nat.floor (3 * x) + 1)).filter
        (fun d : ℕ => (3 * x) ^ σ0 < (d : ℝ)) := by
      intro d hd
      obtain ⟨hd_good, hd_gt⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdR, _⟩ := Finset.mem_filter.mp hd_good
      push Not at hd_gt
      have hd_le_3x : d ≤ Nat.floor (3 * x) := by
        have hd_fl := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdR)
        exact hd_fl.trans (Nat.floor_mono hX1_hi)
      have h3x_sig : (3 * x) ^ σ0 ≤ x ^ σ1 := by
        rw [Real.mul_rpow (by norm_num) hxpos.le]
        calc (3 : ℝ) ^ σ0 * x ^ σ0 ≤ x ^ σ0 * x ^ σ0 :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by norm_num) (by linarith only [hx100]) hσ0_pos.le)
                (Real.rpow_nonneg hxpos.le _)
          _ = x ^ (σ0 + σ0) := (Real.rpow_add hxpos σ0 σ0).symm
          _ = x ^ σ1 := by congr 1; linarith only [hσ0_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3x_sig.trans_lt hd_gt⟩
    have hMr_le : (∑ d ∈ D_C, if ArithmeticFunction.cardFactors d = r
          then KcOMS.rfunDef b d / (d : ℝ) else 0) ≤
        KcOMS.MrDef r b ((Finset.range (Nat.floor (3 * x) + 1)).filter
          (fun d : ℕ => (3 * x) ^ σ0 < (d : ℝ))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hDC_sub fun d _ _ => by
        split_ifs
        · exact div_nonneg (KcOMS.rfunDef_nonneg b d) (Nat.cast_nonneg d)
        · exact le_rfl
    have h5 := KcOMS.helper_ineq5 (r := r) (σ0 := σ0) (C0 := 1) (x := 3 * x) (b := b)
      hσ0_pos hσ0_le le_rfl (by linarith only [hx_X0m, hxpos]) hb0
      (by linarith only [hbx, hxpos]) (hvarpi_eq ▸ hvr) (by omega)
    dsimp only at h5
    rw [← hKm_eq, ← hvarpi_eq, ← hr'_eq] at h5
    have hlog3x : Real.log (Real.log (3 * x)) ≤ 2 * L2 := by
      have h3x_sq : 3 * x ≤ x ^ (2 : ℕ) := by nlinarith only [hx100]
      have hlog_3x : Real.log (3 * x) ≤ 2 * L := by
        calc Real.log (3 * x) ≤ Real.log (x ^ (2 : ℕ)) := Real.log_le_log (by positivity) h3x_sq
          _ = 2 * L := by rw [Real.log_pow, hL_eq]; ring
      have hlog_3x_pos : 0 < Real.log (3 * x) := Real.log_pos (by linarith only [hx100])
      calc Real.log (Real.log (3 * x))
          ≤ Real.log (2 * L) := Real.log_le_log hlog_3x_pos hlog_3x
        _ = Real.log 2 + L2 := by rw [hL2_eq, Real.log_mul (by norm_num) hLpos.ne']
        _ ≤ 1 + L2 := by linarith only [Real.log_two_lt_d9]
        _ ≤ 2 * L2 := by linarith only [hL2_100]
    have hpow_3x : (Real.log (Real.log (3 * x))) ^ (r' - 1) ≤ (2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1) := by
      have hnn : 0 ≤ Real.log (Real.log (3 * x)) := by
        have h1 : (1 : ℝ) ≤ Real.log (3 * x) := by
          have := Real.log_le_log hxpos (by linarith only [hx100] : x ≤ 3 * x)
          rw [← hL_eq] at this
          linarith only [hL100, this]
        exact Real.log_nonneg h1
      calc (Real.log (Real.log (3 * x))) ^ (r' - 1)
          ≤ (2 * L2) ^ (r' - 1) := pow_le_pow_left₀ hnn hlog3x (r' - 1)
        _ = (2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1) := mul_pow 2 L2 (r' - 1)
    have hMr_bd : (∑ d ∈ D_C, if ArithmeticFunction.cardFactors d = r
          then KcOMS.rfunDef b d / (d : ℝ) else 0) ≤
        Km * ((2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1)) :=
      hMr_le.trans (h5.trans (mul_le_mul_of_nonneg_left hpow_3x hKm_pos.le))
    have hC_step : (∑ d ∈ D_C, ∑ q ∈ Finset.range (Nat.floor X1 + 1),
          if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
             ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
          then (1 : ℝ) else 0) ≤
        (20 * ((r + 1 : ℕ) : ℝ) ^ 2 * Km * (2 : ℝ) ^ (r' - 1)) *
          (Sstar * X1 * L2 ^ (r' - 1) / L ^ 2) := by
      have h1 := hC_sum.trans (mul_le_mul_of_nonneg_left hMr_bd (by positivity))
      have heq : 20 * ((r + 1 : ℕ) : ℝ) ^ 2 * Sstar * X1 / L ^ 2 *
          (Km * ((2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1))) =
          (20 * ((r + 1 : ℕ) : ℝ) ^ 2 * Km * (2 : ℝ) ^ (r' - 1)) *
          (Sstar * X1 * L2 ^ (r' - 1) / L ^ 2) := by ring
      linarith only [h1, heq]
    have hL2_bd : 20 * ((r + 1 : ℕ) : ℝ) ^ 2 * Km * (2 : ℝ) ^ (r' - 1) ≤
        (ε / 12) * (1 / (2 : ℝ) ^ varpi) / (Nat.factorial r' : ℝ) * L2 := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial r' : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r')
      have h2pow : (2 : ℝ) ^ (r' - 1) * (2 : ℝ) ^ varpi ≤ (2 : ℝ) ^ r := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have ha : 240 * ((r + 1 : ℕ) : ℝ) ^ 2 * Km * (2 : ℝ) ^ r * (Nat.factorial r' : ℝ) ≤ L2 * ε :=
        (div_le_iff₀ hε).mp hL2_big
      have hb : 240 * ((r + 1 : ℕ) : ℝ) ^ 2 * Km * ((2 : ℝ) ^ (r' - 1) * (2 : ℝ) ^ varpi) *
          (Nat.factorial r' : ℝ) ≤
          240 * ((r + 1 : ℕ) : ℝ) ^ 2 * Km * (2 : ℝ) ^ r * (Nat.factorial r' : ℝ) := by
        have h0 : 0 ≤ 240 * ((r + 1 : ℕ) : ℝ) ^ 2 * Km := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2pow h0) hfac_pos.le
      have hden_pos : (0 : ℝ) < 12 * (2 : ℝ) ^ varpi * (Nat.factorial r' : ℝ) := by positivity
      have heq : (ε / 12) * (1 / (2 : ℝ) ^ varpi) / (Nat.factorial r' : ℝ) * L2 =
          (L2 * ε) / (12 * (2 : ℝ) ^ varpi * (Nat.factorial r' : ℝ)) := by
        field_simp [hfac_pos.ne']
      rw [heq, le_div_iff₀ hden_pos]
      have hmul_eq : 20 * ((r + 1 : ℕ) : ℝ) ^ 2 * Km * (2 : ℝ) ^ (r' - 1) *
          (12 * (2 : ℝ) ^ varpi * (Nat.factorial r' : ℝ)) =
          240 * ((r + 1 : ℕ) : ℝ) ^ 2 * Km * ((2 : ℝ) ^ (r' - 1) * (2 : ℝ) ^ varpi) *
          (Nat.factorial r' : ℝ) := by ring
      linarith only [ha, hb, hmul_eq]
    have hH_rew : (ε / 12) * ((1 / (2 : ℝ) ^ varpi) * Sstar * X1 * L2 ^ r' /
          ((Nat.factorial r' : ℝ) * L ^ 2)) =
        ((ε / 12) * (1 / (2 : ℝ) ^ varpi) / (Nat.factorial r' : ℝ) * L2) *
          (Sstar * X1 * L2 ^ (r' - 1) / L ^ 2) := by
      have hpow_r' : L2 ^ r' = L2 * L2 ^ (r' - 1) := by
        conv_lhs => rw [show r' = (r' - 1) + 1 by omega, pow_succ']
      rw [hpow_r']
      have hfac_ne : (Nat.factorial r' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r')
      field_simp [hfac_ne, hLpos.ne']
    rw [hH_rew]
    exact hC_step.trans (mul_le_mul_of_nonneg_right hL2_bd (by positivity))

/-! ### Part 4: Main sieve-bridge theorem -/

theorem double_sum_le_sieve_Mr (j : ℕ) (η ε : ℝ) (b σ : ℤ)
    (hj : 1 ≤ j) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hb0 : b ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (hε : 0 < ε) :
    ∃ x0 : ℝ, 100 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      let L : ℝ := Real.log x
      let L2 : ℝ := Real.log L
      (Int.natAbs b : ℝ) ≤ x →
      let varpi : ℕ := KcOMS.varpiDef b
      let r : ℕ := j - 1
      let r' : ℕ := r - varpi
      varpi ≤ r →
      let C2 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
      let Sstar : ℝ := 2 * C2 * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ∀ (P : ℕ → Prop) (X1 : ℝ), η * x ≤ X1 → X1 ≤ 3 * x →
        let H : ℝ := (1 / (2 : ℝ) ^ varpi) * Sstar * X1 * L2 ^ r' / ((Nat.factorial r' : ℝ) * L ^ 2)
        (∑ d ∈ Finset.range (Nat.floor X1 + 1), ∑ q ∈ Finset.range (Nat.floor X1 + 1),
          if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
             ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
          then (1 : ℝ) else 0) ≤
          (4 + ε / 4) * Sstar * X1 / L ^ 2 *
            KcOMS.MrDef r b ((Finset.range (Nat.floor x + 1)).filter P) + (ε / 4) * H := by
  have _ := hj
  have _ := hη1
  let varpi : ℕ := KcOMS.varpiDef b
  let r : ℕ := j - 1
  let r' : ℕ := r - varpi
  let σ1 : ℝ := min (1 / 10) (ε / (100 * (4 + ε)))
  have hσ1_pos : 0 < σ1 := lt_min (by norm_num) (by positivity)
  have hσ1_le : σ1 ≤ 1 / 10 := min_le_left _ _
  have hσ1_eps : σ1 ≤ ε / (100 * (4 + ε)) := min_le_right _ _
  let σ0 : ℝ := σ1 / 2
  have hσ0_pos : 0 < σ0 := by dsimp only [σ0]; positivity
  have hσ0_le : σ0 ≤ 1 / 5 := by dsimp only [σ0]; linarith only [hσ1_le]
  obtain ⟨X0_B, hSieveB_raw⟩ := Conjectures.Goldbach.KcOmegaTwoLinearSieve (ε / 16) (by positivity)
  obtain ⟨X0_C, hSieveC_raw⟩ := Conjectures.Goldbach.KcOmegaTwoLinearSieve 1 one_pos
  let Km : ℝ := KcOMS.KConst r σ0 1
  let X0_m : ℝ := KcOMS.X0Const r σ0 1
  let A_B : ℝ := max X0_B 100
  let A_C : ℝ := max X0_C 100
  let M_A : ℝ := (360 * (Nat.factorial r' : ℝ) / (ε * η)) * 160000
  let M_L2 : ℝ := max 100 (240 * ((r + 1 : ℕ) : ℝ) ^ 2 * Km * (2 : ℝ) ^ r * (Nat.factorial r' : ℝ) / ε)
  let M_L : ℝ := max (Real.exp M_L2) (max (2 * (|Real.log η| + 1) / σ1) 100)
  let X_sieve_B : ℝ := (A_B / η) ^ (2 : ℕ)
  let X_sieve_C : ℝ := A_C ^ (r + 1) / η
  let X_partA : ℝ := (max M_A 1) ^ (2 : ℕ)
  let X_two : ℝ := (2 : ℝ) ^ (1 / σ1)
  let x0 : ℝ := max 100 (max (Real.exp M_L) (max X0_m (max X_sieve_B (max X_sieve_C (max X_partA X_two)))))
  refine ⟨x0, le_max_left _ _, ?_⟩
  intro x hx L L2 hbx varpi_l r_l r'_l hvr C2 Sstar P X1 hX1_lo hX1_hi H
  change varpi ≤ r at hvr
  have hx100 : (100 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx_expML : Real.exp M_L ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_X0m : X0_m ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx_sieveB : X_sieve_B ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hx
  have hx_sieveC : X_sieve_C ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hx
  have hx_partA : X_partA ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hx
  have hx_two : X_two ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hx
  have hML_le_L : M_L ≤ L := by
    dsimp only [L]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos M_L) hx_expML
  have hL100 : (100 : ℝ) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hML_le_L
  have hLpos : (0 : ℝ) < L := by linarith only [hL100]
  have hexpML2_le_L : Real.exp M_L2 ≤ L := (le_max_left _ _).trans hML_le_L
  have hML2_le_L2 : M_L2 ≤ L2 := by
    dsimp only [L2]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos M_L2) hexpML2_le_L
  have hL2_100 : (100 : ℝ) ≤ L2 := (le_max_left _ _).trans hML2_le_L2
  have hL2_ge1 : (1 : ℝ) ≤ L2 := by linarith only [hL2_100]
  have hlogη_bd : 2 * (|Real.log η| + 1) ≤ σ1 * L := by
    have h1 : 2 * (|Real.log η| + 1) / σ1 ≤ L :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hML_le_L
    have h2 := (div_le_iff₀ hσ1_pos).mp h1
    linarith only [h2]
  have hSstar_ge1 : (1 : ℝ) ≤ Sstar := Sstar_ge_one b
  have hSstar_pos : (0 : ℝ) < Sstar := by linarith only [hSstar_ge1]
  have hH_nn : (0 : ℝ) ≤ H := by
    dsimp only [H]
    have hxpos : (0 : ℝ) < x := by linarith only [hx100]
    have hX1_pos : (0 : ℝ) < X1 := lt_of_lt_of_le (mul_pos hη0 hxpos) hX1_lo
    have hL2_pos : (0 : ℝ) < L2 := by linarith only [hL2_100]
    positivity
  have hvarpi_le1 : varpi ≤ 1 := by
    dsimp only [varpi, KcOMS.varpiDef]
    split_ifs <;> decide
  have hSieveB : ∀ X : ℝ, X0_B ≤ X → ∀ (e : ℕ), 1 ≤ e → Nat.Coprime e (Int.natAbs b) →
      Even (b * (e : ℤ)) →
      ((@Finset.filter ℕ (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (e : ℤ) * (q : ℤ))))
        (fun _ => Classical.propDecidable _) (Finset.range (Nat.floor X + 1))).card : ℝ) ≤
      (4 + ε / 16) * Sstar * KcOMS.rhoFn e * X / (Real.log X) ^ 2 := by
    intro X hX e he hcop hev
    have h1 := hSieveB_raw X hX e b σ he hb0 hcop hev hσ
    dsimp only at h1
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
    · exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext q; simp only [Finset.mem_filter])
    · dsimp only [Sstar, C2]
      unfold KcOMS.rhoFn
      refine congrArg (fun v : ℝ => v * X / (Real.log X) ^ 2) ?_
      refine congrArg₂ (· * ·) (congrArg ((4 + ε / 16) * ·)
        (congrArg₂ (· * ·)
          (congrArg (2 * ·) (congrArg tprod (funext fun p => by split_ifs <;> rfl)))
          (Finset.prod_congr (by ext p; simp only [Finset.mem_filter]) (fun _ _ => rfl))))
        (Finset.prod_congr (by ext p; simp only [Finset.mem_filter]) (fun _ _ => rfl))
  have hSieveC : ∀ X : ℝ, X0_C ≤ X → ∀ (e : ℕ), 1 ≤ e → Nat.Coprime e (Int.natAbs b) →
      Even (b * (e : ℤ)) →
      ((@Finset.filter ℕ (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (e : ℤ) * (q : ℤ))))
        (fun _ => Classical.propDecidable _) (Finset.range (Nat.floor X + 1))).card : ℝ) ≤
      5 * Sstar * KcOMS.rhoFn e * X / (Real.log X) ^ 2 := by
    intro X hX e he hcop hev
    have h1 := hSieveC_raw X hX e b σ he hb0 hcop hev hσ
    dsimp only at h1
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
    · exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext q; simp only [Finset.mem_filter])
    · dsimp only [Sstar, C2]
      unfold KcOMS.rhoFn
      refine congrArg (fun v : ℝ => v * X / (Real.log X) ^ 2) ?_
      refine congrArg₂ (· * ·)
        (congrArg₂ (· * ·) (by norm_num : (4 + 1 : ℝ) = 5)
          (congrArg₂ (· * ·)
            (congrArg (2 * ·) (congrArg tprod (funext fun p => by split_ifs <;> rfl)))
            (Finset.prod_congr (by ext p; simp only [Finset.mem_filter]) (fun _ _ => rfl))))
        (Finset.prod_congr (by ext p; simp only [Finset.mem_filter]) (fun _ _ => rfl))
  let f : ℕ → ℝ := fun d =>
    ∑ q ∈ Finset.range (Nat.floor X1 + 1),
      if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
         ArithmeticFunction.cardFactors d = r ∧ P d ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))
      then (1 : ℝ) else 0
  let R := Finset.range (Nat.floor X1 + 1)
  let goodCond : ℕ → Prop := fun d => Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ))
  have hsplit_all : ∑ d ∈ R, f d =
      (∑ d ∈ R.filter (fun d : ℕ => ¬ goodCond d), f d) +
      (∑ d ∈ (R.filter goodCond).filter (fun d : ℕ => (d : ℝ) ≤ x ^ σ1), f d) +
      (∑ d ∈ (R.filter goodCond).filter (fun d : ℕ => ¬ (d : ℝ) ≤ x ^ σ1), f d) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not R goodCond f).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (R.filter goodCond) (fun d : ℕ => (d : ℝ) ≤ x ^ σ1) f).symm
    linarith only [h1, h2]
  have hPartA : ∑ d ∈ R.filter (fun d : ℕ => ¬ goodCond d), f d ≤ (ε / 12) * H :=
    partA_le_eps_H hx100 rfl hL100 hL2_ge1 hη0 hε hSstar_ge1 hX1_lo hb0 hbx hσ hvarpi_le1 rfl hx_partA
  have hPartB : ∑ d ∈ (R.filter goodCond).filter (fun d : ℕ => (d : ℝ) ≤ x ^ σ1), f d ≤
      (4 + ε / 4) * Sstar * X1 / L ^ 2 * KcOMS.MrDef r b ((Finset.range (Nat.floor x + 1)).filter P) :=
    partB_bound hx100 rfl hLpos hη0 hε hσ1_pos hσ1_le hσ1_eps hSstar_pos hX1_lo
      (le_max_left X0_B 100) (lt_of_lt_of_le (by norm_num) (le_max_right X0_B 100))
      hx_sieveB hlogη_bd hSieveB
  have hPartC : ∑ d ∈ (R.filter goodCond).filter (fun d : ℕ => ¬ (d : ℝ) ≤ x ^ σ1), f d ≤ (ε / 12) * H :=
    partC_bound hx100 rfl rfl hL100 hL2_100 hη0 hε hσ1_pos hσ1_le rfl hSstar_pos hX1_lo hX1_hi
      hb0 hbx rfl rfl hvr rfl hx_X0m
      (le_max_left X0_C 100) (lt_of_lt_of_le (by norm_num) (le_max_right X0_C 100))
      hx_sieveC hx_two hlogη_bd ((le_max_right _ _).trans hML2_le_L2) hSieveC
  change ∑ d ∈ R, f d ≤ _
  rw [hsplit_all]
  have hεH : (ε / 12) * H + (ε / 12) * H ≤ (ε / 4) * H := by nlinarith only [hε, hH_nn]
  linarith only [hPartA, hPartB, hPartC, hεH]

end

end KcOmegaNested
