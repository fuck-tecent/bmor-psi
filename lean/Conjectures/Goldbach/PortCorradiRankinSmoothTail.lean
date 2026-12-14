import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Adapted from ChowlaTypicalLiouvilleCancellation by xilin3,
Goldbach proofs 3f6f61a26a5a8a6e840963ca676be046ffff9290.
Pinned reference Goldbach-Proofs/binary-goldbach-chowla
631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e, ChowlaCore.smooth_tail_rankin.
This version isolates the finite Euler product argument over Mathlib and
states the cutoff directly in terms of the prime factors of each integer.
-/

open Finset

private lemma harmonic_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Icc 1 m := by simp
    rw [hIcc, sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne', inv_div] at h1
      have h2 : 1 - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
        field_simp [hm1_pos.ne']; ring
      push_cast; linarith
    linarith

private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

private lemma real_finset_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (r : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)),
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

private lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have hfac := Nat.factorization_prod_pow_eq_self (f := n.factorization)
    (fun p hp => Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hne : (∏ p ∈ n.primeFactors, p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact Nat.eq_of_factorization_eq hne hn (fun p => by rw [hfac])

private abbrev isSmooth (z n : ℕ) : Prop := 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p ≤ z

set_option maxHeartbeats 800000 in
private lemma smooth_rpow_sum_le_euler (z X : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ∑ s ∈ (Icc 1 X).filter (isSmooth z), ((s : ℝ) ^ (-σ)) ≤
      ∏ p ∈ (Icc 1 z).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  let P : Finset ℕ := (Icc 1 z).filter Nat.Prime
  let K : ℕ := X + 1
  have hgeom : ∀ p ∈ P, ∑ e : Fin K, ((p : ℝ) ^ (-σ)) ^ (e : ℕ) ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    intro p hp
    rw [Fin.sum_univ_eq_sum_range (fun e => ((p : ℝ) ^ (-σ)) ^ e)]
    have hpr : p.Prime := (mem_filter.mp hp).2
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
    have hr_nn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
    have hr_lt : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    rw [geom_sum_eq hr_lt.ne]
    have h1 : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith
    have h2 : 1 - ((p : ℝ) ^ (-σ)) ^ K ≤ 1 := by linarith [pow_nonneg hr_nn K]
    rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ h1, inv_mul_cancel₀ h1.ne']
    exact h2
  have hprod_ge : ∑ f : P → Fin K,
        ∏ p : P, ((p.1 : ℝ) ^ (-σ)) ^ (f p : ℕ) ≤
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    rw [← Fintype.prod_sum (fun (p : P) (e : Fin K) => ((p.1 : ℝ) ^ (-σ)) ^ (e : ℕ)),
      ← Finset.prod_coe_sort P (fun p => (1 - (p : ℝ) ^ (-σ))⁻¹)]
    refine real_prod_le_prod (fun p _ => sum_nonneg fun _ _ => by positivity) fun p _ => hgeom p.1 p.2
  refine le_trans ?_ hprod_ge
  let φ : ℕ → (P → Fin K) := fun s p =>
    ⟨min (s.factorization p.1) X, by omega⟩
  have hlt_K : ∀ s ∈ (Icc 1 X).filter (isSmooth z), ∀ p : P, s.factorization p.1 ≤ X := by
    intro s hs p
    rcases mem_filter.mp hs with ⟨hsI, hsSm⟩
    have hsX : s ≤ X := (mem_Icc.mp hsI).2
    have hpow : p.1 ^ s.factorization p.1 ≤ s :=
      Nat.le_of_dvd hsSm.1 (Nat.ordProj_dvd s p.1)
    have hpr : p.1.Prime := (mem_filter.mp p.2).2
    have hlt : s.factorization p.1 < p.1 ^ s.factorization p.1 := Nat.lt_pow_self hpr.one_lt
    omega
  have hinj : Set.InjOn φ ((Icc 1 X).filter (isSmooth z) : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hs1' := Finset.mem_coe.mp hs₁
    have hs2' := Finset.mem_coe.mp hs₂
    have h1 := (mem_filter.mp hs1').2
    have h2 := (mem_filter.mp hs2').2
    have hfac : s₁.factorization = s₂.factorization := by
      ext q
      by_cases hq : q ∈ P
      · have hqeq := congrArg Fin.val (congrFun heq ⟨q, hq⟩)
        dsimp [φ] at hqeq
        rw [min_eq_left (hlt_K s₁ hs1' ⟨q, hq⟩), min_eq_left (hlt_K s₂ hs2' ⟨q, hq⟩)] at hqeq
        exact hqeq
      · have hz1 : s₁.factorization q = 0 := by
          by_contra hne
          have hmem : q ∈ s₁.primeFactors := Nat.support_factorization s₁ ▸ Finsupp.mem_support_iff.mpr hne
          exact hq (mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hmem).one_le, h1.2 q hmem⟩,
            Nat.prime_of_mem_primeFactors hmem⟩)
        have hz2 : s₂.factorization q = 0 := by
          by_contra hne
          have hmem : q ∈ s₂.primeFactors := Nat.support_factorization s₂ ▸ Finsupp.mem_support_iff.mpr hne
          exact hq (mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hmem).one_le, h2.2 q hmem⟩,
            Nat.prime_of_mem_primeFactors hmem⟩)
        rw [hz1, hz2]
    exact Nat.eq_of_factorization_eq (by have := h1.1; omega) (by have := h2.1; omega) (fun q => by rw [hfac])
  have hval : ∀ s ∈ (Icc 1 X).filter (isSmooth z),
      (s : ℝ) ^ (-σ) = ∏ p : P, ((p.1 : ℝ) ^ (-σ)) ^ (φ s p : ℕ) := by
    intro s hs
    have hsSm := (mem_filter.mp hs).2
    have hs0 : s ≠ 0 := by have := hsSm.1; omega
    have hsub : s.primeFactors ⊆ P := fun q hq =>
      mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).one_le, hsSm.2 q hq⟩,
        Nat.prime_of_mem_primeFactors hq⟩
    have hprod_s : s = ∏ p : P, p.1 ^ s.factorization p.1 := by
      rw [Finset.prod_coe_sort P (fun p => p ^ s.factorization p)]
      have hfac_eq := prod_primeFactors_pow_eq_self hs0
      conv_lhs => rw [← hfac_eq]
      refine Finset.prod_subset hsub fun q _ hqnot => ?_
      have h0 : s.factorization q = 0 := Finsupp.notMem_support_iff.mp (Nat.support_factorization s ▸ hqnot)
      simp [h0]
    conv_lhs => rw [hprod_s]
    rw [Nat.cast_prod, real_finset_prod_rpow _ _ _ fun p _ => by positivity]
    refine prod_congr rfl fun p _ => ?_
    have hφp : (φ s p : ℕ) = s.factorization p.1 := min_eq_left (hlt_K s hs p)
    rw [hφp, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
  rw [sum_congr rfl hval]
  let g : (P → Fin K) → ℝ := fun f => ∏ p : P, ((p.1 : ℝ) ^ (-σ)) ^ (f p : ℕ)
  change ∑ s ∈ (Icc 1 X).filter (isSmooth z), g (φ s) ≤ ∑ f : P → Fin K, g f
  rw [← Finset.sum_image (f := g) hinj]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    prod_nonneg fun _ _ => by positivity

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.PortCorradiRankinSmoothTail : (by
  classical
  exact
    ∀ (z S₀ X : ℕ), 8 ≤ z → 1 ≤ S₀ →
      (∑ s ∈ (Finset.Icc 1 X).filter
        (fun s => S₀ ≤ s ∧ 1 ≤ s ∧ ∀ p ∈ s.primeFactors, p ≤ z),
          (1 : ℝ) / (s : ℝ)) ≤
        (S₀ : ℝ) ^ (-(1 / (2 * Real.log (z : ℝ)))) * Real.exp (6 + 6 * Real.log (z : ℝ))) := by
  intro z S₀ X hz hS₀
  have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogz_ge2 : 2 ≤ Real.log (z : ℝ) := by
    have h8 : Real.exp 2 ≤ (z : ℝ) := by
      have hz8 : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have he := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 : ℝ)]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 2) h8
  set δ : ℝ := 1 / (2 * Real.log (z : ℝ))
  set σ : ℝ := 1 - δ
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hσ_ge : (3 / 4 : ℝ) ≤ σ := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have hSpos : (0 : ℝ) < (S₀ : ℝ) := Nat.cast_pos.mpr hS₀
  have hrankin :
      ∑ s ∈ (Icc 1 X).filter (fun s => S₀ ≤ s ∧ isSmooth z s), (1 : ℝ) / (s : ℝ) ≤
        (S₀ : ℝ) ^ (-δ) * ∑ s ∈ (Icc 1 X).filter (isSmooth z), (s : ℝ) ^ (-σ) := by
    rw [mul_sum]
    calc ∑ s ∈ (Icc 1 X).filter (fun s => S₀ ≤ s ∧ isSmooth z s), (1 : ℝ) / (s : ℝ)
        ≤ ∑ s ∈ (Icc 1 X).filter (fun s => S₀ ≤ s ∧ isSmooth z s),
            (S₀ : ℝ) ^ (-δ) * (s : ℝ) ^ (-σ) := by
          refine sum_le_sum fun s hs => ?_
          have hSs : (S₀ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (mem_filter.mp hs).2.1
          have hspos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le hSpos hSs
          have h1 : (s : ℝ) ^ (-δ) ≤ (S₀ : ℝ) ^ (-δ) :=
            Real.rpow_le_rpow_of_nonpos hSpos hSs (by linarith)
          have h2 : (1 : ℝ) / (s : ℝ) = (s : ℝ) ^ (-δ) * (s : ℝ) ^ (-σ) := by
            rw [← Real.rpow_add hspos, show -δ + -σ = (-1 : ℝ) by dsimp [σ]; ring,
              Real.rpow_neg_one, one_div]
          rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hspos.le _)
      _ ≤ ∑ s ∈ (Icc 1 X).filter (isSmooth z), (S₀ : ℝ) ^ (-δ) * (s : ℝ) ^ (-σ) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro s hs; rw [mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.2⟩
  refine hrankin.trans ?_
  gcongr
  refine (smooth_rpow_sum_le_euler z X σ hσ_pos).trans ?_
  have heuler : ∏ p ∈ (Icc 1 z).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp (6 * ∑ p ∈ (Icc 1 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine real_prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
      exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)))
    · have hpr : p.Prime := (mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hpz : (p : ℝ) ≤ (z : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hx_le : (p : ℝ) ^ (-σ) ≤ 2 / 3 := by
        have h1 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
          calc (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
            _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
          have h4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          have hnn : 0 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
          nlinarith [sq_nonneg ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - 2 / 3),
            sq_nonneg ((2 : ℝ) ^ (-(3 / 4 : ℝ)) ^ 2 - (2 / 3 : ℝ) ^ 2)]
        exact h1.trans h2
      have hinv_le : (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (3 * (p : ℝ) ^ (-σ)) := by
        set x : ℝ := (p : ℝ) ^ (-σ)
        have hx_nn : 0 ≤ x := by positivity
        have h1mx : 0 < 1 - x := by linarith
        rw [inv_le_iff_one_le_mul₀' h1mx]
        have hexp : 1 + 3 * x ≤ Real.exp (3 * x) := by linarith [Real.add_one_le_exp (3 * x)]
        nlinarith [hx_nn, hx_le]
      have hpδ : (p : ℝ) ^ δ ≤ 2 := by
        calc (p : ℝ) ^ δ ≤ (z : ℝ) ^ δ := Real.rpow_le_rpow hp_pos.le hpz hδ_pos.le
          _ = Real.exp (Real.log (z : ℝ) * δ) := by rw [Real.rpow_def_of_pos hz_pos]
          _ = Real.exp (1 / 2 : ℝ) := by
              congr 1; dsimp [δ]; field_simp [(by linarith : Real.log (z : ℝ) ≠ 0)]
          _ ≤ 2 := by
              have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
                rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
                linarith [Real.exp_one_lt_d9]
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h3x : 3 * (p : ℝ) ^ (-σ) ≤ 6 * (1 / (p : ℝ)) := by
        have hrew : (p : ℝ) ^ (-σ) = (p : ℝ) ^ δ * (1 / (p : ℝ)) := by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
          congr 1; dsimp [σ]; ring
        rw [hrew]; nlinarith [one_div_nonneg.mpr hp_pos.le]
      exact hinv_le.trans (Real.exp_le_exp.mpr h3x)
  refine heuler.trans (Real.exp_le_exp.mpr ?_)
  have hsub : (Icc 1 z).filter Nat.Prime ⊆ Icc 1 z := filter_subset _ _
  have hharm := harmonic_sum_le z (by omega)
  have hsum_le : ∑ p ∈ (Icc 1 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ n ∈ Icc 1 z, (1 : ℝ) / (n : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  linarith
