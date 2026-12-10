import Mathlib

namespace AlpogeCoprimeProj

open Finset

private lemma sum_moebius_divisors (M : ℕ) (_hM : 1 ≤ M) :
    (∑ q ∈ M.divisors, (ArithmeticFunction.moebius q : ℝ)) = if M = 1 then 1 else 0 := by
  have h1 : (∑ q ∈ M.divisors, ArithmeticFunction.moebius q) = if M = 1 then (1 : ℤ) else 0 := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ => f M)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmul
    exact hmul
  have h2 := congrArg (fun z : ℤ => (z : ℝ)) h1
  push_cast at h2
  split_ifs at h2 ⊢ with hm
  · simpa using h2
  · simpa using h2

private lemma sum_moebius_half_divisors (M : ℕ) (hM : 1 ≤ M) :
    (∑ q ∈ M.divisors, if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℝ) else 0) =
      if M = 2 then 1 else 0 := by
  by_cases h2 : 2 ∣ M
  · rcases h2 with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by omega
    have hfilt : (∑ q ∈ M.divisors, if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℝ) else 0) =
        ∑ q ∈ M.divisors.filter (fun q => 2 ∣ q), (ArithmeticFunction.moebius (q / 2) : ℝ) := by
      rw [← Finset.sum_filter]
    rw [hfilt]
    have hbij : (∑ q ∈ M.divisors.filter (fun q => 2 ∣ q), (ArithmeticFunction.moebius (q / 2) : ℝ)) =
        ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) := by
      refine Finset.sum_bij' (fun q _ => q / 2) (fun d _ => 2 * d) ?_ ?_ ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqd, hq2⟩
        rcases Nat.mem_divisors.mp hqd with ⟨hqM, _⟩
        rw [hk] at hqM
        rcases hq2 with ⟨t, rfl⟩
        have htk : t ∣ k := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hqM
        rw [Nat.mul_div_right _ (by decide)]
        exact Nat.mem_divisors.mpr ⟨htk, (by omega)⟩
      · intro d hd
        rcases Nat.mem_divisors.mp hd with ⟨hdk, _⟩
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, (by omega)⟩, dvd_mul_right 2 d⟩
        rw [hk]
        exact Nat.mul_dvd_mul_left 2 hdk
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨_, hq2⟩
        exact Nat.mul_div_cancel' hq2
      · intro d _
        exact Nat.mul_div_right d (by decide)
      · intro _ _
        rfl
    rw [hbij, sum_moebius_divisors k hk1]
    by_cases hk_eq : k = 1
    · have hM2 : M = 2 := by omega
      simp [hk_eq, hM2]
    · have hM2 : M ≠ 2 := by omega
      simp [hk_eq, hM2]
  · have hM2 : M ≠ 2 := by
      intro heq
      apply h2
      rw [heq]
    have hzero : ∀ q ∈ M.divisors,
        (if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℝ) else 0) = 0 := by
      intro q hq
      have hqM : q ∣ M := (Nat.mem_divisors.mp hq).1
      have hnq : ¬ 2 ∣ q := fun hd => h2 (hd.trans hqM)
      simp [hnq]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    simp [hM2]

private lemma delta_one :
    (ArithmeticFunction.moebius 1 : ℝ) +
      (if 2 ∣ (1 : ℕ) then (ArithmeticFunction.moebius ((1 : ℕ) / 2) : ℝ) else 0) = 1 := by
  have hnot : ¬ 2 ∣ (1 : ℕ) := by decide
  simp [hnot]

private lemma delta_two :
    (ArithmeticFunction.moebius 2 : ℝ) +
      (if 2 ∣ (2 : ℕ) then (ArithmeticFunction.moebius ((2 : ℕ) / 2) : ℝ) else 0) = 0 := by
  have hdvd : 2 ∣ (2 : ℕ) := dvd_refl 2
  have h2 : ArithmeticFunction.moebius 2 = (-1 : ℤ) :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  simp [h2]

private lemma delta_sum_ge_three (M : ℕ) (hM : 1 ≤ M) :
    (∑ q ∈ M.divisors.filter (fun q => 3 ≤ q),
      ((ArithmeticFunction.moebius q : ℝ) +
        if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℝ) else 0)) =
      if M ∣ 2 then 0 else -1 := by
  let Δ : ℕ → ℝ := fun q => (ArithmeticFunction.moebius q : ℝ) +
    if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℝ) else 0
  have hfull : (∑ q ∈ M.divisors, Δ q) = if M ∣ 2 then 1 else 0 := by
    dsimp only [Δ]
    rw [Finset.sum_add_distrib, sum_moebius_divisors M hM, sum_moebius_half_divisors M hM]
    rcases eq_or_ne M 1 with rfl | h1
    · simp
    · rcases eq_or_ne M 2 with rfl | h2
      · simp
      · have hnd : ¬ M ∣ 2 := by
          intro hd
          have := Nat.le_of_dvd (by decide) hd
          omega
        simp [h1, h2, hnd]
  have hsplit := Finset.sum_filter_add_sum_filter_not M.divisors (fun q => 3 ≤ q) Δ
  have hsmall : (∑ q ∈ M.divisors.filter (fun q => ¬ 3 ≤ q), Δ q) = 1 := by
    have h1mem : 1 ∈ M.divisors.filter (fun q => ¬ 3 ≤ q) := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd M, by omega⟩, by decide⟩
    rw [Finset.sum_eq_single 1]
    · exact delta_one
    · intro q hq hq1
      rcases Finset.mem_filter.mp hq with ⟨hqd, hqlt⟩
      have hqpos : 1 ≤ q := Nat.pos_of_mem_divisors hqd
      have hq2 : q = 2 := by omega
      rw [hq2]
      exact delta_two
    · intro hnot
      exact absurd h1mem hnot
  have hge3 : (∑ q ∈ M.divisors.filter (fun q => 3 ≤ q), Δ q) = (∑ q ∈ M.divisors, Δ q) - 1 := by
    linarith
  rw [hge3, hfull]
  split_ifs <;> norm_num

end AlpogeCoprimeProj

theorem Conjectures.Goldbach.AlpogeRouteRatiosDirectParityCoprimeProjection : (by
  classical
  exact
    let Δ : ℕ → ℝ := fun q => (ArithmeticFunction.moebius q : ℝ) +
      if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℝ) else 0
    let allowed : ℕ → ℕ → Prop := fun N n =>
      (∀ p ∈ N.primeFactors, 2 < p → p ∣ n) ∧ (4 ∣ N → 2 ∣ n)
    ∀ N n : ℕ, 1 ≤ N →
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q.Coprime n), Δ q) =
        if allowed N n then 0 else -1) := by
  classical
  dsimp only
  intro N n hN
  have hN0 : N ≠ 0 := by omega
  let S_n := N.primeFactors.filter (fun p => p ∣ n)
  let S_c := N.primeFactors.filter (fun p => ¬ p ∣ n)
  let M : ℕ := ∏ p ∈ S_c, p ^ (N.factorization p)
  let K : ℕ := ∏ p ∈ S_n, p ^ (N.factorization p)
  have hMK : M * K = N := by
    have hmul := Finset.prod_filter_mul_prod_filter_not N.primeFactors (fun p => p ∣ n)
      (fun p => p ^ (N.factorization p))
    have hfac := Nat.prod_factorization_pow_eq_self hN0
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    dsimp only [M, K, S_c, S_n]
    rw [mul_comm]
    exact hmul.trans hfac
  have hM1 : 1 ≤ M := by
    by_contra hlt
    have hM0 : M = 0 := by omega
    rw [hM0, zero_mul] at hMK
    exact hN0 hMK.symm
  have hK1 : 1 ≤ K := by
    by_contra hlt
    have hK0 : K = 0 := by omega
    rw [hK0, mul_zero] at hMK
    exact hN0 hMK.symm
  have hM_cop : M.Coprime n := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpf, hnp⟩
    exact ((Nat.prime_of_mem_primeFactors hpf).coprime_iff_not_dvd.mpr hnp).pow_left _
  have hdiv_eq : N.divisors.filter (fun q => q.Coprime n) = M.divisors := by
    ext q
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hqN, _⟩, hqn⟩
      refine ⟨?_, (by omega)⟩
      have hqK : q.Coprime K := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hpn : p ∣ n := (Finset.mem_filter.mp hp).2
        exact (hqn.coprime_dvd_right hpn).pow_right _
      rw [← hMK] at hqN
      exact hqK.dvd_of_dvd_mul_right hqN
    · rintro ⟨hqM, _⟩
      exact ⟨⟨hqM.trans (hMK ▸ dvd_mul_right M K), hN0⟩, hM_cop.coprime_dvd_left hqM⟩
  have hfilt_eq :
      N.divisors.filter (fun q => 3 ≤ q ∧ q.Coprime n) = M.divisors.filter (fun q => 3 ≤ q) := by
    ext q
    have := Finset.ext_iff.mp hdiv_eq q
    simp only [Finset.mem_filter] at this ⊢
    tauto
  have hallowed_iff : M ∣ 2 ↔ (∀ p ∈ N.primeFactors, 2 < p → p ∣ n) ∧ (4 ∣ N → 2 ∣ n) := by
    constructor
    · intro hM2
      constructor
      · intro p hp hp2
        by_contra hnp
        have hpm : p ∈ S_c := Finset.mem_filter.mpr ⟨hp, hnp⟩
        have hpf_pos : 1 ≤ N.factorization p :=
          (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hN0 (Nat.dvd_of_mem_primeFactors hp)
        have hp_pow : p ∣ p ^ (N.factorization p) := dvd_pow_self p (by omega)
        have hpM : p ∣ M := hp_pow.trans (Finset.dvd_prod_of_mem _ hpm)
        have hp2' := Nat.le_of_dvd (by decide) (hpM.trans hM2)
        omega
      · intro h4
        by_contra hn2
        have h2pf : 2 ∈ N.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (by decide : 2 ∣ 4).trans h4, hN0⟩
        have h2mem : 2 ∈ S_c := Finset.mem_filter.mpr ⟨h2pf, hn2⟩
        have h4pow : 2 ^ 2 ∣ N := by simpa using h4
        have hle : 2 ≤ N.factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hN0).mp h4pow
        have h4dvd : 4 ∣ 2 ^ (N.factorization 2) := by
          have : (2 : ℕ) ^ 2 ∣ 2 ^ (N.factorization 2) := pow_dvd_pow 2 hle
          simpa using this
        have h4M : 4 ∣ M := h4dvd.trans (Finset.dvd_prod_of_mem _ h2mem)
        have h42 := Nat.le_of_dvd (by decide) (h4M.trans hM2)
        omega
    · rintro ⟨hodd, h4⟩
      by_cases h2mem : 2 ∈ S_c
      · have hSc_sub : S_c ⊆ {2} := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpf, hnp⟩
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hpf).two_le
          have hnot : ¬ 2 < p := fun hgt => hnp (hodd p hpf hgt)
          exact Finset.mem_singleton.mpr (by omega)
        have hSc_eq : S_c = {2} :=
          Finset.Subset.antisymm hSc_sub (Finset.singleton_subset_iff.mpr h2mem)
        have hM_eq : M = 2 ^ (N.factorization 2) := by
          dsimp only [M]
          rw [hSc_eq, Finset.prod_singleton]
        have hn2 : ¬ 2 ∣ n := (Finset.mem_filter.mp h2mem).2
        have hn4 : ¬ 4 ∣ N := fun hd => hn2 (h4 hd)
        have hlt2 : N.factorization 2 < 2 := by
          by_contra hge
          have hle : 2 ≤ N.factorization 2 := by omega
          have h22 : 2 ^ 2 ∣ N := (Nat.prime_two.pow_dvd_iff_le_factorization hN0).mpr hle
          exact hn4 (by simpa using h22)
        rw [hM_eq]
        simpa using pow_dvd_pow 2 (show N.factorization 2 ≤ 1 by omega)
      · have hSc_empty : S_c = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpf, hnp⟩
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hpf).two_le
          have hnot : ¬ 2 < p := fun hgt => hnp (hodd p hpf hgt)
          have hpeq : p = 2 := by omega
          exact h2mem (hpeq ▸ hp)
        have hM_eq : M = 1 := by
          dsimp only [M]
          rw [hSc_empty, Finset.prod_empty]
        rw [hM_eq]
        exact one_dvd 2
  rw [hfilt_eq, AlpogeCoprimeProj.delta_sum_ge_three M hM1]
  simp only [hallowed_iff]
