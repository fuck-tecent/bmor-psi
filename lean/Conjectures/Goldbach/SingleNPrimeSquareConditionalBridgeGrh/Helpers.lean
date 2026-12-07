import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2

/-!
# Analytic and arithmetic helpers for `SingleNPrimeSquareConditionalBridgeGrh`

Provides:
1. Arbitrary small-exponent totient lower bounds `r / φ(r) ≤ K_α r ^ α`.
2. Endpoint vanishing of compactly supported smooth bumps on `[1/2, 1]`.
3. Logarithmic-over-polynomial decay `((log x)^a / x^b) → 0`.
4. GRH prime counting, prime-in-AP upper bounds, quadratic prime-divisor bounds,
   and Abel summation for `φ(m/M) Λ(m)` in reduced residue classes.
5. Coprime quadratic root count `coprimeQuadRootCount K d` and CRT multiplicativity.
-/

namespace Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.Helpers

open scoped BigOperators
open Finset Filter Topology ArithmeticFunction

noncomputable section

/-! ## Section 1: Totient power bound and log decay -/

lemma ratio_eq_prod_primeFactors (r : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) / (Nat.totient r : ℝ) =
      ∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hr0 : r ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hr0
  have htot := Nat.totient_eq_prod_factorization hr0
  have hnum : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) ^ (r.factorization p) := by
    conv_lhs => rw [← hfac]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
  have hden : (Nat.totient r : ℝ) =
      ∏ p ∈ r.primeFactors, (p : ℝ) ^ (r.factorization p - 1) * ((p : ℝ) - 1) := by
    conv_lhs => rw [htot]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    push_cast [hpr.one_le]
    rfl
  rw [hnum, hden, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have he1 : 1 ≤ r.factorization p :=
    (hpr.dvd_iff_one_le_factorization hr0).mp (Nat.dvd_of_mem_primeFactors hp)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    linarith
  have hsplit : r.factorization p = (r.factorization p - 1) + 1 := by omega
  conv_lhs => arg 1; rw [hsplit, pow_succ]
  field_simp [hp_pos.ne', hp1_pos.ne']

lemma totient_inv_rpow_le (α : ℝ) (hα : 0 < α) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) / (Nat.totient r : ℝ) ≤ K * (r : ℝ) ^ α := by
  set P₀ : ℕ := max 4 (⌈1 / α + 1⌉₊)
  let smallPrimes : Finset ℕ := (Finset.range P₀).filter Nat.Prime
  set K : ℝ := ∏ p ∈ smallPrimes, ((p : ℝ) / ((p : ℝ) - 1))
  have hfactor_ge1 : ∀ p : ℕ, Nat.Prime p → 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    rw [one_le_div hp1]
    linarith
  have hK1 : 1 ≤ K := by
    refine Finset.one_le_prod₀ fun p hp => hfactor_ge1 p (Finset.mem_filter.mp hp).2
  refine ⟨K, hK1, fun r hr => ?_⟩
  rw [ratio_eq_prod_primeFactors r hr]
  set S₁ : Finset ℕ := r.primeFactors.filter (fun p => p < P₀)
  set S₂ : Finset ℕ := r.primeFactors.filter (fun p => P₀ ≤ p)
  have hsplit : r.primeFactors = S₁ ∪ S₂ := by
    ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hlt : p < P₀
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, Nat.le_of_not_lt hlt⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hS₁_le : ∏ p ∈ S₁, (p : ℝ) / ((p : ℝ) - 1) ≤ K := by
    refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_
      (fun p hp => by have := hfactor_ge1 p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1); linarith)
      fun p hp _ => hfactor_ge1 p (Finset.mem_filter.mp hp).2
    intro p hp
    obtain ⟨hpf, hlt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Nat.prime_of_mem_primeFactors hpf⟩
  have hS₂_le : ∏ p ∈ S₂, (p : ℝ) / ((p : ℝ) - 1) ≤ ∏ p ∈ S₂, (p : ℝ) ^ α := by
    refine Finset.prod_le_prod₀ (fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have := hfactor_ge1 p hpr; linarith) fun p hp => ?_
    have hp_ge : P₀ ≤ p := (Finset.mem_filter.mp hp).2
    have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (le_max_left 4 ⌈1 / α + 1⌉₊).trans hp_ge
    have hp_ceil : 1 / α + 1 ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 ⌈1 / α + 1⌉₊).trans hp_ge)
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlog_ge1 : 1 ≤ Real.log (p : ℝ) := by
      have hexp : Real.exp 1 ≤ (p : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
    have hinv_le : 1 / ((p : ℝ) - 1) ≤ α := by
      have h1 : 1 / α ≤ (p : ℝ) - 1 := by linarith
      rw [div_le_iff₀ hp1_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 hα.le
      rw [mul_one_div_cancel hα.ne'] at h2
      linarith
    have hratio_eq : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
      field_simp [hp1_pos.ne']; ring
    rw [hratio_eq]
    calc 1 + 1 / ((p : ℝ) - 1) ≤ Real.exp (1 / ((p : ℝ) - 1)) := by
          linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
      _ ≤ Real.exp (α * Real.log (p : ℝ)) := by
          apply Real.exp_le_exp.mpr
          calc 1 / ((p : ℝ) - 1) ≤ α := hinv_le
            _ = α * 1 := (mul_one α).symm
            _ ≤ α * Real.log (p : ℝ) := mul_le_mul_of_nonneg_left hlog_ge1 hα.le
      _ = (p : ℝ) ^ α := by
          rw [mul_comm, Real.rpow_def_of_pos hp_pos]
  have hprod_S₂_le_r : ∏ p ∈ S₂, (p : ℝ) ^ α ≤ (r : ℝ) ^ α := by
    have hnat : ∏ p ∈ S₂, p ≤ r := by
      have h1 : ∏ p ∈ S₂, p ∣ ∏ p ∈ r.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset S₂ r.primeFactors id (Finset.filter_subset ..)
      have h2 : ∏ p ∈ r.primeFactors, p ∣ r := Nat.prod_primeFactors_dvd r
      exact Nat.le_of_dvd hr (h1.trans h2)
    have hpow_prod : ∏ p ∈ S₂, (p : ℝ) ^ α = ((∏ p ∈ S₂, p : ℕ) : ℝ) ^ α := by
      rw [Nat.cast_prod, Real.finsetProd_rpow S₂ (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p)]
    rw [hpow_prod]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnat) hα.le
  calc (∏ p ∈ S₁, (p : ℝ) / ((p : ℝ) - 1)) * ∏ p ∈ S₂, (p : ℝ) / ((p : ℝ) - 1)
      ≤ K * ∏ p ∈ S₂, (p : ℝ) ^ α :=
        mul_le_mul hS₁_le hS₂_le (Finset.prod_nonneg fun p hp => by
          have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have := hfactor_ge1 p hpr; linarith) (by positivity)
    _ ≤ K * (r : ℝ) ^ α := mul_le_mul_of_nonneg_left hprod_S₂_le_r (by positivity)

lemma inv_sqrt_totient_le_rpow (α : ℝ) (hα : 0 < α) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r : ℕ, 1 ≤ r →
      1 / Real.sqrt (Nat.totient r : ℝ) ≤ K * (r : ℝ) ^ (-(1 / 2 : ℝ) + α) := by
  obtain ⟨K₀, hK₀1, hK₀⟩ := totient_inv_rpow_le (2 * α) (by positivity)
  refine ⟨Real.sqrt K₀, ?_, fun r hr => ?_⟩
  · calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt K₀ := Real.sqrt_le_sqrt hK₀1
  · have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hphipos : (0 : ℝ) < (Nat.totient r : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
    have hK := hK₀ r hr
    have hsqrt : Real.sqrt ((r : ℝ) / (Nat.totient r : ℝ)) ≤
        Real.sqrt K₀ * Real.sqrt ((r : ℝ) ^ (2 * α)) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hK
    have hsqrt_rpow : Real.sqrt ((r : ℝ) ^ (2 * α)) = (r : ℝ) ^ α := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hrpos.le]
      congr 1; ring
    have hsqrt_div : Real.sqrt ((r : ℝ) / (Nat.totient r : ℝ)) =
        Real.sqrt (r : ℝ) / Real.sqrt (Nat.totient r : ℝ) := Real.sqrt_div hrpos.le _
    rw [hsqrt_div, hsqrt_rpow] at hsqrt
    have h1 : 1 / Real.sqrt (Nat.totient r : ℝ) ≤ Real.sqrt K₀ * (r : ℝ) ^ α / Real.sqrt (r : ℝ) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hphipos) (Real.sqrt_pos.mpr hrpos)]
      have h2 := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg (Nat.totient r : ℝ))
      have hne : Real.sqrt (Nat.totient r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hphipos).ne'
      rw [mul_div_cancel₀ _ hne] at h2
      linarith
    refine h1.trans_eq ?_
    rw [show Real.sqrt (r : ℝ) = (r : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow (r : ℝ),
      mul_div_assoc, ← Real.rpow_sub hrpos]
    congr 2; ring

lemma tendsto_log_rpow_div_rpow (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun x : ℝ => (Real.log x) ^ a / x ^ b) atTop (𝓝 0) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max a 1)
  have ha_le : a ≤ (n : ℝ) := (le_max_left a 1).trans hn
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := (le_max_right a 1).trans hn
    exact_mod_cast this
  have ht_base := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 n one_ne_zero
  have ht_pow : Tendsto (fun x : ℝ => x ^ b) atTop atTop := tendsto_rpow_atTop hb
  have ht_comp := ht_base.comp ht_pow
  have ht_scaled : Tendsto (fun x : ℝ => ((1 / b) ^ n) * ((Real.log (x ^ b)) ^ n / (1 * x ^ b + 0)))
      atTop (𝓝 (((1 / b) ^ n) * 0)) := ht_comp.const_mul ((1 / b) ^ n)
  rw [mul_zero] at ht_scaled
  have hmajor : ∀ᶠ x : ℝ in atTop,
      0 ≤ (Real.log x) ^ a / x ^ b ∧
      (Real.log x) ^ a / x ^ b ≤
        ((1 / b) ^ n) * ((Real.log (x ^ b)) ^ n / (1 * x ^ b + 0)) := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog_ge1 : 1 ≤ Real.log x := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx
    have heq_rhs : ((1 / b) ^ n) * ((Real.log (x ^ b)) ^ n / (1 * x ^ b + 0)) =
        (Real.log x) ^ n / x ^ b := by
      rw [Real.log_rpow hx_pos, mul_pow, one_mul, add_zero]
      have hne : b ^ n ≠ 0 := pow_ne_zero n hb.ne'
      rw [one_div, inv_pow]
      field_simp [hne]
    rw [heq_rhs]
    refine ⟨div_nonneg (Real.rpow_nonneg (by linarith) a) (Real.rpow_nonneg hx_pos.le b), ?_⟩
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le b)
    calc (Real.log x) ^ a ≤ (Real.log x) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 ha_le
      _ = (Real.log x) ^ n := Real.rpow_natCast _ n
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_scaled
    (hmajor.mono fun _ h => h.1) (hmajor.mono fun _ h => h.2)

/-! ## Section 2: Smooth bump endpoint vanishing -/

lemma phi_eq_zero_of_notMem_Ioo {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    {x : ℝ} (hx : x ∉ Set.Ioo (1 / 2 : ℝ) 1) :
    φ x = 0 := by
  by_cases hx_out : x ∉ Set.Icc (1 / 2 : ℝ) 1
  · exact Function.notMem_support.mp fun h => hx_out (hsupp h)
  · push Not at hx_out
    have hbd : x = 1 / 2 ∨ x = 1 := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rcases hx with h | h <;> [exact Or.inl (le_antisymm h hx_out.1); exact Or.inr (le_antisymm hx_out.2 h)]
    by_contra hne
    have hnhds : ∀ᶠ y in 𝓝 x, φ y ≠ 0 := hcont.continuousAt.eventually_ne hne
    rcases hbd with rfl | rfl
    · have hleft : ∀ᶠ y in 𝓝[<] (1 / 2 : ℝ), y < 1 / 2 ∧ φ y ≠ 0 :=
        eventually_nhdsWithin_of_forall (fun _ hy => hy) |>.and
          (hnhds.filter_mono nhdsWithin_le_nhds)
      obtain ⟨y, hy_lt, hy_ne⟩ := hleft.exists
      exact absurd (hsupp hy_ne).1 (not_le.mpr hy_lt)
    · have hright : ∀ᶠ y in 𝓝[>] (1 : ℝ), 1 < y ∧ φ y ≠ 0 :=
        eventually_nhdsWithin_of_forall (fun _ hy => hy) |>.and
          (hnhds.filter_mono nhdsWithin_le_nhds)
      obtain ⟨y, hy_gt, hy_ne⟩ := hright.exists
      exact absurd (hsupp hy_ne).2 (not_le.mpr hy_gt)

/-! ## Section 3: GRH prime counting, prime-in-AP, and Abel summation -/

private lemma pow_factorization_minFac_of_isPrimePow {m : ℕ} (hpp : IsPrimePow m) :
    m.minFac ^ m.factorization m.minFac = m := by
  obtain ⟨q, k, hq_pr, hk_pos, hqk⟩ := hpp
  have hq_nat : Nat.Prime q := Nat.prime_iff.mpr hq_pr
  have hm1 : m ≠ 1 := Nat.ne_of_gt (hqk ▸ one_lt_pow₀ hq_nat.one_lt hk_pos.ne')
  have hp_pr := Nat.minFac_prime hm1
  have hmin : m.minFac = q :=
    (Nat.prime_dvd_prime_iff_eq hp_pr hq_nat).mp
      (hp_pr.dvd_of_dvd_pow ((Nat.minFac_dvd m).trans hqk.symm.dvd))
  rw [hmin, ← hqk, hq_nat.factorization_pow]
  simp

lemma proper_prime_power_card_le (X : ℕ) (hX : 2 ≤ X) :
    ((Finset.Icc 1 X).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)).card ≤
      Nat.sqrt X * Nat.log 2 X := by
  set S := (Finset.Icc 1 X).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)
  let f : ℕ → ℕ × ℕ := fun m => (m.minFac, m.factorization m.minFac)
  have hsub : S.image f ⊆ (Finset.Icc 1 (Nat.sqrt X)) ×ˢ (Finset.Icc 1 (Nat.log 2 X)) := by
    intro pk hpk
    rw [Finset.mem_image] at hpk
    rcases hpk with ⟨m, hm, rfl⟩
    obtain ⟨hmI, hpp, hnotp⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hmX⟩ := Finset.mem_Icc.mp hmI
    have hm_ne1 : m ≠ 1 := fun h1 => by rw [h1] at hpp; exact not_isPrimePow_one hpp
    have hp_pr : m.minFac.Prime := Nat.minFac_prime hm_ne1
    obtain ⟨q, k, hq_pr, _, hqk⟩ := hpp
    have hq_nat : Nat.Prime q := Nat.prime_iff.mpr hq_pr
    have hmin_eq : m.minFac = q :=
      (Nat.prime_dvd_prime_iff_eq hp_pr hq_nat).mp
        (hp_pr.dvd_of_dvd_pow ((Nat.minFac_dvd m).trans hqk.symm.dvd))
    have hfac_eq : m.factorization m.minFac = k := by
      rw [hmin_eq, ← hqk, hq_nat.factorization_pow]
      simp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by
        by_cases hk0 : k = 0
        · rw [hk0, pow_zero] at hqk; exact absurd hqk.symm hm_ne1
        · omega
      rw [hk1, pow_one] at hqk
      exact hnotp (hqk ▸ hq_nat)
    have hq_sq : q ^ 2 ≤ X := by
      calc q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right hq_nat.pos hk2
        _ = m := hqk
        _ ≤ X := hmX
    have hq_sqrt : q ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by simpa [sq] using hq_sq)
    have h2k : 2 ^ k ≤ X := by
      calc 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq_nat.two_le k
        _ = m := hqk
        _ ≤ X := hmX
    have hk_log : k ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) h2k
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨hp_pr.one_le, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp only [f]; rw [hmin_eq]; exact hq_sqrt
    · dsimp only [f]; rw [hfac_eq]; omega
    · dsimp only [f]; rw [hfac_eq]; exact hk_log
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hm₁_eq := pow_factorization_minFac_of_isPrimePow (Finset.mem_filter.mp hm₁).2.1
    have hm₂_eq := pow_factorization_minFac_of_isPrimePow (Finset.mem_filter.mp hm₂).2.1
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [f] at h1 h2
    calc m₁ = m₁.minFac ^ m₁.factorization m₁.minFac := hm₁_eq.symm
      _ = m₂.minFac ^ m₂.factorization m₂.minFac := congrArg₂ (· ^ ·) h1 h2
      _ = m₂ := hm₂_eq
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.Icc 1 (Nat.sqrt X)) ×ˢ (Finset.Icc 1 (Nat.log 2 X))).card :=
        Finset.card_le_card hsub
    _ = Nat.sqrt X * Nat.log 2 X := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; simp

lemma sum_proper_prime_power_vonMangoldt_le (X : ℕ) (hX : 2 ≤ X) :
    ∑ m ∈ (Finset.Icc 1 X).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m),
      ArithmeticFunction.vonMangoldt m ≤
      2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hcard := proper_prime_power_card_le X hX
  have hvm_le : ∀ m ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt m ≤ Real.log (X : ℝ) := by
    intro m hm
    refine (ArithmeticFunction.vonMangoldt_le_log).trans ?_
    exact Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1)
      (by exact_mod_cast (Finset.mem_Icc.mp hm).2)
  have hsqrt_le : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le]
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le X : Nat.sqrt X ^ 2 ≤ X)
  have hlog2_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have h2 : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hlog
    have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [show (0 : ℝ) ≤ (Nat.log 2 X : ℝ) from Nat.cast_nonneg _]
  calc ∑ m ∈ (Finset.Icc 1 X).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m),
        ArithmeticFunction.vonMangoldt m
      ≤ ∑ _m ∈ (Finset.Icc 1 X).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m), Real.log (X : ℝ) :=
        Finset.sum_le_sum fun m hm => hvm_le m (Finset.mem_filter.mp hm).1
    _ = (((Finset.Icc 1 X).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)).card : ℝ) *
          Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ)) * Real.log (X : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hlog_nn
        exact_mod_cast hcard
    _ ≤ (Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ))) * Real.log (X : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _)
          (Real.sqrt_nonneg _)) hlog_nn
    _ = 2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring

lemma sum_vonMangoldt_ap_eq (X q a : ℕ) :
    ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = a % q),
      ArithmeticFunction.vonMangoldt m =
    ∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
      ArithmeticFunction.vonMangoldt k := by
  by_cases h0 : 0 % q = a % q
  · have hpart : (Finset.range (X + 1)).filter (fun k => k % q = a % q) =
        insert 0 ((Finset.Icc 1 X).filter (fun m => m % q = a % q)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      constructor
      · rintro ⟨hk, hmod⟩
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · exact Or.inr ⟨⟨by omega, by omega⟩, hmod⟩
      · rintro (rfl | ⟨⟨_, hkX⟩, hmod⟩)
        · exact ⟨by omega, h0⟩
        · exact ⟨by omega, hmod⟩
    rw [hpart, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  · congr 1
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hkX⟩, hmod⟩; exact ⟨by omega, hmod⟩
    · rintro ⟨hk, hmod⟩
      have hk0 : k ≠ 0 := fun h => h0 (h ▸ hmod)
      exact ⟨⟨by omega, by omega⟩, hmod⟩

private lemma chebyshev_three_way_split (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt k =
      (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, Real.log (p : ℝ)) +
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m),
        ArithmeticFunction.vonMangoldt m := by
  have hpart : Finset.Icc 1 M =
      ((Finset.Icc 1 M).filter Nat.Prime) ∪
      ((Finset.Icc 1 M).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)) ∪
      ((Finset.Icc 1 M).filter (fun m => ¬ IsPrimePow m)) := by
    ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hm
      by_cases hp : m.Prime
      · exact Or.inl (Or.inl ⟨hm, hp⟩)
      · by_cases hpp : IsPrimePow m
        · exact Or.inl (Or.inr ⟨hm, hpp, hp⟩)
        · exact Or.inr ⟨hm, hpp⟩
    · rintro ((⟨hm, _⟩ | ⟨hm, _⟩) | ⟨hm, _⟩) <;> exact hm
  have hd1 : Disjoint ((Finset.Icc 1 M).filter Nat.Prime)
      ((Finset.Icc 1 M).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hd2 : Disjoint (((Finset.Icc 1 M).filter Nat.Prime) ∪
      ((Finset.Icc 1 M).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)))
      ((Finset.Icc 1 M).filter (fun m => ¬ IsPrimePow m)) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    have hnp := (Finset.mem_filter.mp h2).2
    rw [Finset.mem_union] at h1
    rcases h1 with hp | hpp
    · exact hnp (Finset.mem_filter.mp hp).2.isPrimePow
    · exact hnp (Finset.mem_filter.mp hpp).2.1
  conv_lhs => rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  have hzero : ∑ m ∈ (Finset.Icc 1 M).filter (fun m => ¬ IsPrimePow m),
      ArithmeticFunction.vonMangoldt m = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hm).2
  have hprime : ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, ArithmeticFunction.vonMangoldt p =
      ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
  rw [hzero, add_zero, hprime]

lemma card_primes_bounds_of_grh {C_grh : ℝ} (hC : 0 < C_grh)
    (hGrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      (1 / 4 : ℝ) * ((M : ℝ) / Real.log (M : ℝ)) ≤
        (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ) ∧
      (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ) ≤
        4 * ((M : ℝ) / Real.log (M : ℝ)) := by
  have ht1 : Tendsto (fun x : ℝ => (C_grh + 2) * ((Real.log (2 * x)) ^ 2 / x ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have hcomp := (tendsto_log_rpow_div_rpow 2 (1 / 2 : ℝ) (by norm_num)).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
    have heq : (fun x : ℝ => (C_grh + 2) * ((Real.log (2 * x)) ^ 2 / x ^ (1 / 2 : ℝ))) =ᶠ[atTop]
        (fun x : ℝ => ((C_grh + 2) * (2 : ℝ) ^ (1 / 2 : ℝ)) *
          ((Real.log (2 * x)) ^ (2 : ℝ) / (2 * x) ^ (1 / 2 : ℝ))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Real.rpow_two]
      rw [Real.mul_rpow (by norm_num) hx.le]
      have hne : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [tendsto_congr' heq]
    simpa using hcomp.const_mul ((C_grh + 2) * (2 : ℝ) ^ (1 / 2 : ℝ))
  have ht2 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_log_rpow_div_rpow 1 (1 / 2 : ℝ) (by norm_num)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((ht1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      ((ht2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (eventually_ge_atTop (16 : ℝ))))
  refine ⟨⌈X₀⌉₊ + 16, by omega, fun M hM => ?_⟩
  have hMX₀ : X₀ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈X₀⌉₊ ≤ M))
  have hM16 : (16 : ℝ) ≤ (M : ℝ) := (hX₀ (M : ℝ) hMX₀).2.2
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hgrh1 := hGrh 1 1 M (by omega) (Nat.coprime_one_right 1) hM2
  have hpsi_eq : ∑ k ∈ (Finset.range (M + 1)).filter (fun k => k % 1 = 1 % 1),
      ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt k := by
    rw [← sum_vonMangoldt_ap_eq]
    congr 1; ext m; simp [Nat.mod_one]
  rw [hpsi_eq, Nat.totient_one, Nat.cast_one, div_one] at hgrh1
  have hM_mul : (C_grh + 2) * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 ≤ (1 / 2 : ℝ) * (M : ℝ) := by
    have hb1 := (hX₀ (M : ℝ) hMX₀).1
    have hmul := mul_le_mul_of_nonneg_right hb1.le hMpos.le
    have hsq : (M : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hMpos.le]
    have hrew : (C_grh + 2) * ((Real.log (2 * (M : ℝ))) ^ 2 / (M : ℝ) ^ (1 / 2 : ℝ)) * (M : ℝ) =
        (C_grh + 2) * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 := by
      have hne : (M : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
      have hdiv : (M : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (M : ℝ) := by
        rw [div_eq_iff hne]
        exact hsq.symm.trans (mul_comm _ _)
      calc (C_grh + 2) * ((Real.log (2 * (M : ℝ))) ^ 2 / (M : ℝ) ^ (1 / 2 : ℝ)) * (M : ℝ)
          = (C_grh + 2) * ((M : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) * (Real.log (2 * (M : ℝ))) ^ 2 := by ring
        _ = (C_grh + 2) * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 := by rw [hdiv]
    linarith only [hmul, hrew]
  have hgrh_simp : |(∑ k ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt k) - (M : ℝ)| ≤
      C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 := by
    simpa using hgrh1
  have hpp_le := sum_proper_prime_power_vonMangoldt_le M hM2
  have hlogM_le_2M : Real.log (M : ℝ) ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_le_log hMpos (by linarith)
  have hsplit_vm := chebyshev_three_way_split M
  have hlog2_sq : (Real.log (M : ℝ)) ^ 2 ≤ (Real.log (2 * (M : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hlog_pos.le hlogM_le_2M 2
  have hcheb_lo : (1 / 2 : ℝ) * (M : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) := by
    have h1 := (abs_le.mp hgrh_simp).1
    have h2 : 2 * Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ 2 ≤
        2 * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_left hlog2_sq (by positivity)
    have h3 : (C_grh + 2) * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 =
        C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 +
        2 * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 := by ring
    linarith only [h1, hsplit_vm, hpp_le, h2, h3, hM_mul]
  have hcheb_hi : ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) ≤ (3 / 2 : ℝ) * (M : ℝ) := by
    have h1 := (abs_le.mp hgrh_simp).2
    have hpp_nn : 0 ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m),
        ArithmeticFunction.vonMangoldt m := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hC_sub : C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 ≤
        (C_grh + 2) * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 := by
      have : 0 ≤ Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 := by positivity
      nlinarith only [this]
    linarith only [h1, hsplit_vm, hpp_nn, hC_sub, hM_mul]
  have hsqrt_lt_Mlog : Real.sqrt (M : ℝ) ≤ (1 / 2 : ℝ) * ((M : ℝ) / Real.log (M : ℝ)) := by
    have hb2 := (hX₀ (M : ℝ) hMX₀).2.1
    have hmul := mul_le_mul_of_nonneg_right hb2.le hMpos.le
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hMpos.le
    rw [← Real.sqrt_eq_rpow] at hmul
    have h1 : Real.log (M : ℝ) * Real.sqrt (M : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) := by
      have hne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
      calc Real.log (M : ℝ) * Real.sqrt (M : ℝ)
          = (Real.log (M : ℝ) / Real.sqrt (M : ℝ)) * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by
            field_simp [hne]
        _ = (Real.log (M : ℝ) / Real.sqrt (M : ℝ)) * (M : ℝ) := by rw [hsq]
        _ ≤ (1 / 2 : ℝ) * (M : ℝ) := hmul
    rw [← mul_div_assoc, le_div_iff₀ hlog_pos, mul_comm]; exact h1
  constructor
  · have hsum_le : ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) ≤
        (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ) * Real.log (M : ℝ) := by
      calc _ ≤ ∑ _p ∈ (Finset.Icc 1 M).filter Nat.Prime, Real.log (M : ℝ) :=
            Finset.sum_le_sum fun p hp => Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos)
              (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [mul_div_assoc', div_le_iff₀ hlog_pos]
    nlinarith only [hcheb_lo, hsum_le, hMpos]
  · set P := (Finset.Icc 1 M).filter Nat.Prime
    set P₁ := P.filter (fun p => p ≤ Nat.sqrt M)
    set P₂ := P.filter (fun p => Nat.sqrt M < p)
    have hP_card : P.card ≤ P₁.card + P₂.card := by
      have hsub : P ⊆ P₁ ∪ P₂ := fun p hp => by
        by_cases h : p ≤ Nat.sqrt M
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, Nat.lt_of_not_ge h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hP₁_le : (P₁.card : ℝ) ≤ Real.sqrt (M : ℝ) := by
      have hsub : P₁ ⊆ Finset.Icc 1 (Nat.sqrt M) := fun p hp =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
          (Finset.mem_filter.mp hp).2⟩
      have hc : P₁.card ≤ Nat.sqrt M := (Finset.card_le_card hsub).trans (by simp)
      have hsq : (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hMpos.le]
        exact_mod_cast (by simpa [sq] using Nat.sqrt_le M : Nat.sqrt M ^ 2 ≤ M)
      exact (by exact_mod_cast hc : (P₁.card : ℝ) ≤ Nat.sqrt M).trans hsq
    have hP₂_le : (P₂.card : ℝ) * ((1 / 2 : ℝ) * Real.log (M : ℝ)) ≤ (3 / 2 : ℝ) * (M : ℝ) := by
      have h1 : (P₂.card : ℝ) * ((1 / 2 : ℝ) * Real.log (M : ℝ)) ≤
          ∑ p ∈ P₂, Real.log (p : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun p hp => ?_
        have hgt := (Finset.mem_filter.mp hp).2
        have hM_lt_p2 : M < p ^ 2 := by
          have := Nat.lt_succ_sqrt M
          have : Nat.sqrt M + 1 ≤ p := hgt
          nlinarith only [this, ‹M < (Nat.sqrt M + 1) * (Nat.sqrt M + 1)›]
        have h2 := Real.log_le_log hMpos (by exact_mod_cast hM_lt_p2.le : (M : ℝ) ≤ (p : ℝ) ^ 2)
        rw [Real.log_pow] at h2
        push_cast at h2
        linarith only [h2]
      have h2 : ∑ p ∈ P₂, Real.log (p : ℝ) ≤ ∑ p ∈ P, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun p hp _ =>
          Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      exact h1.trans (h2.trans hcheb_hi)
    have hP₂_card : (P₂.card : ℝ) ≤ 3 * ((M : ℝ) / Real.log (M : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hlog_pos]; linarith only [hP₂_le]
    have hcast : (P.card : ℝ) ≤ (P₁.card : ℝ) + (P₂.card : ℝ) := by exact_mod_cast hP_card
    linarith only [hcast, hsqrt_lt_Mlog, hP₁_le, hP₂_card]

lemma card_primes_ap_le_of_grh {C_grh : ℝ} (hC : 0 < C_grh)
    (hGrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ M q a : ℕ, M₀ ≤ M → 1 ≤ q → (q : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) →
      Nat.Coprime a q →
      (((Finset.Icc 1 M).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
        3 * ((M : ℝ) / ((Nat.totient q : ℝ) * Real.log (M : ℝ))) := by
  have ht1 : Tendsto (fun x : ℝ => C_grh * (x ^ (-(1 / 10 : ℝ)) * (Real.log (2 * x ^ 2)) ^ 2))
      atTop (𝓝 0) := by
    have hcomp := (tendsto_log_rpow_div_rpow 2 (1 / 20 : ℝ) (by norm_num)).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    have heq2 : (fun x : ℝ => C_grh * (x ^ (-(1 / 10 : ℝ)) * (Real.log (2 * x ^ 2)) ^ 2)) =ᶠ[atTop]
        (fun x : ℝ => (C_grh * (2 : ℝ) ^ (1 / 20 : ℝ)) *
          ((Real.log (2 * x ^ 2)) ^ (2 : ℝ) / (2 * x ^ 2) ^ (1 / 20 : ℝ))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Real.rpow_two]
      rw [Real.mul_rpow (by norm_num) (sq_nonneg x)]
      have hx2 : (x ^ 2) ^ (1 / 20 : ℝ) = x ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]; norm_num
      rw [hx2, Real.rpow_neg hx.le]
      have hne : (2 : ℝ) ^ (1 / 20 : ℝ) ≠ 0 := by positivity
      have hxne : x ^ (1 / 10 : ℝ) ≠ 0 := by positivity
      field_simp [hne, hxne]
    rw [tendsto_congr' heq2]
    simpa using hcomp.const_mul (C_grh * (2 : ℝ) ^ (1 / 20 : ℝ))
  have ht2 : Tendsto (fun x : ℝ => Real.log x * x ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := by
    have heq : (fun x : ℝ => Real.log x * x ^ (-(1 / 10 : ℝ))) =ᶠ[atTop]
        (fun x : ℝ => (Real.log x) ^ (1 : ℝ) / x ^ (1 / 10 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.rpow_one, Real.rpow_neg hx.le, ← div_eq_mul_inv]
    rw [tendsto_congr' heq]
    exact tendsto_log_rpow_div_rpow 1 (1 / 10 : ℝ) (by norm_num)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((ht1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      ((ht2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (eventually_ge_atTop (16 : ℝ))))
  refine ⟨⌈X₀⌉₊ + 16, by omega, fun M q a hM hq1 hq_le hcop => ?_⟩
  have hMX₀ : X₀ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈X₀⌉₊ ≤ M))
  have hM16 : (16 : ℝ) ≤ (M : ℝ) := (hX₀ (M : ℝ) hMX₀).2.2
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have hphi_le_q : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hphi_le_M : (Nat.totient q : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := hphi_le_q.trans hq_le
  have hgrh_q := hGrh q a M hq1 hcop (by omega : 2 ≤ M)
  rw [← sum_vonMangoldt_ap_eq] at hgrh_q
  have hgrh_err : C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (q : ℝ) * (M : ℝ))) ^ 2 ≤
      (1 / 4 : ℝ) * ((M : ℝ) / (Nat.totient q : ℝ)) := by
    have h2qM : 2 * (q : ℝ) * (M : ℝ) ≤ 2 * (M : ℝ) ^ 2 := by
      have hqM : (q : ℝ) ≤ (M : ℝ) :=
        hq_le.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (M : ℝ))
          (by norm_num : (2 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
      nlinarith
    have hlog_2qM : Real.log (2 * (q : ℝ) * (M : ℝ)) ≤ Real.log (2 * (M : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) h2qM
    have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * (M : ℝ)) :=
      Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (q : ℝ) from by exact_mod_cast hq1])
    have hb1 := (hX₀ (M : ℝ) hMX₀).1
    have hM910 : C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ) ^ 2)) ^ 2 ≤
        (1 / 4 : ℝ) * (M : ℝ) ^ (3 / 5 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hb1.le (Real.rpow_nonneg hMpos.le (3 / 5 : ℝ))
      have hpow1 : (M : ℝ) ^ (-(1 / 10 : ℝ)) * (M : ℝ) ^ (3 / 5 : ℝ) = Real.sqrt (M : ℝ) := by
        rw [← Real.rpow_add hMpos, Real.sqrt_eq_rpow]; congr 1; norm_num
      have hrew : C_grh * ((M : ℝ) ^ (-(1 / 10 : ℝ)) * (Real.log (2 * (M : ℝ) ^ 2)) ^ 2) * (M : ℝ) ^ (3 / 5 : ℝ) =
          C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ) ^ 2)) ^ 2 := by
        rw [← hpow1]; ring
      linarith only [hmul, hrew]
    have hM35 : (M : ℝ) ^ (3 / 5 : ℝ) ≤ (M : ℝ) / (Nat.totient q : ℝ) := by
      rw [le_div_iff₀ hphipos]
      calc (M : ℝ) ^ (3 / 5 : ℝ) * (Nat.totient q : ℝ)
          ≤ (M : ℝ) ^ (3 / 5 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left hphi_le_M (Real.rpow_nonneg hMpos.le _)
        _ = (M : ℝ) := by rw [← Real.rpow_add hMpos]; norm_num
    calc C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (q : ℝ) * (M : ℝ))) ^ 2
        ≤ C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ) ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_2qM 2) (by positivity)
      _ ≤ (1 / 4 : ℝ) * (M : ℝ) ^ (3 / 5 : ℝ) := hM910
      _ ≤ (1 / 4 : ℝ) * ((M : ℝ) / (Nat.totient q : ℝ)) :=
          mul_le_mul_of_nonneg_left hM35 (by norm_num)
  have hsum_ap_hi : ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % q = a % q),
      ArithmeticFunction.vonMangoldt m ≤ (5 / 4 : ℝ) * ((M : ℝ) / (Nat.totient q : ℝ)) := by
    have h1 := (abs_le.mp hgrh_q).2
    linarith [hgrh_err]
  set P := (Finset.Icc 1 M).filter (fun p => Nat.Prime p ∧ p % q = a % q)
  set P₁ := P.filter (fun p => p ≤ Nat.sqrt M)
  set P₂ := P.filter (fun p => Nat.sqrt M < p)
  have hP_card : P.card ≤ P₁.card + P₂.card := by
    have hsub : P ⊆ P₁ ∪ P₂ := fun p hp => by
      by_cases h : p ≤ Nat.sqrt M
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, Nat.lt_of_not_ge h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hP₁_le : (P₁.card : ℝ) ≤ (1 / 2 : ℝ) * ((M : ℝ) / ((Nat.totient q : ℝ) * Real.log (M : ℝ))) := by
    have hsub : P₁ ⊆ Finset.Icc 1 (Nat.sqrt M) := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
        (Finset.mem_filter.mp hp).2⟩
    have hc : (P₁.card : ℝ) ≤ Real.sqrt (M : ℝ) := by
      have hnat : P₁.card ≤ Nat.sqrt M := (Finset.card_le_card hsub).trans (by simp)
      have hsq : (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hMpos.le]
        exact_mod_cast (by simpa [sq] using Nat.sqrt_le M : Nat.sqrt M ^ 2 ≤ M)
      exact (by exact_mod_cast hnat : (P₁.card : ℝ) ≤ Nat.sqrt M).trans hsq
    have hb2 := (hX₀ (M : ℝ) hMX₀).2.1
    have hsqrt_le : Real.sqrt (M : ℝ) * Real.log (M : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) ^ (3 / 5 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hb2.le (Real.rpow_nonneg hMpos.le (3 / 5 : ℝ))
      have hpow1 : (M : ℝ) ^ (-(1 / 10 : ℝ)) * (M : ℝ) ^ (3 / 5 : ℝ) = Real.sqrt (M : ℝ) := by
        rw [← Real.rpow_add hMpos, Real.sqrt_eq_rpow]; congr 1; norm_num
      have hrew : Real.log (M : ℝ) * (M : ℝ) ^ (-(1 / 10 : ℝ)) * (M : ℝ) ^ (3 / 5 : ℝ) =
          Real.sqrt (M : ℝ) * Real.log (M : ℝ) := by
        rw [mul_assoc, hpow1, mul_comm]
      linarith only [hmul, hrew]
    have hM35 : (M : ℝ) ^ (3 / 5 : ℝ) ≤ (M : ℝ) / (Nat.totient q : ℝ) := by
      rw [le_div_iff₀ hphipos]
      calc (M : ℝ) ^ (3 / 5 : ℝ) * (Nat.totient q : ℝ)
          ≤ (M : ℝ) ^ (3 / 5 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left hphi_le_M (Real.rpow_nonneg hMpos.le _)
        _ = (M : ℝ) := by rw [← Real.rpow_add hMpos]; norm_num
    have hle2 : Real.sqrt (M : ℝ) ≤ (1 / 2 : ℝ) * ((M : ℝ) / ((Nat.totient q : ℝ) * Real.log (M : ℝ))) := by
      rw [mul_div_assoc', le_div_iff₀ (mul_pos hphipos hlog_pos)]
      calc Real.sqrt (M : ℝ) * ((Nat.totient q : ℝ) * Real.log (M : ℝ))
          = (Real.sqrt (M : ℝ) * Real.log (M : ℝ)) * (Nat.totient q : ℝ) := by ring
        _ ≤ ((1 / 2 : ℝ) * (M : ℝ) ^ (3 / 5 : ℝ)) * (Nat.totient q : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_le hphipos.le
        _ ≤ ((1 / 2 : ℝ) * ((M : ℝ) / (Nat.totient q : ℝ))) * (Nat.totient q : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM35 (by norm_num)) hphipos.le
        _ = (1 / 2 : ℝ) * (M : ℝ) := by field_simp [hphipos.ne']
    exact hc.trans hle2
  have hP₂_le : (P₂.card : ℝ) * ((1 / 2 : ℝ) * Real.log (M : ℝ)) ≤
      (5 / 4 : ℝ) * ((M : ℝ) / (Nat.totient q : ℝ)) := by
    have h1 : (P₂.card : ℝ) * ((1 / 2 : ℝ) * Real.log (M : ℝ)) ≤
        ∑ p ∈ P₂, Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp => ?_
      have hgt := (Finset.mem_filter.mp hp).2
      have hM_lt_p2 : M < p ^ 2 := by
        have := Nat.lt_succ_sqrt M
        have : Nat.sqrt M + 1 ≤ p := hgt
        nlinarith only [this, ‹M < (Nat.sqrt M + 1) * (Nat.sqrt M + 1)›]
      have h2 := Real.log_le_log hMpos (by exact_mod_cast hM_lt_p2.le : (M : ℝ) ≤ (p : ℝ) ^ 2)
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith only [h2]
    have h2 : ∑ p ∈ P₂, Real.log (p : ℝ) ≤
        ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % q = a % q),
          ArithmeticFunction.vonMangoldt m := by
      calc ∑ p ∈ P₂, Real.log (p : ℝ)
          = ∑ p ∈ P₂, ArithmeticFunction.vonMangoldt p := by
            refine Finset.sum_congr rfl fun p hp => ?_
            exact (ArithmeticFunction.vonMangoldt_apply_prime
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
            have hpP := (Finset.mem_filter.mp hp).1
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpP).1, (Finset.mem_filter.mp hpP).2.2⟩)
            fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    exact h1.trans (h2.trans hsum_ap_hi)
  have hP₂_card : (P₂.card : ℝ) ≤ (5 / 2 : ℝ) * ((M : ℝ) / ((Nat.totient q : ℝ) * Real.log (M : ℝ))) := by
    have h1 : (P₂.card : ℝ) * Real.log (M : ℝ) ≤ (5 / 2 : ℝ) * ((M : ℝ) / (Nat.totient q : ℝ)) := by linarith
    rw [mul_div_assoc', le_div_iff₀ (mul_pos hphipos hlog_pos)]
    calc (P₂.card : ℝ) * ((Nat.totient q : ℝ) * Real.log (M : ℝ))
        = ((P₂.card : ℝ) * Real.log (M : ℝ)) * (Nat.totient q : ℝ) := by ring
      _ ≤ ((5 / 2 : ℝ) * ((M : ℝ) / (Nat.totient q : ℝ))) * (Nat.totient q : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hphipos.le
      _ = (5 / 2 : ℝ) * (M : ℝ) := by field_simp [hphipos.ne']
  have hcast : (P.card : ℝ) ≤ (P₁.card : ℝ) + (P₂.card : ℝ) := by exact_mod_cast hP_card
  linarith [hP₁_le, hP₂_card]

lemma sum_phi_vonMangoldt_ap_diff {φ : ℝ → ℝ} {Kφ0 Kφ1 C_grh : ℝ}
    (hKφ0 : 0 ≤ Kφ0) (hKφ1 : 0 ≤ Kφ1)
    (hφcont : Continuous φ) (hφsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0) (hφlip : ∀ x y, |φ x - φ y| ≤ Kφ1 * |x - y|)
    (hC : 0 < C_grh)
    (hGrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (M r a : ℕ) (hM : 2 ≤ M) (hr : 1 ≤ r) (hcop : Nat.Coprime a r) :
    |(∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % r = a % r),
        φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) -
      (∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ))) / (Nat.totient r : ℝ)| ≤
      Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (r : ℝ) * (M : ℝ))) ^ 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hphipos : (0 : ℝ) < (Nat.totient r : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  let u : ℕ → ℝ := fun m =>
    (if m % r = a % r then ArithmeticFunction.vonMangoldt m else 0) -
      1 / (Nat.totient r : ℝ)
  let A : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 m, u k
  have hA0 : A 0 = 0 := by simp [A]
  have hA_step : ∀ m : ℕ, 1 ≤ m → u m = A m - A (m - 1) := by
    intro m hm
    dsimp only [A]
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Icc]; omega)]
    ring
  have hphiM : φ ((M : ℝ) / (M : ℝ)) = 0 := by
    rw [div_self hMpos.ne']
    exact phi_eq_zero_of_notMem_Ioo hφcont hφsupp (by simp)
  have hdiff_eq : (∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % r = a % r),
        φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) -
      (∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ))) / (Nat.totient r : ℝ) =
      ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * u m := by
    have h1 : ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % r = a % r),
          φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m =
        ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
          (if m % r = a % r then ArithmeticFunction.vonMangoldt m else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    have h2 : (∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ))) / (Nat.totient r : ℝ) =
        ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * (1 / (Nat.totient r : ℝ)) := by
      rw [← Finset.sum_mul, div_eq_mul_inv, one_div]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by dsimp only [u]; ring
  have habel : ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * u m =
      ∑ m ∈ Finset.Icc 1 (M - 1), (φ ((m : ℝ) / (M : ℝ)) - φ (((m + 1 : ℕ) : ℝ) / (M : ℝ))) * A m := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * u m =
        ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * A m -
        ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * A (m - 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hA_step m (Finset.mem_Icc.mp hm).1, mul_sub]
    have hshift : ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * A (m - 1) =
        ∑ m ∈ Finset.Icc 1 (M - 1), φ (((m + 1 : ℕ) : ℝ) / (M : ℝ)) * A m := by
      have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, hA0, mul_zero, zero_add]
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; obtain ⟨h2, hM'⟩ := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        have := (Finset.mem_Icc.mp ha₁).1
        have := (Finset.mem_Icc.mp ha₂).1
        omega
      · intro k hk; obtain ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        have := (Finset.mem_Icc.mp hm).1
        have heq : m - 1 + 1 = m := by omega
        rw [heq]
    have hsplitM : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum_split : ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * A m =
        ∑ m ∈ Finset.Icc 1 (M - 1), φ ((m : ℝ) / (M : ℝ)) * A m := by
      rw [hsplitM, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), hphiM, zero_mul, zero_add]
    rw [h1, hsum_split, hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hA_bound : ∀ m ∈ Finset.Icc 1 M,
      |A m| ≤ (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (r : ℝ) * (M : ℝ))) ^ 2 := by
    intro m hm
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    have hlog4 : 1 ≤ Real.log (2 * (r : ℝ) * (M : ℝ)) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hexp4 : Real.exp 1 ≤ 2 * (r : ℝ) * (M : ℝ) := by
        have : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (2 * (r : ℝ) * (M : ℝ)) := Real.log_le_log (Real.exp_pos 1) hexp4
    have hlog_sq1 : 1 ≤ (Real.log (2 * (r : ℝ) * (M : ℝ))) ^ 2 := by nlinarith
    have hsqrtM1 : 1 ≤ Real.sqrt (M : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hMpos.le]
      exact_mod_cast (by omega : 1 ≤ M)
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      have hA1 : A 1 = -(1 / (Nat.totient r : ℝ)) := by
        dsimp only [A, u]
        simp [ArithmeticFunction.vonMangoldt_apply_one]
      rw [hA1, abs_neg, abs_of_nonneg (by positivity)]
      have hinv1 : 1 / (Nat.totient r : ℝ) ≤ 1 := by
        rw [div_le_one hphipos]
        exact_mod_cast Nat.totient_pos.mpr hr
      have hC_nn : 0 ≤ C_grh := hC.le
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hsqrtM1 hlog_sq1 (by positivity) (by positivity))
        (by linarith : 0 ≤ C_grh + 1)]
    · have hm2 : 2 ≤ m := by omega
      have hAm_eq : A m =
          (∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % r = a % r),
            ArithmeticFunction.vonMangoldt k) - (m : ℝ) / (Nat.totient r : ℝ) := by
        dsimp only [A, u]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ← Finset.sum_filter, ← sum_vonMangoldt_ap_eq]
        ring_nf
      rw [hAm_eq]
      have hg := hGrh r a m hr hcop hm2
      have hsqrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmM)
      have hlog_le : Real.log (2 * (r : ℝ) * (m : ℝ)) ≤ Real.log (2 * (r : ℝ) * (M : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        have : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
        have hrnn : (0 : ℝ) ≤ (r : ℝ) := by positivity
        nlinarith
      have hlog_m_nn : 0 ≤ Real.log (2 * (r : ℝ) * (m : ℝ)) := by
        refine Real.log_nonneg ?_
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        nlinarith
      have hlog_sq_le : (Real.log (2 * (r : ℝ) * (m : ℝ))) ^ 2 ≤
          (Real.log (2 * (r : ℝ) * (M : ℝ))) ^ 2 := pow_le_pow_left₀ hlog_m_nn hlog_le 2
      have h1 : C_grh * Real.sqrt (m : ℝ) * (Real.log (2 * (r : ℝ) * (m : ℝ))) ^ 2 ≤
          C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (r : ℝ) * (M : ℝ))) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le hC.le) hlog_sq_le (by positivity) (by positivity)
      have h2 : C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (r : ℝ) * (M : ℝ))) ^ 2 ≤
          (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (r : ℝ) * (M : ℝ))) ^ 2 := by
        have : 0 ≤ Real.sqrt (M : ℝ) * (Real.log (2 * (r : ℝ) * (M : ℝ))) ^ 2 := by positivity
        nlinarith
      exact hg.trans (h1.trans h2)
  rw [hdiff_eq, habel]
  calc |∑ m ∈ Finset.Icc 1 (M - 1), (φ ((m : ℝ) / (M : ℝ)) - φ (((m + 1 : ℕ) : ℝ) / (M : ℝ))) * A m|
      ≤ ∑ m ∈ Finset.Icc 1 (M - 1),
          |φ ((m : ℝ) / (M : ℝ)) - φ (((m + 1 : ℕ) : ℝ) / (M : ℝ))| * |A m| := by
        refine (Finset.abs_sum_le_sum_abs ..).trans_eq ?_
        refine Finset.sum_congr rfl fun m _ => abs_mul ..
    _ ≤ ∑ _m ∈ Finset.Icc 1 (M - 1),
          (Kφ1 / (M : ℝ)) * ((C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (r : ℝ) * (M : ℝ))) ^ 2) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2.trans (Nat.sub_le M 1)
        have hlip_m : |φ ((m : ℝ) / (M : ℝ)) - φ (((m + 1 : ℕ) : ℝ) / (M : ℝ))| ≤ Kφ1 / (M : ℝ) := by
          refine (hφlip _ _).trans ?_
          have hsub : (m : ℝ) / (M : ℝ) - ((m + 1 : ℕ) : ℝ) / (M : ℝ) = -(1 / (M : ℝ)) := by
            push_cast; field_simp [hMpos.ne']; ring
          rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
          ring_nf; exact le_rfl
        exact mul_le_mul hlip_m (hA_bound m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, hmM⟩))
          (abs_nonneg _) (by positivity)
    _ = ((M - 1 : ℕ) : ℝ) *
          ((Kφ1 / (M : ℝ)) * ((C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (r : ℝ) * (M : ℝ))) ^ 2)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (M : ℝ) *
          ((Kφ1 / (M : ℝ)) * ((C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (r : ℝ) * (M : ℝ))) ^ 2)) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 1) (by positivity)
    _ = Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (r : ℝ) * (M : ℝ))) ^ 2 := by
        field_simp [hMpos.ne']

/-! ## Section 4: Coprime quadratic root count and CRT multiplicativity -/

def coprimeQuadRootCount (K d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun x => Nat.Coprime x d ∧ (x * x) % d = K % d)).card

lemma coprimeQuadRootCount_one (K : ℕ) : coprimeQuadRootCount K 1 = 1 := by
  unfold coprimeQuadRootCount
  simp [Finset.range_one, Nat.mod_one]

lemma coprimeQuadRootCount_eq_zmod_card (K d : ℕ) [NeZero d] :
    coprimeQuadRootCount K d =
      (Finset.univ.filter (fun z : ZMod d => IsUnit z ∧ z * z = (K : ZMod d))).card := by
  unfold coprimeQuadRootCount
  have hd_pos : 0 < d := NeZero.pos d
  refine Finset.card_bij (fun x _ => (x : ZMod d)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hcop, hmod⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← ZMod.coe_unitOfCoprime x hcop]; exact Units.isUnit _
    · rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact hmod
  · intro a ha b hb heq
    have ha_lt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hmod : a % d = b % d := (ZMod.natCast_eq_natCast_iff a b d).mp heq
    rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
  · intro z hz
    obtain ⟨_, hunit, hsq⟩ := Finset.mem_filter.mp hz
    refine ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), ?_, ?_⟩, ZMod.natCast_zmod_val z⟩
    · exact (ZMod.isUnit_iff_coprime z.val d).mp (by simpa [ZMod.natCast_zmod_val] using hunit)
    · have hcast : ((z.val * z.val : ℕ) : ZMod d) = (K : ZMod d) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hsq
      exact (ZMod.natCast_eq_natCast_iff (z.val * z.val) K d).mp hcast

lemma coprimeQuadRootCount_prime_le (K p : ℕ) (hp : p.Prime) :
    coprimeQuadRootCount K p ≤ 2 := by
  calc coprimeQuadRootCount K p
      ≤ Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux.quadRootCount K p := by
        unfold coprimeQuadRootCount Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux.quadRootCount
        exact Finset.card_le_card fun x hx => by
          obtain ⟨hx1, _, hx2⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hx1, hx2⟩
    _ ≤ 2 := Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux.quadRootCount_prime_le K p hp

lemma coprimeQuadRootCount_mul (K a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    coprimeQuadRootCount K (a * b) = coprimeQuadRootCount K a * coprimeQuadRootCount K b := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  rw [coprimeQuadRootCount_eq_zmod_card, coprimeQuadRootCount_eq_zmod_card,
    coprimeQuadRootCount_eq_zmod_card]
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hab
  let S := Finset.univ.filter (fun z : ZMod (a * b) => IsUnit z ∧ z * z = (K : ZMod (a * b)))
  let Sa := Finset.univ.filter (fun z : ZMod a => IsUnit z ∧ z * z = (K : ZMod a))
  let Sb := Finset.univ.filter (fun z : ZMod b => IsUnit z ∧ z * z = (K : ZMod b))
  change S.card = Sa.card * Sb.card
  rw [← Finset.card_product]
  refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨_, hunit, hsq⟩ := Finset.mem_filter.mp hz
    have hunit_e : IsUnit (e z) := hunit.map e.toRingHom
    rw [Prod.isUnit_iff] at hunit_e
    have hsq_e : e z * e z = (e (K : ZMod (a * b))) := by rw [← map_mul, hsq]
    have hKa : (e (K : ZMod (a * b))).1 = (K : ZMod a) := by simp
    have hKb : (e (K : ZMod (a * b))).2 = (K : ZMod b) := by simp
    rw [Finset.mem_product]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunit_e.1, by
      have := congrArg Prod.fst hsq_e; simpa [hKa] using this⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunit_e.2, by
      have := congrArg Prod.snd hsq_e; simpa [hKb] using this⟩⟩
  · intro z₁ _ z₂ _ heq
    exact e.injective heq
  · intro p hp
    obtain ⟨ha_mem, hb_mem⟩ := Finset.mem_product.mp hp
    obtain ⟨_, hua, hsqa⟩ := Finset.mem_filter.mp ha_mem
    obtain ⟨_, hub, hsqb⟩ := Finset.mem_filter.mp hb_mem
    refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply p⟩
    · have hunit_p : IsUnit p := Prod.isUnit_iff.mpr ⟨hua, hub⟩
      exact hunit_p.map e.symm.toRingHom
    · apply e.injective
      rw [map_mul, e.apply_symm_apply]
      ext <;> simp [hsqa, hsqb]

private lemma coprimeQuadRootCount_prod_primes (K : ℕ) :
    ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      coprimeQuadRootCount K (∏ p ∈ s, p) = ∏ p ∈ s, coprimeQuadRootCount K p := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using coprimeQuadRootCount_one K
  | @insert p s hps ih =>
    intro hpr
    have hp : p.Prime := hpr p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      hp.coprime_iff_not_dvd.mpr fun hdvd =>
        hps ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hdvd ▸ hq)
    have hprod_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs q hq).pos
    rw [Finset.prod_insert hps, Finset.prod_insert hps, coprimeQuadRootCount_mul K p _ hp.pos hprod_pos hcop,
      ih hs]

lemma coprimeQuadRootCount_eq_prod_primes (K d : ℕ) (hd0 : 0 < d) (hsq : Squarefree d) :
    coprimeQuadRootCount K d = ∏ p ∈ d.primeFactors, coprimeQuadRootCount K p := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  conv_lhs => rw [← hprod]
  exact coprimeQuadRootCount_prod_primes K d.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

lemma coprimeQuadRootCount_le_two_pow (K d : ℕ) (hd0 : 0 < d) (hsq : Squarefree d) :
    coprimeQuadRootCount K d ≤ 2 ^ d.primeFactors.card := by
  rw [coprimeQuadRootCount_eq_prod_primes K d hd0 hsq]
  calc ∏ p ∈ d.primeFactors, coprimeQuadRootCount K p
      ≤ ∏ _p ∈ d.primeFactors, 2 := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp =>
        coprimeQuadRootCount_prime_le K p (Nat.prime_of_mem_primeFactors hp)
    _ = 2 ^ d.primeFactors.card := by simp

lemma card_primes_quad_dvd_le {C_grh : ℝ} (hC : 0 < C_grh)
    (hGrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ M K d : ℕ, M₀ ≤ M → M ^ 2 ≤ K →
      1 ≤ d → Squarefree d → (d : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) →
      (((Finset.Icc 1 M).filter (fun l => Nat.Prime l ∧ d ∣ (K - l ^ 2))).card : ℝ) ≤
        4 * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
          ((M : ℝ) / Real.log (M : ℝ)) := by
  obtain ⟨M₁, hM₁16, hAP⟩ := card_primes_ap_le_of_grh hC hGrh
  have ht : Tendsto (fun x : ℝ => (Real.log x) ^ (2 : ℝ) / x ^ (3 / 5 : ℝ)) atTop (𝓝 0) :=
    tendsto_log_rpow_div_rpow 2 (3 / 5 : ℝ) (by norm_num)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_ge_atTop (16 : ℝ)))
  refine ⟨max M₁ (⌈X₁⌉₊ + 16), le_max_of_le_left hM₁16, fun M K d hM hM2K hd1 hsq hd_le => ?_⟩
  have hM_M1 : M₁ ≤ M := (le_max_left ..).trans hM
  have hceil_M : ⌈X₁⌉₊ + 16 ≤ M := (le_max_right ..).trans hM
  have hMX₁ : X₁ ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈X₁⌉₊ ≤ M))
  have hM16 : 16 ≤ M := hM₁16.trans hM_M1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hphipos : (0 : ℝ) < (Nat.totient d : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
  have hphi_le : (Nat.totient d : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) :=
    (by exact_mod_cast Nat.totient_le d : (Nat.totient d : ℝ) ≤ d).trans hd_le
  set S := (Finset.Icc 1 M).filter (fun l => Nat.Prime l ∧ d ∣ (K - l ^ 2))
  set S_cop := S.filter (fun l => Nat.Coprime l d)
  set S_dvd := S.filter (fun l => ¬ Nat.Coprime l d)
  have hS_sub : S.card ≤ S_cop.card + S_dvd.card := by
    have hsub : S ⊆ S_cop ∪ S_dvd := fun l hl => by
      by_cases hc : Nat.Coprime l d
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, hc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, hc⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hS_dvd_le : (S_dvd.card : ℝ) ≤ ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
      ((M : ℝ) / Real.log (M : ℝ)) := by
    have hsub : S_dvd ⊆ d.primeFactors := fun l hl => by
      obtain ⟨hlS, hnot⟩ := Finset.mem_filter.mp hl
      have hl_pr := (Finset.mem_filter.mp hlS).2.1
      have hdvd : l ∣ d := (hl_pr.dvd_iff_not_coprime).mpr hnot
      exact Nat.mem_primeFactors.mpr ⟨hl_pr, hdvd, by omega⟩
    have hc_le : S_dvd.card ≤ d.primeFactors.card := Finset.card_le_card hsub
    have hlogd : (d.primeFactors.card : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 := by
      have hprod : 2 ^ d.primeFactors.card ≤ d := by
        calc 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
          _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp =>
              (Nat.prime_of_mem_primeFactors hp).two_le
          _ = d := Nat.prod_primeFactors_of_squarefree hsq
      have hd_M : (d : ℝ) ≤ (M : ℝ) :=
        hd_le.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M))
          (by norm_num : (2 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
      have hprodR : (2 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by exact_mod_cast hprod
      have h1 : (2 : ℝ) ^ d.primeFactors.card ≤ (M : ℝ) := hprodR.trans hd_M
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rwa [le_div_iff₀ hlog2_pos]
    have hlogd2 : (d.primeFactors.card : ℝ) ≤ 2 * Real.log (M : ℝ) := by
      have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc (d.primeFactors.card : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 := hlogd
        _ ≤ Real.log (M : ℝ) / (1 / 2) := div_le_div_of_nonneg_left hlog_pos.le (by norm_num) hlog2
        _ = 2 * Real.log (M : ℝ) := by ring
    have hb1 := (hX₁ (M : ℝ) hMX₁).1
    rw [Real.rpow_two] at hb1
    have hlog2_M35 : 2 * (Real.log (M : ℝ)) ^ 2 ≤ (M : ℝ) ^ (3 / 5 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hb1.le (Real.rpow_nonneg hMpos.le (3 / 5 : ℝ))
      have hne : (M : ℝ) ^ (3 / 5 : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hne] at hmul
      linarith
    have hM35 : (M : ℝ) ^ (3 / 5 : ℝ) ≤ (M : ℝ) / (Nat.totient d : ℝ) := by
      rw [le_div_iff₀ hphipos]
      calc (M : ℝ) ^ (3 / 5 : ℝ) * (Nat.totient d : ℝ)
          ≤ (M : ℝ) ^ (3 / 5 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left hphi_le (Real.rpow_nonneg hMpos.le _)
        _ = (M : ℝ) := by rw [← Real.rpow_add hMpos]; norm_num
    have h1 : (S_dvd.card : ℝ) ≤ (M : ℝ) / ((Nat.totient d : ℝ) * Real.log (M : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hphipos hlog_pos)]
      calc (S_dvd.card : ℝ) * ((Nat.totient d : ℝ) * Real.log (M : ℝ))
          ≤ (2 * Real.log (M : ℝ)) * ((Nat.totient d : ℝ) * Real.log (M : ℝ)) :=
            mul_le_mul_of_nonneg_right ((by exact_mod_cast hc_le : (S_dvd.card : ℝ) ≤ d.primeFactors.card).trans hlogd2) (by positivity)
        _ = (2 * (Real.log (M : ℝ)) ^ 2) * (Nat.totient d : ℝ) := by ring
        _ ≤ (M : ℝ) ^ (3 / 5 : ℝ) * (Nat.totient d : ℝ) :=
            mul_le_mul_of_nonneg_right hlog2_M35 hphipos.le
        _ ≤ ((M : ℝ) / (Nat.totient d : ℝ)) * (Nat.totient d : ℝ) :=
            mul_le_mul_of_nonneg_right hM35 hphipos.le
        _ = (M : ℝ) := by field_simp [hphipos.ne']
    have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d.primeFactors.card := one_le_pow₀ (by norm_num)
    calc (S_dvd.card : ℝ) ≤ 1 * ((M : ℝ) / ((Nat.totient d : ℝ) * Real.log (M : ℝ))) := by linarith
      _ ≤ (2 : ℝ) ^ d.primeFactors.card * ((M : ℝ) / ((Nat.totient d : ℝ) * Real.log (M : ℝ))) :=
          mul_le_mul_of_nonneg_right h2pow_ge1 (by positivity)
      _ = ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) * ((M : ℝ) / Real.log (M : ℝ)) := by ring
  set Rset := (Finset.range d).filter (fun x => Nat.Coprime x d ∧ (x * x) % d = K % d)
  have hS_cop_sub : S_cop ⊆ Rset.biUnion (fun x =>
      (Finset.Icc 1 M).filter (fun l => Nat.Prime l ∧ l % d = x % d)) := by
    intro l hl
    obtain ⟨hlS, hcop_ld⟩ := Finset.mem_filter.mp hl
    obtain ⟨hlI, hl_pr, hdvd⟩ := Finset.mem_filter.mp hlS
    have hl2K : l ^ 2 ≤ K := (Nat.pow_le_pow_left (Finset.mem_Icc.mp hlI).2 2).trans hM2K
    have hmod_sq : (l * l) % d = K % d := by
      have h1 := (Nat.modEq_iff_dvd' hl2K).mpr hdvd
      rw [sq] at h1
      exact h1
    have hcop_mod : Nat.Coprime (l % d) d := by
      have := hcop_ld
      unfold Nat.Coprime at this ⊢
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact this
    rw [Finset.mem_biUnion]
    refine ⟨l % d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt l hd1), hcop_mod, ?_⟩,
      Finset.mem_filter.mpr ⟨hlI, hl_pr, (Nat.mod_mod l d).symm⟩⟩
    rw [← Nat.mul_mod]
    exact hmod_sq
  have hS_cop_le : (S_cop.card : ℝ) ≤
      (Rset.card : ℝ) * (3 * ((M : ℝ) / ((Nat.totient d : ℝ) * Real.log (M : ℝ)))) := by
    have hcard_union : S_cop.card ≤ ∑ x ∈ Rset,
        ((Finset.Icc 1 M).filter (fun l => Nat.Prime l ∧ l % d = x % d)).card :=
      (Finset.card_le_card hS_cop_sub).trans (Finset.card_biUnion_le)
    calc (S_cop.card : ℝ)
        ≤ ∑ x ∈ Rset,
            (((Finset.Icc 1 M).filter (fun l => Nat.Prime l ∧ l % d = x % d)).card : ℝ) := by
          exact_mod_cast hcard_union
      _ ≤ ∑ _x ∈ Rset, (3 * ((M : ℝ) / ((Nat.totient d : ℝ) * Real.log (M : ℝ)))) := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact hAP M d x hM_M1 hd1 hd_le (Finset.mem_filter.mp hx).2.1
      _ = (Rset.card : ℝ) * (3 * ((M : ℝ) / ((Nat.totient d : ℝ) * Real.log (M : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hRset_le : (Rset.card : ℝ) ≤ (2 : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast coprimeQuadRootCount_le_two_pow K d hd1 hsq
  have hS_cop_le2 : (S_cop.card : ℝ) ≤
      3 * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) * ((M : ℝ) / Real.log (M : ℝ)) := by
    calc (S_cop.card : ℝ)
        ≤ (Rset.card : ℝ) * (3 * ((M : ℝ) / ((Nat.totient d : ℝ) * Real.log (M : ℝ)))) := hS_cop_le
      _ ≤ (2 : ℝ) ^ d.primeFactors.card * (3 * ((M : ℝ) / ((Nat.totient d : ℝ) * Real.log (M : ℝ)))) :=
          mul_le_mul_of_nonneg_right hRset_le (by positivity)
      _ = 3 * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) * ((M : ℝ) / Real.log (M : ℝ)) := by ring
  have hcast : (S.card : ℝ) ≤ (S_cop.card : ℝ) + (S_dvd.card : ℝ) := by exact_mod_cast hS_sub
  linarith [hS_cop_le2, hS_dvd_le]

end

end Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.Helpers
