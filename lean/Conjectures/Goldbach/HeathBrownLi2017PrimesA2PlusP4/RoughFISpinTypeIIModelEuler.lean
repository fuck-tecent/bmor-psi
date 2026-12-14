import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIIModelCore

/-!
# Euler Product Constant Identity, Local `psiMod` Averages, and Trapezoid Fourier Bounds

Proves:
1. `L4Const_eq_pi_div_four` and `euler_prod_psiAvg_approx`: exact constant identity
   `(8 / Real.pi) * (∑ g ∈ oddSqfUpTo G₀, psiAvg g / Nat.totient g) = 1 / C2Const + O(G₀^(-1/4))`.
2. `sum_psiMod_units_mod_8g`: exact unit average of `psiMod g a z` over primary classes
   mod `8 * g` with `Im(a * z) ≡ 1 (mod 8)`.
3. Piecewise-linear trapezoid Fourier series approximation for angular intervals.
-/

open scoped BigOperators Classical
open Complex Real Filter Topology

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

noncomputable section

section ConstantAndEulerProduct

/-- Exact evaluation `L4Const = Real.pi / 4` via Mathlib's `Real.tendsto_sum_pi_div_four`. -/
lemma L4Const_eq_pi_div_four : L4Const = Real.pi / 4 := by
  have h1 : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1))
      atTop (𝓝 (Real.pi / 4)) := Real.tendsto_sum_pi_div_four
  have h2 : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1))
      atTop (𝓝 L4Const) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨max K 1, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
    have hM1 : 1 ≤ 2 * k := by omega
    have hsum_eq : (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) =
        ∑ d ∈ Finset.Icc 1 (2 * k), (chi4 d : ℝ) / (d : ℝ) := by
      have hodd : ∑ d ∈ Finset.Icc 1 (2 * k), (chi4 d : ℝ) / (d : ℝ) =
          ∑ d ∈ (Finset.Icc 1 (2 * k)).filter (fun d => d % 2 = 1), (chi4 d : ℝ) / (d : ℝ) := by
        symm; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases ho : d % 2 = 1
        · rw [ite_eq_left ho]
        · rw [ite_eq_right ho]; unfold chi4; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
      rw [hodd]; symm
      refine Finset.sum_bij (fun d _ => d / 2)
        (fun d hd => by rcases Finset.mem_filter.1 hd with ⟨hI, ho⟩; rcases Finset.mem_Icc.1 hI with ⟨h1, h2⟩; exact Finset.mem_range.2 (by omega))
        (fun d1 h1 d2 h2 h => by have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega)
        (fun i hi => ⟨2 * i + 1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hi; omega⟩, by omega⟩, by omega⟩)
        (fun d hd => by
          have ho := (Finset.mem_filter.1 hd).2
          have hd_eq : (2 * (d / 2 : ℕ) + 1 : ℝ) = (d : ℝ) := by exact_mod_cast (by omega : 2 * (d / 2) + 1 = d)
          rw [hd_eq]; unfold chi4
          by_cases h4 : d % 4 = 1
          · rw [ite_eq_left h4, Int.cast_one]
            have hev : Even (d / 2) := ⟨d / 4, by omega⟩
            rw [hev.neg_one_pow]
          · rw [ite_eq_right h4, ite_eq_left (by omega : d % 4 = 3), Int.cast_neg, Int.cast_one]
            have hodd' : Odd (d / 2) := ⟨d / 4, by omega⟩
            rw [hodd'.neg_one_pow])
    rw [hsum_eq]
    have hb := abs_sum_chi4_div_sub_L4Const hM1
    have hK_lt : 1 / ((2 * k : ℕ) : ℝ) < ε := by
      have hpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
      rw [div_lt_iff₀ hpos]
      have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left K 1).trans hk
      have h1' := (div_lt_iff₀ hε).1 hK
      push_cast; nlinarith
    exact hb.trans_lt hK_lt
  exact tendsto_nhds_unique h2 h1

/-- Local `psiMod` average over units `(ℤ[i]/g)^*` for odd squarefree `g`. -/
def psiAvg (g : ℕ) : ℝ :=
  ∏ p ∈ g.primeFactors, (if p % 4 = 1 then -(1 : ℝ) / ((p : ℝ) - 1) else (1 : ℝ) / ((p : ℝ) + 1))

lemma psiAvg_one : psiAvg 1 = 1 := by simp [psiAvg]

lemma psiAvg_prime {p : ℕ} (hp : Nat.Prime p) :
    psiAvg p = if p % 4 = 1 then -(1 : ℝ) / ((p : ℝ) - 1) else (1 : ℝ) / ((p : ℝ) + 1) := by
  unfold psiAvg; rw [hp.primeFactors, Finset.prod_singleton]

lemma psiAvg_mul_of_coprime {g₁ g₂ : ℕ} (hcop : Nat.Coprime g₁ g₂) :
    psiAvg (g₁ * g₂) = psiAvg g₁ * psiAvg g₂ := by
  unfold psiAvg; rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors]


/-- Exact local Euler factor reciprocal:
`(1 + psiAvg p / φ(p)) * (∑_{k=0}^K hPrimePow p k / p^k) = 1 + O(1 / 2^K)` for odd prime `p`. -/
private lemma local_euler_factor_psiAvg {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (K : ℕ) (hK : 2 ≤ K) :
    |(1 + psiAvg p / (Nat.totient p : ℝ)) *
        (∑ k ∈ Finset.range (K + 1), (hPrimePow p k : ℝ) / (p : ℝ) ^ k) - 1| ≤
      4 * ((2 : ℝ) / (p : ℝ)) ^ K := by
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, hk⟩; have := hp.two_le; omega
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have htot : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub (by omega), Nat.cast_one]
  have hp_ne2 : p ≠ 2 := by omega
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨k, hk⟩; omega
  rcases h4 with hp1 | hp3_mod
  · -- p ≡ 1 mod 4: 1 + psiAvg p / φ(p) = (p * (p - 2)) / (p - 1)^2
    have hfac : 1 + psiAvg p / (Nat.totient p : ℝ) = ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 := by
      rw [psiAvg_prime hp, ite_eq_left hp1, htot]
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [this]; ring
    -- ∑_{k=0}^K hPrimePow p k / p^k = 1 + ∑_{k=2}^K 2^(k-2) / p^k = 1 + (1/p^2) * (1 - (2/p)^(K-1)) / (1 - 2/p)
    have hsum : ∑ k ∈ Finset.range (K + 1), (hPrimePow p k : ℝ) / (p : ℝ) ^ k =
        ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) -
          (1 / ((p : ℝ) * ((p : ℝ) - 2))) * ((2 : ℝ) / (p : ℝ)) ^ (K - 1) := by
      have hK_eq : K + 1 = (K - 1) + 2 := by omega
      rw [hK_eq, Finset.sum_range_succ', Finset.sum_range_succ']
      have h0 : (hPrimePow p 0 : ℝ) / (p : ℝ) ^ 0 = 1 := by simp [hPrimePow]
      have h1 : (hPrimePow p 1 : ℝ) / (p : ℝ) ^ 1 = 0 := by
        unfold hPrimePow; rw [ite_eq_right (by omega), ite_eq_right hp_ne2, ite_eq_right (by omega), ite_eq_left hp1, ite_eq_left rfl]; simp
      have htail : ∑ i ∈ Finset.range (K - 1), (hPrimePow p (i + 1 + 1) : ℝ) / (p : ℝ) ^ (i + 1 + 1) =
          (1 / (p : ℝ) ^ 2) * ∑ i ∈ Finset.range (K - 1), ((2 : ℝ) / (p : ℝ)) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hv : hPrimePow p (i + 1 + 1) = (2 : ℤ) ^ i := by
          unfold hPrimePow
          rw [ite_eq_right (by omega), ite_eq_right hp_ne2, ite_eq_right (by omega), ite_eq_left hp1,
            ite_eq_right (by omega), show i + 1 + 1 - 2 = i by omega]
        rw [hv, Int.cast_pow, Int.cast_ofNat, div_pow, pow_add, pow_add, pow_one]
        field_simp [show (p : ℝ) ≠ 0 by linarith]
      rw [h0, h1, htail, geom_sum_eq (by
        intro heq; have := congrArg (· * (p : ℝ)) heq
        rw [div_mul_cancel₀ _ (by linarith), one_mul] at this; linarith)]
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
      have hden : (2 : ℝ) / (p : ℝ) - 1 = -(((p : ℝ) - 2) / (p : ℝ)) := by field_simp [hp0]; ring
      rw [hden]; field_simp [hp0, hp2]; ring
    rw [hfac, hsum]
    have hdiff : ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 *
        (((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) -
          1 / ((p : ℝ) * ((p : ℝ) - 2)) * ((2 : ℝ) / (p : ℝ)) ^ (K - 1)) - 1 =
        -((1 / ((p : ℝ) - 1) ^ 2) * ((2 : ℝ) / (p : ℝ)) ^ (K - 1)) := by
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
    have hpow : ((2 : ℝ) / (p : ℝ)) ^ K = ((2 : ℝ) / (p : ℝ)) ^ (K - 1) * ((2 : ℝ) / (p : ℝ)) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
    rw [hpow]
    have hcoef : 1 / ((p : ℝ) - 1) ^ 2 ≤ 4 * ((2 : ℝ) / (p : ℝ)) := by
      rw [div_le_iff₀ (pow_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1) 2)]
      have : (p : ℝ) ≤ 2 * ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have h1 : (p : ℝ) * (4 * (2 / (p : ℝ)) * ((p : ℝ) - 1) ^ 2) = 8 * ((p : ℝ) - 1) ^ 2 := by field_simp [hp0.ne']; ring
      nlinarith
    have := mul_le_mul_of_nonneg_right hcoef (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / (p : ℝ)) (K - 1))
    linarith
  · -- p ≡ 3 mod 4: exact cancellation (error = 0!)
    have hfac : 1 + psiAvg p / (Nat.totient p : ℝ) = (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) := by
      rw [psiAvg_prime hp, ite_eq_right (by omega), htot]
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) + 1 ≠ 0 by linarith, show (p : ℝ) ^ 2 - 1 ≠ 0 by nlinarith]; ring
    have hsum : ∑ k ∈ Finset.range (K + 1), (hPrimePow p k : ℝ) / (p : ℝ) ^ k = ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 := by
      have hK_eq : K + 1 = (K - 2) + 3 := by omega
      rw [hK_eq, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ i ∈ Finset.range (K - 2), (hPrimePow p (i + 1 + 1 + 1) : ℝ) / (p : ℝ) ^ (i + 1 + 1 + 1) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          unfold hPrimePow; rw [ite_eq_right (by omega), ite_eq_right hp_ne2, ite_eq_left hp3_mod, ite_eq_right (by omega)]; simp
      have h0 : (hPrimePow p 0 : ℝ) / (p : ℝ) ^ 0 = 1 := by simp [hPrimePow]
      have h1 : (hPrimePow p 1 : ℝ) / (p : ℝ) ^ 1 = 0 := by
        unfold hPrimePow; rw [ite_eq_right (by omega), ite_eq_right hp_ne2, ite_eq_left hp3_mod, ite_eq_right (by omega)]; simp
      have h2 : (hPrimePow p 2 : ℝ) / (p : ℝ) ^ 2 = -(1 : ℝ) / (p : ℝ) ^ 2 := by
        unfold hPrimePow; rw [ite_eq_right (by omega), ite_eq_right hp_ne2, ite_eq_left hp3_mod, ite_eq_left rfl]; simp
      rw [hrest, h0, h1, h2]; field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
    rw [hfac, hsum]
    have hmul : (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) * (((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2) - 1 = 0 := by
      have hp2ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [show (p : ℝ) ≠ 0 by linarith, hp2ne]
      ring
    rw [hmul, abs_zero]; positivity

set_option maxHeartbeats 600000 in
/-- **Exact Truncated Euler Product Identity**:
`|(8 / Real.pi) * (∑ g ∈ oddSqfUpTo G₀, psiAvg g / φ(g)) - 1 / C2Const| ≤ 300000 / G₀^(1/4)`. -/
theorem euler_prod_psiAvg_approx {G₀ : ℕ} (hG₀ : 24 ≤ G₀) :
    |(8 / Real.pi) * (∑ g ∈ oddSqfUpTo G₀, psiAvg g / (Nat.totient g : ℝ)) - 1 / C2Const| ≤
      300000 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by
  -- Set P_odd = odd primes ≤ G₀, P_all = primes ≤ G₀, K = G₀
  let P_odd : Finset ℕ := (Finset.Icc 3 G₀).filter Nat.Prime
  let P_all : Finset ℕ := insert 2 P_odd
  have hPodd_pr : ∀ p ∈ P_odd, Nat.Prime p := fun p hp => (Finset.mem_filter.1 hp).2
  have hPodd_odd : ∀ p ∈ P_odd, Odd p := fun p hp =>
    (hPodd_pr p hp).odd_of_ne_two (by have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1; omega)
  have h2_not : 2 ∉ P_odd := fun h => by have := (Finset.mem_Icc.1 (Finset.mem_filter.1 h).1).1; omega
  have hPall_pr : ∀ p ∈ P_all, Nat.Prime p := fun p hp => by
    rcases Finset.mem_insert.1 hp with rfl | h; exacts [Nat.prime_two, hPodd_pr p h]
  -- Product over P_odd of (1 + psiAvg p / φ(p)) equals ∑_{g ∈ sqfSmooth P_odd} psiAvg g / φ(g)
  let ProdPsi : ℝ := ∏ p ∈ P_odd, (1 + psiAvg p / (Nat.totient p : ℝ))
  let ProdH : ℝ := (1 / 2 : ℝ) * ∏ p ∈ P_odd, ∑ k ∈ Finset.range (G₀ + 1), (hPrimePow p k : ℝ) / (p : ℝ) ^ k
  -- Step 1: |ProdPsi - ∑_{g ∈ oddSqfUpTo G₀} psiAvg g / φ(g)| ≤ 64 / √G₀
  have hProdPsi_eq : ProdPsi = ∑ T ∈ P_odd.powerset, psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ) := by
    dsimp [ProdPsi]
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT_sub : T ⊆ P_odd := Finset.mem_powerset.1 hT
    -- Prove by induction on T that ∏ p ∈ T, psiAvg p / φ(p) = psiAvg (∏ T) / φ(∏ T)
    clear hT; revert hT_sub
    induction T using Finset.induction_on with
    | empty => intro _; simp [psiAvg_one]
    | @insert p T hpT ih =>
      intro hT_sub
      have hp_pr := hPodd_pr p (hT_sub (Finset.mem_insert_self p T))
      have hT_sub' : T ⊆ P_odd := fun q hq => hT_sub (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
        Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp_pr (hPodd_pr q (hT_sub' hq))).2 (fun heq => hpT (heq ▸ hq))
      rw [Finset.prod_insert hpT, Finset.prod_insert hpT, ih hT_sub', psiAvg_mul_of_coprime hcop,
        Nat.totient_mul hcop, Nat.cast_mul]; ring
  have hPsi_diff : |ProdPsi - ∑ g ∈ oddSqfUpTo G₀, psiAvg g / (Nat.totient g : ℝ)| ≤ 64 / Real.sqrt (G₀ : ℝ) := by
    rw [hProdPsi_eq]
    -- Split P_odd.powerset into (∏ T ≤ G₀) ↔ oddSqfUpTo G₀, and (∏ T > G₀)
    have hsplit : ∑ T ∈ P_odd.powerset, psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ) =
        (∑ T ∈ P_odd.powerset.filter (fun T => ∏ p ∈ T, p ≤ G₀), psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ)) +
        ∑ T ∈ P_odd.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ G₀), psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hlow_eq : ∑ T ∈ P_odd.powerset.filter (fun T => ∏ p ∈ T, p ≤ G₀),
          psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ) =
        ∑ g ∈ oddSqfUpTo G₀, psiAvg g / (Nat.totient g : ℝ) := by
      refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro T hT
        rcases Finset.mem_filter.1 hT with ⟨hTP, hle⟩
        have hsub := Finset.mem_powerset.1 hTP
        have hpos : 1 ≤ ∏ p ∈ T, p := Finset.one_le_prod fun p hp => (hPodd_pr p (hsub hp)).one_le
        have hodd : Odd (∏ p ∈ T, p) := by
          clear hT hTP hle hpos; revert hsub
          induction T using Finset.induction_on with
          | empty => intro _; exact odd_one
          | @insert p T hp ih =>
            intro hsub
            rw [Finset.prod_insert hp]
            exact (hPodd_odd p (hsub (Finset.mem_insert_self p T))).mul (ih fun q hq => hsub (Finset.mem_insert_of_mem hq))
        have hsqf : Squarefree (∏ p ∈ T, p) := by
          clear hT hTP hle hpos hodd; revert hsub
          induction T using Finset.induction_on with
          | empty => intro _; exact squarefree_one
          | @insert p T hp ih =>
            intro hsub
            have hp_pr := hPodd_pr p (hsub (Finset.mem_insert_self p T))
            have hsub' : T ⊆ P_odd := fun q hq => hsub (Finset.mem_insert_of_mem hq)
            have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
              Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp_pr (hPodd_pr q (hsub' hq))).2 (fun heq => hp (heq ▸ hq))
            rw [Finset.prod_insert hp]
            exact (Nat.squarefree_mul hcop).2 ⟨hp_pr.squarefree, ih hsub'⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpos, hle⟩, hodd, hsqf⟩
      · intro T1 hT1 T2 hT2 heq
        have hpf : ∀ T ∈ P_odd.powerset, (∏ p ∈ T, p).primeFactors = T := fun T hT => by
          have hsub := Finset.mem_powerset.1 hT
          clear hT; revert hsub
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | @insert p T hp ih =>
            intro hsub
            have hp_pr := hPodd_pr p (hsub (Finset.mem_insert_self p T))
            have hsub' : T ⊆ P_odd := fun q hq => hsub (Finset.mem_insert_of_mem hq)
            have hposT : (∏ q ∈ T, q) ≠ 0 := (Finset.prod_pos fun q hq => (hPodd_pr q (hsub' hq)).pos).ne'
            rw [Finset.prod_insert hp, Nat.primeFactors_mul hp_pr.ne_zero hposT, hp_pr.primeFactors,
              ih hsub', Finset.singleton_union]
        rw [← hpf T1 (Finset.mem_filter.1 hT1).1, ← hpf T2 (Finset.mem_filter.1 hT2).1, heq]
      · intro g hg
        rcases Finset.mem_filter.1 hg with ⟨hgI, hodd, hsqf⟩
        rcases Finset.mem_Icc.1 hgI with ⟨hg1, hgG⟩
        refine ⟨g.primeFactors, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun p hp => ?_, ?_⟩,
          Nat.prod_primeFactors_of_squarefree hsqf⟩
        · have hpr := Nat.prime_of_mem_primeFactors hp
          have hp_odd := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
          have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, hk⟩; have := hpr.two_le; omega
          exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp3, (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hgG⟩, hpr⟩
        · rw [Nat.prod_primeFactors_of_squarefree hsqf]; exact hgG
    rw [hsplit, hlow_eq, add_sub_cancel_left]
    -- Bound tail ∑_{∏ T > G₀} |psiAvg (∏ T) / φ(∏ T)| ≤ (1 / √G₀) * ∑_{g ≥ 1} |psiAvg g / φ(g)| * √g ≤ 64 / √G₀
    -- Wait: simpler! ∏_{p ∈ P_odd} (1 + |psiAvg p / φ(p)| * √p) ≤ exp(∑_{p ≥ 3} 4 / p^(3/2)) ≤ 64!
    have htail_bd : |∑ T ∈ P_odd.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ G₀),
          psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ)| ≤
        (1 / Real.sqrt (G₀ : ℝ)) * ∑ T ∈ P_odd.powerset,
          |psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ)| * Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) := by
      calc _ ≤ ∑ T ∈ P_odd.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ G₀),
              |psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ T ∈ P_odd.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ G₀),
              (1 / Real.sqrt (G₀ : ℝ)) *
                (|psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ)| * Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hgt : G₀ < ∏ p ∈ T, p := Nat.lt_of_not_ge (Finset.mem_filter.1 hT).2
            have hrt_le : Real.sqrt (G₀ : ℝ) ≤ Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast hgt.le)
            have hrt_pos : 0 < Real.sqrt (G₀ : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < G₀))
            have hratio : 1 ≤ Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) / Real.sqrt (G₀ : ℝ) :=
              (one_le_div hrt_pos).2 hrt_le
            calc |psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ)|
                ≤ |psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ)| *
                    (Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) / Real.sqrt (G₀ : ℝ)) :=
                  le_mul_of_one_le_right (abs_nonneg _) hratio
              _ = (1 / Real.sqrt (G₀ : ℝ)) *
                    (|psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ)| * Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ)) := by ring
        _ = (1 / Real.sqrt (G₀ : ℝ)) * ∑ T ∈ P_odd.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ G₀),
              |psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ)| * Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)) (by positivity)
    have hprod_sqrt : ∑ T ∈ P_odd.powerset,
          |psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ)| * Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) ≤ 64 := by
      have heq_p : ∑ T ∈ P_odd.powerset,
            |psiAvg (∏ p ∈ T, p) / (Nat.totient (∏ p ∈ T, p) : ℝ)| * Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) =
          ∏ p ∈ P_odd, (1 + |psiAvg p / (Nat.totient p : ℝ)| * Real.sqrt (p : ℝ)) := by
        rw [Finset.prod_one_add]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hsub := Finset.mem_powerset.1 hT
        clear hT; revert hsub
        induction T using Finset.induction_on with
        | empty => intro _; simp [psiAvg_one]
        | @insert p T hp ih =>
          intro hsub
          have hp_pr := hPodd_pr p (hsub (Finset.mem_insert_self p T))
          have hsub' : T ⊆ P_odd := fun q hq => hsub (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
            Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp_pr (hPodd_pr q (hsub' hq))).2 (fun heq => hp (heq ▸ hq))
          rw [Finset.prod_insert hp, Finset.prod_insert hp, psiAvg_mul_of_coprime hcop,
            Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
            mul_div_mul_comm, abs_mul, ← ih hsub']; ring
      rw [heq_p]
      have hterm : ∀ p ∈ P_odd,
          1 + |psiAvg p / (Nat.totient p : ℝ)| * Real.sqrt (p : ℝ) ≤ Real.exp ((9 / 4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2))) := fun p hp => by
        have hpr := hPodd_pr p hp
        have hp3 : 3 ≤ p := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have htot : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by rw [Nat.totient_prime hpr, Nat.cast_sub (by omega), Nat.cast_one]
        have habs : |psiAvg p / (Nat.totient p : ℝ)| ≤ (9 / 4 : ℝ) / (p : ℝ) ^ 2 := by
          rw [abs_div, abs_of_pos (by exact_mod_cast Nat.totient_pos.2 hpr.pos : (0 : ℝ) < (Nat.totient p : ℝ)), htot, psiAvg_prime hpr]
          have h1 : |(if p % 4 = 1 then -(1 : ℝ) / ((p : ℝ) - 1) else 1 / ((p : ℝ) + 1))| ≤ 1 / ((p : ℝ) - 1) := by
            split_ifs
            · rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith)]
            · rw [abs_div, abs_one, abs_of_pos (by linarith)]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
          calc _ ≤ (1 / ((p : ℝ) - 1)) / ((p : ℝ) - 1) := div_le_div_of_nonneg_right h1 (by linarith)
            _ = 1 / ((p : ℝ) - 1) ^ 2 := by rw [div_div, sq]
            _ ≤ (9 / 4 : ℝ) / (p : ℝ) ^ 2 := by
              rw [div_le_div_iff₀ (pow_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1) 2) (by positivity)]; nlinarith
        have h32 : Real.sqrt (p : ℝ) / (p : ℝ) ^ 2 = 1 / ((p : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_sub (by linarith),
            show (1 : ℝ) / 2 - (2 : ℕ) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg (by linarith), one_div]
        have hmul : |psiAvg p / (Nat.totient p : ℝ)| * Real.sqrt (p : ℝ) ≤ (9 / 4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2)) := by
          calc _ ≤ ((9 / 4 : ℝ) / (p : ℝ) ^ 2) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_right habs (Real.sqrt_nonneg _)
            _ = (9 / 4 : ℝ) * (Real.sqrt (p : ℝ) / (p : ℝ) ^ 2) := by ring
            _ = (9 / 4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2)) := by rw [h32]; ring
        linarith [Real.add_one_le_exp ((9 / 4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2)))]
      calc ∏ p ∈ P_odd, (1 + |psiAvg p / (Nat.totient p : ℝ)| * Real.sqrt (p : ℝ))
          ≤ ∏ p ∈ P_odd, Real.exp ((9 / 4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2))) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) hterm
        _ = Real.exp (∑ p ∈ P_odd, (9 / 4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2))) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp 4 := by
            refine Real.exp_le_exp.2 ?_
            have hsum_32 : ∑ n ∈ Finset.Icc 3 G₀, (1 : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2)) ≤ 2 / Real.sqrt 2 := by
              have hterm' : ∀ n ∈ Finset.Icc 3 G₀,
                  (1 : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2)) ≤ 2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) := fun n hn => by
                have hn3 : 3 ≤ n := (Finset.mem_Icc.1 hn).1
                have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
                have hn1p : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
                have hs1 := Real.sqrt_pos.2 hn1p; have hs2 := Real.sqrt_pos.2 hnp
                have hsqd : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = 1 := by
                  rw [Real.sq_sqrt hnp.le, Real.sq_sqrt hn1p.le, Nat.cast_sub (by omega : 1 ≤ n)]; simp
                have hrew : 2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) =
                    2 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
                  field_simp [hs1.ne', hs2.ne', (by positivity : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0)]
                  nlinarith [hsqd]
                rw [hrew, show (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hnp.le (by norm_num)]; norm_num]
                have hs_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
                  Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n - 1 ≤ n))
                have hden : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
                    (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
                  have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
                    calc _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hs_le hs2.le
                      _ = (n : ℝ) := Real.mul_self_sqrt hnp.le
                  nlinarith
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hden]
              have htele : ∀ K : ℕ, 2 ≤ K → ∑ n ∈ Finset.Icc 3 K, (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) =
                  2 / Real.sqrt 2 - 2 / Real.sqrt (K : ℝ) := fun K hK => by
                induction K, hK using Nat.le_induction with
                | base => simp
                | succ K hK ih =>
                  rw [show Finset.Icc 3 (K + 1) = insert (K + 1) (Finset.Icc 3 K) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel]; ring
              calc _ ≤ ∑ n ∈ Finset.Icc 3 G₀, (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) := Finset.sum_le_sum hterm'
                _ = 2 / Real.sqrt 2 - 2 / Real.sqrt (G₀ : ℝ) := htele G₀ (by omega)
                _ ≤ 2 / Real.sqrt 2 := by linarith [show 0 ≤ 2 / Real.sqrt (G₀ : ℝ) by positivity]
            have hrt2 : (14 : ℝ) / 10 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
            have hinv : 2 / Real.sqrt 2 ≤ 15 / 10 := by rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]; linarith
            calc ∑ p ∈ P_odd, (9 / 4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2))
                ≤ ∑ n ∈ Finset.Icc 3 G₀, (9 / 4 : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
              _ = (9 / 4 : ℝ) * ∑ n ∈ Finset.Icc 3 G₀, (1 : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2)) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ ≤ (9 / 4 : ℝ) * (15 / 10) := mul_le_mul_of_nonneg_left (hsum_32.trans hinv) (by norm_num)
              _ ≤ 4 := by norm_num
        _ ≤ 64 := by
            have he1 : Real.exp 1 ≤ (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
            have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
            rw [he4]
            exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 4).trans (by norm_num)
    exact htail_bd.trans ((mul_le_mul_of_nonneg_left hprod_sqrt (by positivity)).trans_eq (by ring))
  -- Step 2: |ProdPsi * ProdH - 1 / 2| ≤ 1 / G₀ (from local_euler_factor_psiAvg!)
  have hProd_mul : |ProdPsi * ProdH - 1 / 2| ≤ 1 / (G₀ : ℝ) := by
    have heq : ProdPsi * ProdH =
        (1 / 2 : ℝ) * ∏ p ∈ P_odd,
          ((1 + psiAvg p / (Nat.totient p : ℝ)) *
            ∑ k ∈ Finset.range (G₀ + 1), (hPrimePow p k : ℝ) / (p : ℝ) ^ k) := by
      dsimp [ProdPsi, ProdH]; rw [mul_left_comm, ← Finset.prod_mul_distrib]
    rw [heq]
    have hfact_close : ∀ p ∈ P_odd,
        |(1 + psiAvg p / (Nat.totient p : ℝ)) *
          (∑ k ∈ Finset.range (G₀ + 1), (hPrimePow p k : ℝ) / (p : ℝ) ^ k) - 1| ≤
          4 * ((2 : ℝ) / 3) ^ G₀ := fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1
      refine (local_euler_factor_psiAvg (hPodd_pr p hp) (hPodd_odd p hp) G₀ (by omega)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp3) G₀) (by norm_num)
    -- Helper: |∏_{i ∈ S} a_i - 1| ≤ (1 + δ)^|S| - 1 ≤ 2 * |S| * δ when |a_i - 1| ≤ δ and |S| * δ ≤ 1/2
    have hprod_pert : ∀ (S : Finset ℕ) (f : ℕ → ℝ) (δ : ℝ), 0 ≤ δ → (S.card : ℝ) * δ ≤ 1 / 2 →
        (∀ x ∈ S, |f x - 1| ≤ δ) → |∏ x ∈ S, f x - 1| ≤ 2 * (S.card : ℝ) * δ := fun S f δ hδ hSδ hf => by
      have hgen : ∀ (T : Finset ℕ), T ⊆ S → |∏ x ∈ T, f x - 1| ≤ (1 + δ) ^ T.card - 1 := fun T hT => by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert x T hx ih =>
          rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
          have hx1 := hf x (hT (Finset.mem_insert_self x T))
          have hT1 := ih (fun y hy => hT (Finset.mem_insert_of_mem hy))
          have hfx_le : |f x| ≤ 1 + δ := by
            have := abs_add_le (f x - 1) 1; rw [sub_add_cancel, abs_one] at this; linarith
          have hrew : f x * ∏ y ∈ T, f y - 1 = f x * (∏ y ∈ T, f y - 1) + (f x - 1) := by ring
          rw [hrew]
          calc |f x * (∏ y ∈ T, f y - 1) + (f x - 1)|
              ≤ |f x| * |∏ y ∈ T, f y - 1| + |f x - 1| := by rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ (1 + δ) * ((1 + δ) ^ T.card - 1) + δ :=
                (add_le_add (mul_le_mul hfx_le hT1 (abs_nonneg _) (by linarith)) hx1)
            _ = (1 + δ) * (1 + δ) ^ T.card - 1 := by ring
      have h1 := hgen S Finset.Subset.rfl
      have h2 : (1 + δ) ^ S.card - 1 ≤ Real.exp ((S.card : ℝ) * δ) - 1 := by
        have : (1 + δ) ^ S.card ≤ (Real.exp δ) ^ S.card := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) _
        rw [← Real.exp_nat_mul] at this; linarith
      have h3 : Real.exp ((S.card : ℝ) * δ) - 1 ≤ 2 * ((S.card : ℝ) * δ) := by
        have ht : (S.card : ℝ) * δ ≤ 1 / 2 := hSδ
        have hnn : 0 ≤ (S.card : ℝ) * δ := by positivity
        have h1 : Real.exp ((S.card : ℝ) * δ) ≤ (1 - (S.card : ℝ) * δ)⁻¹ := by
          have := Real.add_one_le_exp (-((S.card : ℝ) * δ))
          have hpos : 0 < 1 - (S.card : ℝ) * δ := by linarith
          rw [Real.exp_neg] at this
          exact (le_inv_comm₀ hpos (Real.exp_pos _)).1 (by linarith)
        have h2 : (1 - (S.card : ℝ) * δ)⁻¹ - 1 ≤ 2 * ((S.card : ℝ) * δ) := by
          have hpos : 0 < 1 - (S.card : ℝ) * δ := by linarith
          rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]; nlinarith
        linarith
      linarith
    -- For G₀ ≥ 24, G₀^2 * (4 * (2/3)^G₀) ≤ 1/2!
    have hgeom_small : (G₀ : ℝ) ^ 2 * (4 * ((2 : ℝ) / 3) ^ G₀) ≤ 1 / 2 := by
      have haux : ∀ n : ℕ, 24 ≤ n → (n : ℝ) ^ 2 * (4 * ((2 : ℝ) / 3) ^ n) ≤ 1 / 2 := fun n hn => by
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hkR : (24 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hratio : (((k + 1 : ℕ) : ℝ) ^ 2) * ((2 : ℝ) / 3) ≤ (k : ℝ) ^ 2 := by
            push_cast; nlinarith
          calc (((k + 1 : ℕ) : ℝ) ^ 2) * (4 * ((2 : ℝ) / 3) ^ (k + 1))
              = ((((k + 1 : ℕ) : ℝ) ^ 2) * ((2 : ℝ) / 3)) * (4 * ((2 : ℝ) / 3) ^ k) := by rw [pow_succ]; ring
            _ ≤ (k : ℝ) ^ 2 * (4 * ((2 : ℝ) / 3) ^ k) := mul_le_mul_of_nonneg_right hratio (by positivity)
            _ ≤ 1 / 2 := ih
      exact haux G₀ hG₀
    have hcard_le : (P_odd.card : ℝ) ≤ (G₀ : ℝ) := by
      have : P_odd.card ≤ G₀ := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast this
    have hG0_pos : (0 : ℝ) < (G₀ : ℝ) := by exact_mod_cast (by omega : 0 < G₀)
    have hSδ : (P_odd.card : ℝ) * (4 * ((2 : ℝ) / 3) ^ G₀) ≤ 1 / 2 := by
      have : (P_odd.card : ℝ) ≤ (G₀ : ℝ) ^ 2 := hcard_le.trans (by nlinarith [show (1 : ℝ) ≤ (G₀ : ℝ) by exact_mod_cast (by omega : 1 ≤ G₀)])
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans hgeom_small
    set f_p : ℕ → ℝ := fun p => (1 + psiAvg p / (Nat.totient p : ℝ)) *
      ∑ k ∈ Finset.range (G₀ + 1), (hPrimePow p k : ℝ) / (p : ℝ) ^ k
    have hp := hprod_pert P_odd f_p (4 * ((2 : ℝ) / 3) ^ G₀) (by positivity) hSδ hfact_close
    have hrew : (1 / 2 : ℝ) * (∏ p ∈ P_odd, f_p p) - 1 / 2 = (1 / 2 : ℝ) * ((∏ p ∈ P_odd, f_p p) - 1) := by ring
    change |(1 / 2 : ℝ) * (∏ p ∈ P_odd, f_p p) - 1 / 2| ≤ _
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |∏ p ∈ P_odd, f_p p - 1|
        ≤ (1 / 2 : ℝ) * (2 * (P_odd.card : ℝ) * (4 * ((2 : ℝ) / 3) ^ G₀)) := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ (G₀ : ℝ) * (4 * ((2 : ℝ) / 3) ^ G₀) := by
          rw [show (1 / 2 : ℝ) * (2 * (P_odd.card : ℝ) * (4 * ((2 : ℝ) / 3) ^ G₀)) =
            (P_odd.card : ℝ) * (4 * ((2 : ℝ) / 3) ^ G₀) by ring]
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ((G₀ : ℝ) ^ 2 * (4 * ((2 : ℝ) / 3) ^ G₀)) / (G₀ : ℝ) := by field_simp [hG0_pos.ne']
      _ ≤ (1 / 2 : ℝ) / (G₀ : ℝ) := div_le_div_of_nonneg_right hgeom_small hG0_pos.le
      _ ≤ 1 / (G₀ : ℝ) := by rw [div_le_div_iff_of_pos_right hG0_pos]; norm_num
  -- Step 3: |ProdH - H1Const| ≤ 2000 / G₀^(1/4) (using smoothSet + abs_HPart_sub_H1Const_le!)
  have hProdH_eq : ProdH = ∑ m ∈ smoothSet P_all G₀, (hConv m : ℝ) / (m : ℝ) := by
    have h2_sum : ∑ k ∈ Finset.range (G₀ + 1), (hPrimePow 2 k : ℝ) / (2 : ℝ) ^ k = 1 / 2 := by
      have hG_eq : G₀ + 1 = (G₀ - 1) + 2 := by omega
      rw [hG_eq, Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ i ∈ Finset.range (G₀ - 1), (hPrimePow 2 (i + 1 + 1) : ℝ) / (2 : ℝ) ^ (i + 1 + 1) = 0 :=
        Finset.sum_eq_zero fun i _ => by unfold hPrimePow; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]; simp
      rw [hrest, zero_add]; unfold hPrimePow; norm_num
    have hprod_all : ProdH = ∏ p ∈ P_all, ∑ k ∈ Finset.range (G₀ + 1), (hPrimePow p k : ℝ) / (p : ℝ) ^ k := by
      dsimp only [ProdH, P_all]; rw [Finset.prod_insert h2_not, Nat.cast_ofNat, h2_sum]
    rw [hprod_all]
    -- Expand Euler product over smoothSet P_all G₀ using induction on P_all
    have heuler : ∀ (P : Finset ℕ), (∀ q ∈ P, Nat.Prime q) →
        (∏ q ∈ P, ∑ k ∈ Finset.range (G₀ + 1), (hPrimePow q k : ℝ) / (q : ℝ) ^ k) =
        ∑ m ∈ smoothSet P G₀, (hConv m : ℝ) / (m : ℝ) := fun P hP => by
      induction P using Finset.induction_on with
      | empty =>
        have hem : smoothSet ∅ G₀ = {1} := by
          ext m; simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc, Finset.prod_empty, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, _⟩; omega
          · rintro rfl; simp
        rw [Finset.prod_empty, hem, Finset.sum_singleton, hConv_one]; norm_num
      | @insert q P hqP ih =>
        have hq := hP q (Finset.mem_insert_self q P)
        have hP' : ∀ r ∈ P, Nat.Prime r := fun r hr => hP r (Finset.mem_insert_of_mem hr)
        rw [Finset.prod_insert hqP, ih hP', Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_bij (fun km _ => q ^ km.1 * km.2) ?_ ?_ ?_ ?_
        · intro km hkm
          rcases Finset.mem_product.1 hkm with ⟨hk, hm⟩
          have hk' : km.1 < G₀ + 1 := Finset.mem_range.1 hk
          rcases Finset.mem_filter.1 hm with ⟨hmI, hmpf, hmexp⟩
          have hm1 : 1 ≤ km.2 := (Finset.mem_Icc.1 hmI).1
          have hqnd : ¬ q ∣ km.2 := fun hd => hqP (hmpf q (Nat.mem_primeFactors.2 ⟨hq, hd, by omega⟩))
          have hpf_m : ∀ r ∈ (q ^ km.1 * km.2).primeFactors, r ∈ insert q P := fun r hr => by
            rw [Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) (by omega)] at hr
            rcases Finset.mem_union.1 hr with h1 | h2
            · by_cases hk0 : km.1 = 0
              · rw [hk0, pow_zero] at h1; simp at h1
              · rw [Nat.primeFactors_pow q hk0, hq.primeFactors, Finset.mem_singleton] at h1
                rw [h1]; exact Finset.mem_insert_self q P
            · exact Finset.mem_insert_of_mem (hmpf r h2)
          have hexp_m : ∀ r ∈ insert q P, (q ^ km.1 * km.2).factorization r ≤ G₀ := fun r hr => by
            rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (by omega), Finsupp.add_apply, hq.factorization_pow]
            rcases Finset.mem_insert.1 hr with rfl | hrP
            · rw [Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hqnd]; omega
            · have hne : r ≠ q := fun h => hqP (h ▸ hrP)
              rw [Finsupp.single_eq_of_ne hne, zero_add]; exact hmexp r hrP
          refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.mul_pos (pow_pos hq.pos _) hm1, ?_⟩, hpf_m, hexp_m⟩
          rw [Finset.prod_insert hqP]
          exact Nat.mul_le_mul (Nat.pow_le_pow_right hq.pos (by omega)) (Finset.mem_Icc.1 hmI).2
        · intro x hx y hy hxy
          rcases Finset.mem_product.1 hx with ⟨_, hmx⟩
          rcases Finset.mem_product.1 hy with ⟨_, hmy⟩
          have hx1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hmx).1).1
          have hy1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hmy).1).1
          have hqx : ¬ q ∣ x.2 := fun hd => hqP ((Finset.mem_filter.1 hmx).2.1 q (Nat.mem_primeFactors.2 ⟨hq, hd, by omega⟩))
          have hqy : ¬ q ∣ y.2 := fun hd => hqP ((Finset.mem_filter.1 hmy).2.1 q (Nat.mem_primeFactors.2 ⟨hq, hd, by omega⟩))
          have hfx : (q ^ x.1 * x.2).factorization q = x.1 := by
            rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (by omega), Finsupp.add_apply,
              hq.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hqx, add_zero]
          have hfy : (q ^ y.1 * y.2).factorization q = y.1 := by
            rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (by omega), Finsupp.add_apply,
              hq.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hqy, add_zero]
          have hk : x.1 = y.1 := by rw [← hfx, hxy, hfy]
          exact Prod.ext hk (mul_left_cancel₀ (pow_ne_zero x.1 hq.ne_zero) (hk ▸ hxy))
        · intro m hm
          rcases Finset.mem_filter.1 hm with ⟨hmI, hmpf, hmexp⟩
          have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hmI).1
          set k := m.factorization q
          set n := m / q ^ k
          have hmn : q ^ k * n = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m q)
          have hn1 : 1 ≤ n := by
            by_contra h
            have hn0 : n = 0 := Nat.eq_zero_of_not_pos (by omega)
            rw [hn0, mul_zero] at hmn; omega
          have hqn : ¬ q ∣ n := hq.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hq (by omega))
          have hnpf : ∀ r ∈ n.primeFactors, r ∈ P := fun r hr => by
            have hrm : r ∈ m.primeFactors := by
              rw [← hmn, Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) (by omega)]; exact Finset.mem_union_right _ hr
            rcases Finset.mem_insert.1 (hmpf r hrm) with rfl | hrP
            · exact absurd (Nat.dvd_of_mem_primeFactors hr) hqn
            · exact hrP
          have hnexp : ∀ r ∈ P, n.factorization r ≤ G₀ := fun r hrP => by
            have hfac : m.factorization r = (q ^ k).factorization r + n.factorization r := by
              rw [← hmn, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (by omega), Finsupp.add_apply]
            have hne : r ≠ q := fun h => hqP (h ▸ hrP)
            rw [hq.factorization_pow, Finsupp.single_eq_of_ne hne, zero_add] at hfac
            rw [← hfac]; exact hmexp r (Finset.mem_insert_of_mem hrP)
          have hn_le : n ≤ ∏ r ∈ P, r ^ G₀ := by
            have hprod_n : n = ∏ r ∈ n.primeFactors, r ^ (n.factorization r) := by
              have h := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
              rw [Finsupp.prod, Nat.support_factorization] at h; exact h.symm
            rw [hprod_n]
            calc ∏ r ∈ n.primeFactors, r ^ (n.factorization r)
                ≤ ∏ r ∈ n.primeFactors, r ^ G₀ := Finset.prod_le_prod fun r hr => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos (hnexp r (hnpf r hr))
              _ ≤ ∏ r ∈ P, r ^ G₀ := Finset.prod_le_prod_of_subset_of_one_le hnpf fun r hr _ => one_le_pow₀ (hP' r hr).one_le
          refine ⟨(k, n), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hmexp q (Finset.mem_insert_self q P))),
            Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hn1, hn_le⟩, hnpf, hnexp⟩⟩, hmn⟩
        · intro km hkm
          rcases Finset.mem_product.1 hkm with ⟨_, hm⟩
          have hm1 : 1 ≤ km.2 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
          have hqnd : ¬ q ∣ km.2 := fun hd => hqP ((Finset.mem_filter.1 hm).2.1 q (Nat.mem_primeFactors.2 ⟨hq, hd, by omega⟩))
          rw [hConv_mul_of_coprime ((hq.coprime_iff_not_dvd.2 hqnd).pow_left _), hConv_prime_pow hq,
            Int.cast_mul, Nat.cast_mul, Nat.cast_pow]; ring
    exact heuler P_all hPall_pr
  have hProdH_diff : |ProdH - H1Const| ≤ 2000 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by
    have hIcc_sub : Finset.Icc 1 G₀ ⊆ smoothSet P_all G₀ := fun m hm => by
      rcases Finset.mem_Icc.1 hm with ⟨hm1, hmG⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hm1, ?_⟩, ?_, ?_⟩
      · have hprod_m : m = ∏ r ∈ m.primeFactors, r ^ (m.factorization r) := by
          have h := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
          rw [Finsupp.prod, Nat.support_factorization] at h; exact h.symm
        have hpf : ∀ r ∈ m.primeFactors, r ∈ P_all := fun r hr => by
          have hpr := Nat.prime_of_mem_primeFactors hr
          by_cases hr2 : r = 2
          · subst hr2; exact Finset.mem_insert_self 2 P_odd
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_Icc.2
              ⟨by have := hpr.two_le; omega, (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr)).trans hmG⟩, hpr⟩)
        have hexp : ∀ r ∈ m.primeFactors, m.factorization r ≤ G₀ := fun r hr => by
          have hpr := Nat.prime_of_mem_primeFactors hr
          have hpow : r ^ (m.factorization r) ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m r)
          have hlt : m.factorization r < 2 ^ (m.factorization r) := Nat.lt_two_pow_self
          have h2r : 2 ^ (m.factorization r) ≤ r ^ (m.factorization r) := Nat.pow_le_pow_left hpr.two_le _
          omega
        rw [hprod_m]
        calc ∏ r ∈ m.primeFactors, r ^ (m.factorization r)
            ≤ ∏ r ∈ m.primeFactors, r ^ G₀ := Finset.prod_le_prod fun r hr => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos (hexp r hr)
          _ ≤ ∏ r ∈ P_all, r ^ G₀ := Finset.prod_le_prod_of_subset_of_one_le hpf fun r hr _ => one_le_pow₀ (hPall_pr r hr).one_le
      · intro r hr; have hpr := Nat.prime_of_mem_primeFactors hr
        by_cases hr2 : r = 2
        · subst hr2; exact Finset.mem_insert_self 2 P_odd
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_Icc.2
            ⟨by have := hpr.two_le; omega, (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr)).trans hmG⟩, hpr⟩)
      · intro r hr
        have hpr := hPall_pr r hr
        have hpow : r ^ (m.factorization r) ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m r)
        have hlt : m.factorization r < 2 ^ (m.factorization r) := Nat.lt_two_pow_self
        have h2r : 2 ^ (m.factorization r) ≤ r ^ (m.factorization r) := Nat.pow_le_pow_left hpr.two_le _
        omega
    have hdiff_HPart : |ProdH - HPart G₀| ≤ 1000 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [hProdH_eq, HPart, ← Finset.sum_sdiff_eq_sub hIcc_sub]
      let M_top : ℕ := ∏ r ∈ P_all, r ^ G₀
      have hsub_top : smoothSet P_all G₀ \ Finset.Icc 1 G₀ ⊆ Finset.Icc 1 M_top := fun m hm =>
        (Finset.mem_filter.1 (Finset.mem_sdiff.1 hm).1).1
      have hG0p : (0 : ℝ) < (G₀ : ℝ) := by exact_mod_cast (by omega : 0 < G₀)
      calc |∑ m ∈ smoothSet P_all G₀ \ Finset.Icc 1 G₀, (hConv m : ℝ) / (m : ℝ)|
          ≤ ∑ m ∈ smoothSet P_all G₀ \ Finset.Icc 1 G₀, |(hConv m : ℝ) / (m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ smoothSet P_all G₀ \ Finset.Icc 1 G₀,
              (1 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4))) * (|(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4))) := by
            refine Finset.sum_le_sum fun m hm => ?_
            rcases Finset.mem_sdiff.1 hm with ⟨hmS, hmNot⟩
            have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 hmS).1).1
            have hm_gt : G₀ < m := by by_contra h; push Not at h; exact hmNot (Finset.mem_Icc.2 ⟨hm1, h⟩)
            have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hsplit : (m : ℝ) = (m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_add hmp]; norm_num
            rw [abs_div, abs_of_pos hmp]
            calc |(hConv m : ℝ)| / (m : ℝ)
                = (1 / ((m : ℝ) ^ ((1 : ℝ) / 4))) * (|(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4))) := by
                  rw [div_mul_div_comm, one_mul, ← hsplit]
              _ ≤ (1 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4))) * (|(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4))) :=
                  mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hG0p _)
                    (Real.rpow_le_rpow hG0p.le (by exact_mod_cast hm_gt.le) (by norm_num))) (by positivity)
        _ = (1 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4))) * ∑ m ∈ smoothSet P_all G₀ \ Finset.Icc 1 G₀,
              |(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4))) * 1000 :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub_top (fun _ _ _ => by positivity)).trans
              (sum_abs_hConv_div_three_quarters_le M_top)) (by positivity)
        _ = 1000 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by ring
    have htri := abs_add_le (ProdH - HPart G₀) (HPart G₀ - H1Const)
    rw [sub_add_sub_cancel] at htri
    have h2000 : (2000 : ℝ) / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) = 1000 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) + 1000 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by ring
    linarith [abs_HPart_sub_H1Const_le (by omega : 1 ≤ G₀)]
  -- Step 4: Combine Steps 1, 2, 3 with C2Const = L4Const * H1Const = (π / 4) * H1Const!
  have hC2_eq : C2Const = (Real.pi / 4) * H1Const := by
    unfold C2Const; rw [L4Const_eq_pi_div_four]
  have hH1_lo : (1 : ℝ) / 4 ≤ H1Const := H1Const_bounds.1
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hProdPsi_le : |ProdPsi| ≤ 9 := by
    dsimp [ProdPsi]
    rw [Finset.abs_prod]
    have hpt : ∀ p ∈ P_odd, |1 + psiAvg p / (Nat.totient p : ℝ)| ≤ Real.exp ((9 / 4 : ℝ) / (p : ℝ) ^ 2) := fun p hp => by
      have hpr := hPodd_pr p hp
      have hp3_nat : 3 ≤ p := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3_nat
      have htot : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by rw [Nat.totient_prime hpr, Nat.cast_sub (by omega), Nat.cast_one]
      have habs : |psiAvg p / (Nat.totient p : ℝ)| ≤ (9 / 4 : ℝ) / (p : ℝ) ^ 2 := by
        rw [abs_div, abs_of_pos (by exact_mod_cast Nat.totient_pos.2 hpr.pos : (0 : ℝ) < (Nat.totient p : ℝ)), htot, psiAvg_prime hpr]
        have h1 : |(if p % 4 = 1 then -(1 : ℝ) / ((p : ℝ) - 1) else 1 / ((p : ℝ) + 1))| ≤ 1 / ((p : ℝ) - 1) := by
          split_ifs
          · rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith)]
          · rw [abs_div, abs_one, abs_of_pos (by linarith)]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
        calc _ ≤ (1 / ((p : ℝ) - 1)) / ((p : ℝ) - 1) := div_le_div_of_nonneg_right h1 (by linarith)
          _ = 1 / ((p : ℝ) - 1) ^ 2 := by rw [div_div, sq]
          _ ≤ (9 / 4 : ℝ) / (p : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ (pow_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1) 2) (by positivity)]; nlinarith
      calc |1 + psiAvg p / (Nat.totient p : ℝ)| ≤ 1 + |psiAvg p / (Nat.totient p : ℝ)| := by
            simpa using abs_add_le (1 : ℝ) (psiAvg p / (Nat.totient p : ℝ))
        _ ≤ 1 + (9 / 4 : ℝ) / (p : ℝ) ^ 2 := by linarith
        _ ≤ Real.exp ((9 / 4 : ℝ) / (p : ℝ) ^ 2) := by linarith [Real.add_one_le_exp ((9 / 4 : ℝ) / (p : ℝ) ^ 2)]
    calc ∏ p ∈ P_odd, |1 + psiAvg p / (Nat.totient p : ℝ)|
        ≤ ∏ p ∈ P_odd, Real.exp ((9 / 4 : ℝ) / (p : ℝ) ^ 2) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hpt
      _ = Real.exp (∑ p ∈ P_odd, (9 / 4 : ℝ) / (p : ℝ) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 2 := by
          refine Real.exp_le_exp.2 ?_
          have hsq : ∑ n ∈ Finset.Icc 3 G₀, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / 2 := by
            have hterm' : ∀ n ∈ Finset.Icc 3 G₀, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := fun n hn => by
              have hn3 := (Finset.mem_Icc.1 hn).1
              have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
              have hnp : (0 : ℝ) < (n : ℝ) := by linarith
              have hn1p : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
              rw [div_sub_div _ _ hn1p.ne' hnp.ne', one_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
              rw [div_le_div_iff₀ (by positivity) (mul_pos (by linarith : (0 : ℝ) < (n : ℝ) - 1) hnp)]; nlinarith
            have htele : ∀ K : ℕ, 2 ≤ K → ∑ n ∈ Finset.Icc 3 K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                (1 : ℝ) / 2 - 1 / (K : ℝ) := fun K hK => by
              induction K, hK using Nat.le_induction with
              | base => simp
              | succ K hK ih =>
                rw [show Finset.Icc 3 (K + 1) = insert (K + 1) (Finset.Icc 3 K) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                  Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel]; ring
            calc _ ≤ ∑ n ∈ Finset.Icc 3 G₀, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := Finset.sum_le_sum hterm'
              _ = 1 / 2 - 1 / (G₀ : ℝ) := htele G₀ (by omega)
              _ ≤ 1 / 2 := by linarith [show 0 ≤ 1 / (G₀ : ℝ) by positivity]
          calc ∑ p ∈ P_odd, (9 / 4 : ℝ) / (p : ℝ) ^ 2
              ≤ ∑ n ∈ Finset.Icc 3 G₀, (9 / 4 : ℝ) / (n : ℝ) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
            _ = (9 / 4 : ℝ) * ∑ n ∈ Finset.Icc 3 G₀, (1 : ℝ) / (n : ℝ) ^ 2 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ (9 / 4 : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ ≤ 2 := by norm_num
      _ ≤ 9 := by
          have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 2).trans (by norm_num)
  -- Now |ProdPsi - 1 / (2 * H1Const)| = |ProdPsi * H1Const - 1/2| / H1Const ≤ 80000 / G₀^(1/4)
  have hG0_pos : (0 : ℝ) < (G₀ : ℝ) := by exact_mod_cast (by omega : 0 < G₀)
  have hG0_14_pos : 0 < (G₀ : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hG0_pos _
  have hG0_14_le_sqrt : (G₀ : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (G₀ : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ G₀)) (by norm_num)
  have hG0_14_le_self : (G₀ : ℝ) ^ ((1 : ℝ) / 4) ≤ (G₀ : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (G₀ : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ G₀) : (1 : ℝ) ≤ (G₀ : ℝ)) (by norm_num)
  have hPsi_H1 : |ProdPsi - 1 / (2 * H1Const)| ≤ 80000 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by
    have hident : ProdPsi - 1 / (2 * H1Const) =
        ((ProdPsi * ProdH - 1 / 2) + ProdPsi * (H1Const - ProdH)) / H1Const := by
      field_simp [show H1Const ≠ 0 by linarith]; ring
    rw [hident, abs_div, abs_of_pos (by linarith : 0 < H1Const)]
    have h1G : 1 / (G₀ : ℝ) ≤ 1 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) :=
      one_div_le_one_div_of_le hG0_14_pos hG0_14_le_self
    have hnum : |(ProdPsi * ProdH - 1 / 2) + ProdPsi * (H1Const - ProdH)| ≤
        (1 + 9 * 2000) / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by
      calc _ ≤ |ProdPsi * ProdH - 1 / 2| + |ProdPsi| * |H1Const - ProdH| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ 1 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) + 9 * (2000 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4))) := by
            rw [abs_sub_comm H1Const ProdH]
            exact add_le_add (hProd_mul.trans h1G) (mul_le_mul hProdPsi_le hProdH_diff (abs_nonneg _) (by norm_num))
        _ = (1 + 9 * 2000) / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by ring
    calc |(ProdPsi * ProdH - 1 / 2) + ProdPsi * (H1Const - ProdH)| / H1Const
        ≤ ((1 + 9 * 2000) / ((G₀ : ℝ) ^ ((1 : ℝ) / 4))) / (1 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hH1_lo
      _ = 72004 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ 80000 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr; norm_num
  -- Finally multiply by 8 / Real.pi and combine with hPsi_diff
  have h1C2 : 1 / C2Const = (8 / Real.pi) * (1 / (2 * H1Const)) := by
    rw [hC2_eq]; field_simp [show Real.pi ≠ 0 by linarith, show H1Const ≠ 0 by linarith]; ring
  rw [h1C2, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / Real.pi)]
  have h8pi : 8 / Real.pi ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hsqrt_inv : 64 / Real.sqrt (G₀ : ℝ) ≤ 64 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) :=
    div_le_div_of_nonneg_left (by norm_num) hG0_14_pos hG0_14_le_sqrt
  have htri : |(∑ g ∈ oddSqfUpTo G₀, psiAvg g / (Nat.totient g : ℝ)) - 1 / (2 * H1Const)| ≤
      80064 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by
    have h1 := abs_add_le ((∑ g ∈ oddSqfUpTo G₀, psiAvg g / (Nat.totient g : ℝ)) - ProdPsi)
      (ProdPsi - 1 / (2 * H1Const))
    rw [sub_add_sub_cancel, abs_sub_comm (∑ g ∈ oddSqfUpTo G₀, _) ProdPsi] at h1
    calc _ ≤ 64 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) + 80000 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by linarith
      _ = 80064 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by ring
  calc (8 / Real.pi) * |(∑ g ∈ oddSqfUpTo G₀, psiAvg g / (Nat.totient g : ℝ)) - 1 / (2 * H1Const)|
      ≤ 3 * (80064 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4))) := mul_le_mul h8pi htri (abs_nonneg _) (by norm_num)
    _ = 240192 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by ring
    _ ≤ 300000 / ((G₀ : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr; norm_num

end ConstantAndEulerProduct

section LocalPsiModUnits

open GaussianChen

/-- For any integer modulus `N ≥ 1`, `a : GaussianInt` is coprime to `(N : GaussianInt)`
iff `a.norm.natAbs` is coprime to `N`. -/
lemma isCoprime_natCast_iff {N : ℕ} (_hN : 1 ≤ N) (a : GaussianInt) :
    IsCoprime a ((N : ℕ) : GaussianInt) ↔ Nat.Coprime a.norm.natAbs N := by
  constructor
  · intro hcop
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ a.norm.natAbs := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hpN : p ∣ N := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    rcases hcop with ⟨u, v, huv⟩
    have hvn : ((p : ℕ) : ℤ) ∣ (v * ((N : ℕ) : GaussianInt)).re ∧
        ((p : ℕ) : ℤ) ∣ (v * ((N : ℕ) : GaussianInt)).im := by
      have hpN' : (p : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 hpN
      have hNre : (((N : ℕ) : GaussianInt)).re = (N : ℤ) := rfl
      have hNim : (((N : ℕ) : GaussianInt)).im = 0 := rfl
      rw [gmul_re, gmul_im, hNre, hNim, mul_zero, sub_zero, mul_zero, zero_add]
      exact ⟨dvd_mul_of_dvd_right hpN' _, dvd_mul_of_dvd_right hpN' _⟩
    have hua : u * a = 1 - v * ((N : ℕ) : GaussianInt) := eq_sub_of_add_eq huv
    have hre : (p : ℤ) ∣ (u * a).re - 1 := by
      rw [hua]; change (p : ℤ) ∣ (1 - (v * ((N : ℕ) : GaussianInt)).re) - 1
      rw [sub_sub_cancel_left, dvd_neg]; exact hvn.1
    have him : (p : ℤ) ∣ (u * a).im := by
      rw [hua]; change (p : ℤ) ∣ 0 - (v * ((N : ℕ) : GaussianInt)).im
      rw [zero_sub, dvd_neg]; exact hvn.2
    have hnorm1 : (p : ℤ) ∣ (u * a).norm - 1 := by
      rw [gnorm_eq]
      have h1 : (u * a).re ^ 2 + (u * a).im ^ 2 - 1 =
          ((u * a).re - 1) * ((u * a).re + 1) + (u * a).im * (u * a).im := by ring
      rw [h1]; exact dvd_add (dvd_mul_of_dvd_left hre _) (dvd_mul_of_dvd_left him _)
    have hnorm0 : (p : ℤ) ∣ (u * a).norm := by
      rw [Zsqrtd.norm_mul]
      have hpa' : (p : ℤ) ∣ a.norm := by
        have hnn : 0 ≤ a.norm := by rw [gnorm_eq]; positivity
        rw [← Int.natAbs_of_nonneg hnn]; exact Int.natCast_dvd_natCast.2 hpa
      exact dvd_mul_of_dvd_right hpa' _
    have hp1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub hnorm0 hnorm1
      rwa [sub_sub_cancel] at this
    exact hp.not_dvd_one (Int.ofNat_dvd.1 hp1)
  · intro hcop
    have hnn : 0 ≤ a.norm := by rw [gnorm_eq]; positivity
    have hbez := Nat.gcd_eq_gcd_ab a.norm.natAbs N
    rw [hcop.gcd_eq_one] at hbez
    refine ⟨((Nat.gcdA a.norm.natAbs N : ℤ) : GaussianInt) * star a,
      ((Nat.gcdB a.norm.natAbs N : ℤ) : GaussianInt), ?_⟩
    rw [mul_assoc, mul_comm (star a) a, mul_star_eq_norm]
    have hna : a.norm = (a.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg hnn).symm
    have hz_eq : ((Nat.gcdA a.norm.natAbs N : ℤ) : GaussianInt) * ((a.norm : ℤ) : GaussianInt) +
        ((Nat.gcdB a.norm.natAbs N : ℤ) : GaussianInt) * ((N : ℕ) : GaussianInt) = 1 := by
      have hcast : (Nat.gcdA a.norm.natAbs N : ℤ) * a.norm + (Nat.gcdB a.norm.natAbs N : ℤ) * (N : ℤ) = 1 := by
        rw [hna, mul_comm _ (a.norm.natAbs : ℤ), mul_comm _ (N : ℤ)]
        exact_mod_cast hbez.symm
      have h1 : (((Nat.gcdA a.norm.natAbs N : ℤ) * a.norm + (Nat.gcdB a.norm.natAbs N : ℤ) * (N : ℤ) : ℤ) : GaussianInt) = 1 := by
        rw [hcast]; rfl
      push_cast at h1; exact h1
    exact hz_eq

/-- Divisibility in `ℤ[i]` by a natural number `N` is componentwise divisibility in `ℤ`. -/
lemma natCast_dvd_gaussian_iff {N : ℕ} (z : GaussianInt) :
    ((N : ℕ) : GaussianInt) ∣ z ↔ (N : ℤ) ∣ z.re ∧ (N : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨q, rfl⟩
    have hNre : (((N : ℕ) : GaussianInt)).re = (N : ℤ) := rfl
    have hNim : (((N : ℕ) : GaussianInt)).im = 0 := rfl
    rw [gmul_re, gmul_im, hNre, hNim, zero_mul, sub_zero, zero_mul, add_zero]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    have hNre : (((N : ℕ) : GaussianInt)).re = (N : ℤ) := rfl
    have hNim : (((N : ℕ) : GaussianInt)).im = 0 := rfl
    ext
    · rw [gmul_re, hNre, hNim]; dsimp; linarith
    · rw [gmul_im, hNre, hNim]; dsimp; linarith

/-- For `N ≥ 1`, `gPhi (N : GaussianInt)` equals the number of `(x, y) ∈ [0, N)^2` with
`Nat.Coprime (x^2 + y^2) N`. -/
lemma card_unitPairs_eq_gPhi {N : ℕ} (hN : 1 ≤ N) :
    ((Finset.range N ×ˢ Finset.range N).filter (fun xy => Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) N)).card =
      gPhi ((N : ℕ) : GaussianInt) := by
  have hd_ne : ((N : ℕ) : GaussianInt) ≠ 0 := by
    intro h0; have := congrArg Zsqrtd.re h0; simp at this; omega
  let : Fintype (GMod ((N : ℕ) : GaussianInt)) := fintypeGMod hd_ne
  let : Fintype (GMod ((N : ℕ) : GaussianInt))ˣ := Fintype.ofFinite _
  rw [← card_gMod_units hd_ne]
  have hcard_u : Fintype.card (GMod ((N : ℕ) : GaussianInt))ˣ =
      ((Finset.univ : Finset (GMod ((N : ℕ) : GaussianInt))).filter IsUnit).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun u : (GMod ((N : ℕ) : GaussianInt))ˣ =>
        (⟨(u : GMod ((N : ℕ) : GaussianInt)), Finset.mem_filter.2 ⟨Finset.mem_univ _, u.isUnit⟩⟩ :
          {x // x ∈ (Finset.univ : Finset (GMod ((N : ℕ) : GaussianInt))).filter IsUnit})) ⟨?_, ?_⟩
    · intro u1 u2 h; exact Units.ext (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩; rcases (Finset.mem_filter.1 hx).2 with ⟨u, rfl⟩; exact ⟨u, rfl⟩
  rw [hcard_u]
  refine Finset.card_bij (fun xy _ => gModMk ((N : ℕ) : GaussianInt) ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩) ?_ ?_ ?_
  · intro xy hxy
    rcases Finset.mem_filter.1 hxy with ⟨_, hcop⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, isUnit_gModMk_iff.2 ((isCoprime_natCast_iff hN _).2 ?_)⟩
    have hn : (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt).norm.natAbs = xy.1 ^ 2 + xy.2 ^ 2 := by
      rw [gnorm_eq]; dsimp; exact_mod_cast Int.natAbs_natCast (xy.1 ^ 2 + xy.2 ^ 2)
    rwa [hn]
  · intro xy1 h1 xy2 h2 heq
    rcases Finset.mem_product.1 (Finset.mem_filter.1 h1).1 with ⟨hx1, hy1⟩
    rcases Finset.mem_product.1 (Finset.mem_filter.1 h2).1 with ⟨hx2, hy2⟩
    have hx1' := Finset.mem_range.1 hx1; have hy1' := Finset.mem_range.1 hy1
    have hx2' := Finset.mem_range.1 hx2; have hy2' := Finset.mem_range.1 hy2
    have ⟨hre, him⟩ := (natCast_dvd_gaussian_iff _).1 (gModMk_eq_iff.1 heq)
    change (N : ℤ) ∣ (xy1.1 : ℤ) - (xy2.1 : ℤ) at hre; change (N : ℤ) ∣ (xy1.2 : ℤ) - (xy2.2 : ℤ) at him
    have hxeq : xy1.1 = xy2.1 := by
      rcases hre with ⟨k, hk⟩
      have hk0 : k = 0 := by nlinarith
      subst hk0; omega
    have hyeq : xy1.2 = xy2.2 := by
      rcases him with ⟨k, hk⟩
      have hk0 : k = 0 := by nlinarith
      subst hk0; omega
    exact Prod.ext hxeq hyeq
  · intro u hu
    rcases gModMk_surjective ((N : ℕ) : GaussianInt) u with ⟨w, rfl⟩
    have hcop_w := (isCoprime_natCast_iff hN w).1 (isUnit_gModMk_iff.1 (Finset.mem_filter.1 hu).2)
    set x := (w.re % (N : ℤ)).toNat
    set y := (w.im % (N : ℤ)).toNat
    have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (by omega : 0 < N)
    have hx_eq : (x : ℤ) = w.re % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hN0.ne')
    have hy_eq : (y : ℤ) = w.im % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hN0.ne')
    have hx_lt : x < N := by
      have := Int.emod_lt_of_pos w.re hN0; omega
    have hy_lt : y < N := by
      have := Int.emod_lt_of_pos w.im hN0; omega
    have hmod_eq : gModMk ((N : ℕ) : GaussianInt) ⟨(x : ℤ), (y : ℤ)⟩ = gModMk ((N : ℕ) : GaussianInt) w := by
      rw [gModMk_eq_iff, natCast_dvd_gaussian_iff]
      change (N : ℤ) ∣ (x : ℤ) - w.re ∧ (N : ℤ) ∣ (y : ℤ) - w.im
      rw [hx_eq, hy_eq]
      exact ⟨⟨-(w.re / (N : ℤ)), by have := Int.mul_ediv_add_emod w.re (N : ℤ); linarith⟩,
        ⟨-(w.im / (N : ℤ)), by have := Int.mul_ediv_add_emod w.im (N : ℤ); linarith⟩⟩
    refine ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx_lt, Finset.mem_range.2 hy_lt⟩, ?_⟩, hmod_eq⟩
    have hcop_xy : IsCoprime (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt) ((N : ℕ) : GaussianInt) := by
      rw [← isUnit_gModMk_iff, hmod_eq, isUnit_gModMk_iff]; exact (isCoprime_natCast_iff hN w).2 hcop_w
    have hn : (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt).norm.natAbs = x ^ 2 + y ^ 2 := by
      rw [gnorm_eq]; dsimp; exact_mod_cast Int.natAbs_natCast (x ^ 2 + y ^ 2)
    rw [← hn]; exact (isCoprime_natCast_iff hN _).1 hcop_xy

/-- Multiplicativity of `gPhi (N : GaussianInt)` for coprime natural numbers. -/
lemma gPhi_natCast_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    gPhi ((a * b : ℕ) : GaussianInt) = gPhi ((a : ℕ) : GaussianInt) * gPhi ((b : ℕ) : GaussianInt) := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have : NeZero (a * b) := ⟨by positivity⟩
  rw [← card_unitPairs_eq_gPhi (by nlinarith : 1 ≤ a * b), ← card_unitPairs_eq_gPhi ha,
    ← card_unitPairs_eq_gPhi hb, ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun xy _ => ((e (xy.1 : ZMod (a * b))).1.val, (e (xy.2 : ZMod (a * b))).1.val) |>
      fun p1 => (p1, ((e (xy.1 : ZMod (a * b))).2.val, (e (xy.2 : ZMod (a * b))).2.val))) ?_ ?_ ?_
  · intro xy hxy
    rcases Finset.mem_filter.1 hxy with ⟨_, hcop_xy⟩
    have h1 : Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) a := hcop_xy.coprime_dvd_right (dvd_mul_right a b)
    have h2 : Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) b := hcop_xy.coprime_dvd_right (dvd_mul_left b a)
    have hval1 : ∀ n : ℕ, (e (n : ZMod (a * b))).1.val ≡ n [MOD a] := fun n => by
      have heq : (e (n : ZMod (a * b))).1 = (n : ZMod a) := by simp [e, ZMod.chineseRemainder]
      rw [heq]; exact (by rw [ZMod.val_natCast]; exact Nat.mod_modEq n a)
    have hval2 : ∀ n : ℕ, (e (n : ZMod (a * b))).2.val ≡ n [MOD b] := fun n => by
      have heq : (e (n : ZMod (a * b))).2 = (n : ZMod b) := by simp [e, ZMod.chineseRemainder]
      rw [heq]; exact (by rw [ZMod.val_natCast]; exact Nat.mod_modEq n b)
    have hc1 : Nat.Coprime ((e (xy.1 : ZMod (a * b))).1.val ^ 2 + (e (xy.2 : ZMod (a * b))).1.val ^ 2) a := by
      have hcong := ((hval1 xy.1).pow 2).add ((hval1 xy.2).pow 2)
      rw [Nat.coprime_iff_gcd_eq_one, hcong.gcd_eq]; exact h1.gcd_eq_one
    have hc2 : Nat.Coprime ((e (xy.1 : ZMod (a * b))).2.val ^ 2 + (e (xy.2 : ZMod (a * b))).2.val ^ 2) b := by
      have hcong := ((hval2 xy.1).pow 2).add ((hval2 xy.2).pow 2)
      rw [Nat.coprime_iff_gcd_eq_one, hcong.gcd_eq]; exact h2.gcd_eq_one
    exact Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (ZMod.val_lt _), Finset.mem_range.2 (ZMod.val_lt _)⟩, hc1⟩,
       Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (ZMod.val_lt _), Finset.mem_range.2 (ZMod.val_lt _)⟩, hc2⟩⟩
  · intro xy1 h1 xy2 h2 heq
    rcases Finset.mem_product.1 (Finset.mem_filter.1 h1).1 with ⟨hx1, hy1⟩
    rcases Finset.mem_product.1 (Finset.mem_filter.1 h2).1 with ⟨hx2, hy2⟩
    have h11 := congrArg (fun t => t.1.1) heq
    have h12 := congrArg (fun t => t.1.2) heq
    have h21 := congrArg (fun t => t.2.1) heq
    have h22 := congrArg (fun t => t.2.2) heq
    dsimp only at h11 h12 h21 h22
    have hxe : e (xy1.1 : ZMod (a * b)) = e (xy2.1 : ZMod (a * b)) :=
      Prod.ext (ZMod.val_injective a h11) (ZMod.val_injective b h21)
    have hye : e (xy1.2 : ZMod (a * b)) = e (xy2.2 : ZMod (a * b)) :=
      Prod.ext (ZMod.val_injective a h12) (ZMod.val_injective b h22)
    have hx := e.injective hxe; have hy := e.injective hye
    have hxv := congrArg ZMod.val hx; have hyv := congrArg ZMod.val hy
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hx1), ZMod.val_natCast_of_lt (Finset.mem_range.1 hx2)] at hxv
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hy1), ZMod.val_natCast_of_lt (Finset.mem_range.1 hy2)] at hyv
    exact Prod.ext hxv hyv
  · rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ hmem
    rcases Finset.mem_product.1 hmem with ⟨h1, h2⟩
    rcases Finset.mem_filter.1 h1 with ⟨hp1, hc1⟩
    rcases Finset.mem_filter.1 h2 with ⟨hp2, hc2⟩
    rcases Finset.mem_product.1 hp1 with ⟨hx1, hy1⟩
    rcases Finset.mem_product.1 hp2 with ⟨hx2, hy2⟩
    set X := (e.symm ((x1 : ZMod a), (x2 : ZMod b))).val
    set Y := (e.symm ((y1 : ZMod a), (y2 : ZMod b))).val
    have hXe : e (X : ZMod (a * b)) = ((x1 : ZMod a), (x2 : ZMod b)) := by
      dsimp [X]; rw [ZMod.natCast_zmod_val, e.apply_symm_apply]
    have hYe : e (Y : ZMod (a * b)) = ((y1 : ZMod a), (y2 : ZMod b)) := by
      dsimp [Y]; rw [ZMod.natCast_zmod_val, e.apply_symm_apply]
    have hcopX : Nat.Coprime (X ^ 2 + Y ^ 2) (a * b) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · have hX1 : X ≡ x1 [MOD a] := by
          have := congrArg Prod.fst hXe; simp [e, ZMod.chineseRemainder] at this
          rw [← ZMod.natCast_eq_natCast_iff]; exact this
        have hY1 : Y ≡ y1 [MOD a] := by
          have := congrArg Prod.fst hYe; simp [e, ZMod.chineseRemainder] at this
          rw [← ZMod.natCast_eq_natCast_iff]; exact this
        rw [Nat.coprime_iff_gcd_eq_one, ((hX1.pow 2).add (hY1.pow 2)).gcd_eq]; exact hc1.gcd_eq_one
      · have hX2 : X ≡ x2 [MOD b] := by
          have := congrArg Prod.snd hXe; simp [e, ZMod.chineseRemainder] at this
          rw [← ZMod.natCast_eq_natCast_iff]; exact this
        have hY2 : Y ≡ y2 [MOD b] := by
          have := congrArg Prod.snd hYe; simp [e, ZMod.chineseRemainder] at this
          rw [← ZMod.natCast_eq_natCast_iff]; exact this
        rw [Nat.coprime_iff_gcd_eq_one, ((hX2.pow 2).add (hY2.pow 2)).gcd_eq]; exact hc2.gcd_eq_one
    refine ⟨(X, Y), Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_range.2 (ZMod.val_lt _), Finset.mem_range.2 (ZMod.val_lt _)⟩, hcopX⟩, ?_⟩
    simp only [hXe, hYe, ZMod.val_natCast_of_lt (Finset.mem_range.1 hx1),
      ZMod.val_natCast_of_lt (Finset.mem_range.1 hy1),
      ZMod.val_natCast_of_lt (Finset.mem_range.1 hx2),
      ZMod.val_natCast_of_lt (Finset.mem_range.1 hy2)]

/-- Mod-8 count: among the `gPhi 8 = 32` units mod 8, exactly 2 are primary and satisfy
`Im(a * z) ≡ 1 (mod 8)` whenever `2 ∣ z.re` and `¬ 2 ∣ z.im`. -/
private lemma card_primary_im1_mod8 {z : GaussianInt} (hz_re : (2 : ℤ) ∣ z.re) (hz_im : ¬ (2 : ℤ) ∣ z.im) :
    ((Finset.range 8 ×ˢ Finset.range 8).filter (fun xy =>
        Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) 8 ∧
        Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ ∧
        ((⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ * z).im : ZMod 8) = 1)).card = 2 := by
  set r := (z.re % 8).toNat
  set i := (z.im % 8).toNat
  have hr_eq : (r : ℤ) = z.re % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hi_eq : (i : ℤ) = z.im % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hr_lt : r < 8 := by have := Int.emod_lt_of_pos z.re (by norm_num : (0 : ℤ) < 8); omega
  have hi_lt : i < 8 := by have := Int.emod_lt_of_pos z.im (by norm_num : (0 : ℤ) < 8); omega
  have hr_ev : r % 2 = 0 := by rcases hz_re with ⟨k, hk⟩; omega
  have hi_od : i % 2 = 1 := by
    by_contra h; exact hz_im ⟨z.im / 2, by omega⟩
  have hfilt_eq : (Finset.range 8 ×ˢ Finset.range 8).filter (fun xy =>
        Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) 8 ∧
        Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ ∧
        ((⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ * z).im : ZMod 8) = 1) =
      (Finset.range 8 ×ˢ Finset.range 8).filter (fun xy =>
        Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) 8 ∧
        xy.1 % 2 = 1 ∧ xy.2 % 2 = 0 ∧ (xy.1 + xy.2) % 4 = 1 ∧
        (xy.1 * i + xy.2 * r) % 8 = 1) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hpri_iff : Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary ⟨(x : ℤ), (y : ℤ)⟩ ↔
        x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1 := by
      unfold Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary; dsimp; omega
    have him_iff : ((⟨(x : ℤ), (y : ℤ)⟩ * z).im : ZMod 8) = 1 ↔ (x * i + y * r) % 8 = 1 := by
      simp only [gmul_im, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      have hzre_m : (z.re : ZMod 8) = (r : ZMod 8) := by
        rw [← Int.cast_natCast, hr_eq, ZMod.intCast_eq_intCast_iff]; exact (Int.mod_modEq z.re 8).symm
      have hzim_m : (z.im : ZMod 8) = (i : ZMod 8) := by
        rw [← Int.cast_natCast, hi_eq, ZMod.intCast_eq_intCast_iff]; exact (Int.mod_modEq z.im 8).symm
      rw [hzre_m, hzim_m, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_one (R := ZMod 8),
        ZMod.natCast_eq_natCast_iff]
      exact ⟨fun h => by simpa [Nat.ModEq] using h, fun h => by simpa [Nat.ModEq] using h⟩
    tauto
  rw [hfilt_eq]
  have hdec : ∀ (r' i' : ℕ), r' < 8 → i' < 8 → r' % 2 = 0 → i' % 2 = 1 →
      ((Finset.range 8 ×ˢ Finset.range 8).filter (fun xy =>
        Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) 8 ∧
        xy.1 % 2 = 1 ∧ xy.2 % 2 = 0 ∧ (xy.1 + xy.2) % 4 = 1 ∧
        (xy.1 * i' + xy.2 * r') % 8 = 1)).card = 2 := by
    intro r' i' hr' hi' hre' hio'
    interval_cases r' <;> interval_cases i' <;> simp_all <;> decide
  exact hdec r i hr_lt hi_lt hr_ev hi_od

/-- Exact evaluation of `gPhi 8 = 32`. -/
lemma gPhi_eight : gPhi ((8 : ℕ) : GaussianInt) = 32 := by
  rw [← card_unitPairs_eq_gPhi (by omega : 1 ≤ 8)]; decide

/-- Exact prime-modulus average of `psiMod p` over units `(ℤ[i]/p)^*`:
`(∑_{unit (x, y) mod p} psiMod p ⟨x, y⟩ z) / gPhi p = psiAvg p` whenever `p` is an odd prime
and `¬ p ∣ z.norm.natAbs`. -/
private lemma sum_psiMod_units_mod_prime {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    {z : GaussianInt} (hcop : Nat.Coprime p z.norm.natAbs) :
    (∑ xy ∈ (Finset.range p ×ˢ Finset.range p).filter (fun xy => Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) p),
      psiMod p ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z) / (gPhi ((p : ℕ) : GaussianInt) : ℝ) = psiAvg p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, hk⟩; have := hp.two_le; omega
  have hp_not_zn : ¬ (p : ℤ) ∣ z.norm := fun h => by
    have hnn : 0 ≤ z.norm := by rw [gnorm_eq]; positivity
    have hd : p ∣ z.norm.natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.natAbs_of_nonneg hnn]; exact h
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hd)
  have hz_nz : (z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2 ≠ 0 := by
    intro h0
    apply hp_not_zn
    rw [gnorm_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; exact h0
  set U := (Finset.range p ×ˢ Finset.range p).filter (fun xy => Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) p)
  set Z := U.filter (fun xy => (p : ℤ) ∣ (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ * z).im)
  -- Every (x, y) ∈ Z has (x, y) = t * (-z.re, z.im) in (ZMod p)^2 for unique t ≠ 0, so Z.card = p - 1!
  have hZ_card : Z.card = p - 1 := by
    have hbij : Z.card = ((Finset.univ : Finset (ZMod p)).filter (fun t => t ≠ 0)).card := by
      symm
      refine Finset.card_bij (fun t _ => ((t * (-(z.re : ZMod p))).val, (t * (z.im : ZMod p)).val)) ?_ ?_ ?_
      · intro t ht
        have ht0 : t ≠ 0 := (Finset.mem_filter.1 ht).2
        set x := (t * (-(z.re : ZMod p))).val
        set y := (t * (z.im : ZMod p)).val
        have hcop_xy : Nat.Coprime (x ^ 2 + y ^ 2) p := by
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro hdvd
          have h0 : ((x ^ 2 + y ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).2 hdvd
          push_cast at h0
          dsimp [x, y] at h0
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h0
          have hfac : (t * -(z.re : ZMod p)) ^ 2 + (t * (z.im : ZMod p)) ^ 2 =
              t ^ 2 * ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2) := by ring
          rw [hfac, mul_eq_zero] at h0
          rcases h0 with h1 | h2
          · exact ht0 (sq_eq_zero_iff.1 h1)
          · exact hz_nz h2
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_range.2 (ZMod.val_lt _), Finset.mem_range.2 (ZMod.val_lt _)⟩, hcop_xy⟩, ?_⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [gmul_im, Int.cast_add, Int.cast_mul, Int.cast_natCast, x, y, ZMod.natCast_zmod_val]
        ring
      · intro t1 _ t2 _ heq
        have h1 : t1 * -(z.re : ZMod p) = t2 * -(z.re : ZMod p) :=
          ZMod.val_injective p (congrArg Prod.fst heq)
        have h2 : t1 * (z.im : ZMod p) = t2 * (z.im : ZMod p) :=
          ZMod.val_injective p (congrArg Prod.snd heq)
        by_cases hre : (z.re : ZMod p) = 0
        · have him : (z.im : ZMod p) ≠ 0 := by intro h0; exact hz_nz (by simp [hre, h0])
          exact mul_right_cancel₀ him h2
        · exact mul_right_cancel₀ (neg_ne_zero.2 hre) h1
      · intro xy hxy
        rcases Finset.mem_filter.1 hxy with ⟨hxyU, hdvd⟩
        rcases Finset.mem_filter.1 hxyU with ⟨hxyP, hcop_xy⟩
        rcases Finset.mem_product.1 hxyP with ⟨hx, hy⟩
        have him0 : (xy.1 : ZMod p) * (z.im : ZMod p) + (xy.2 : ZMod p) * (z.re : ZMod p) = 0 := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
          simpa [gmul_im] using this
        have hxy_nz : (xy.1 : ZMod p) ^ 2 + (xy.2 : ZMod p) ^ 2 ≠ 0 := by
          intro h0
          have hd : p ∣ xy.1 ^ 2 + xy.2 ^ 2 := (ZMod.natCast_eq_zero_iff _ p).1 (by push_cast; exact h0)
          exact hp.not_dvd_one (hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_refl p))
        -- Solve for t = (-x * z.re + y * z.im) / (z.re^2 + z.im^2)
        let t : ZMod p := (-(xy.1 : ZMod p) * (z.re : ZMod p) + (xy.2 : ZMod p) * (z.im : ZMod p)) *
          ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2)⁻¹
        have ht_re : t * -(z.re : ZMod p) = (xy.1 : ZMod p) := by
          dsimp [t]
          have hnum : (-(xy.1 : ZMod p) * (z.re : ZMod p) + (xy.2 : ZMod p) * (z.im : ZMod p)) * -(z.re : ZMod p) =
              (xy.1 : ZMod p) * ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2) -
                (z.im : ZMod p) * ((xy.1 : ZMod p) * (z.im : ZMod p) + (xy.2 : ZMod p) * (z.re : ZMod p)) := by ring
          calc _ = ((-(xy.1 : ZMod p) * (z.re : ZMod p) + (xy.2 : ZMod p) * (z.im : ZMod p)) * -(z.re : ZMod p)) *
                  ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2)⁻¹ := by ring
            _ = (xy.1 : ZMod p) * (((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2) *
                  ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2)⁻¹) := by rw [hnum, him0, mul_zero, sub_zero]; ring
            _ = (xy.1 : ZMod p) := by rw [mul_inv_cancel₀ hz_nz, mul_one]
        have ht_im : t * (z.im : ZMod p) = (xy.2 : ZMod p) := by
          dsimp [t]
          have hnum : (-(xy.1 : ZMod p) * (z.re : ZMod p) + (xy.2 : ZMod p) * (z.im : ZMod p)) * (z.im : ZMod p) =
              (xy.2 : ZMod p) * ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2) -
                (z.re : ZMod p) * ((xy.1 : ZMod p) * (z.im : ZMod p) + (xy.2 : ZMod p) * (z.re : ZMod p)) := by ring
          calc _ = ((-(xy.1 : ZMod p) * (z.re : ZMod p) + (xy.2 : ZMod p) * (z.im : ZMod p)) * (z.im : ZMod p)) *
                  ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2)⁻¹ := by ring
            _ = (xy.2 : ZMod p) * (((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2) *
                  ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2)⁻¹) := by rw [hnum, him0, mul_zero, sub_zero]; ring
            _ = (xy.2 : ZMod p) := by rw [mul_inv_cancel₀ hz_nz, mul_one]
        have ht_ne : t ≠ 0 := by
          intro ht0; rw [ht0, zero_mul] at ht_re ht_im
          exact hxy_nz (by rw [← ht_re, ← ht_im]; ring)
        refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht_ne⟩, Prod.ext ?_ ?_⟩
        · rw [ht_re, ZMod.val_natCast_of_lt (Finset.mem_range.1 hx)]
        · rw [ht_im, ZMod.val_natCast_of_lt (Finset.mem_range.1 hy)]
    rw [hbij]
    have hfilt : (Finset.univ : Finset (ZMod p)).filter (fun t => t ≠ 0) = (Finset.univ : Finset (ZMod p)).erase 0 := by
      ext t; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  -- Evaluate gPhi p = U.card = (p - 1)^2 if p % 4 = 1 else p^2 - 1
  have hU_card : U.card = if p % 4 = 1 then (p - 1) ^ 2 else p ^ 2 - 1 := by
    have htot : U.card + ((Finset.range p ×ˢ Finset.range p).filter (fun xy => ¬ Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) p)).card = p ^ 2 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_product, Finset.card_range, sq]
    set B := (Finset.range p ×ˢ Finset.range p).filter (fun xy => ¬ Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) p)
    have hB_iff : ∀ xy ∈ Finset.range p ×ˢ Finset.range p,
        xy ∈ B ↔ (xy.1 : ZMod p) ^ 2 + (xy.2 : ZMod p) ^ 2 = 0 := fun xy hxy => by
      simp only [B, Finset.mem_filter, hxy, true_and]
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not, ← ZMod.natCast_eq_zero_iff]; push_cast; rfl
    by_cases h4 : p % 4 = 1
    · rw [ite_eq_left h4]
      -- -1 is a square in ZMod p since p % 4 = 1!
      have hsq : IsSquare (-1 : ZMod p) := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
      rcases hsq with ⟨i0, hi0⟩
      have hi0_ne : i0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hi0; exact neg_ne_zero.2 one_ne_zero hi0
      have h2i0 : i0 ≠ -i0 := by
        intro h; have h2 : (2 : ZMod p) * i0 = 0 := by linear_combination h
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0; have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
          have := Nat.le_of_dvd (by norm_num) this; omega
        exact hi0_ne ((mul_eq_zero.1 h2).resolve_left h2ne)
      have hB_eq : B = ((Finset.range p).image (fun x : ℕ => (x, (i0 * (x : ZMod p)).val))) ∪
          ((Finset.range p).image (fun x : ℕ => (x, (-(i0 * (x : ZMod p))).val))) := by
        ext ⟨x, y⟩
        constructor
        · intro hxy
          have hP := (Finset.mem_filter.1 hxy).1
          have hx := (Finset.mem_product.1 hP).1; have hy := (Finset.mem_product.1 hP).2
          have h0 := (hB_iff _ hP).1 hxy
          have hfac : ((y : ZMod p) - i0 * (x : ZMod p)) * ((y : ZMod p) + i0 * (x : ZMod p)) = 0 := by
            have : i0 * i0 = -1 := hi0.symm
            calc _ = (y : ZMod p) ^ 2 - (i0 * i0) * (x : ZMod p) ^ 2 := by ring
              _ = (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 := by rw [this]; ring
              _ = 0 := h0
          rcases mul_eq_zero.1 hfac with h1 | h2
          · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, hx, Prod.ext rfl ?_⟩)
            rw [← sub_eq_zero.1 h1, ZMod.val_natCast_of_lt (Finset.mem_range.1 hy)]
          · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, hx, Prod.ext rfl ?_⟩)
            have hy' : (y : ZMod p) = -(i0 * (x : ZMod p)) := eq_neg_of_add_eq_zero_left h2
            rw [← hy', ZMod.val_natCast_of_lt (Finset.mem_range.1 hy)]
        · intro hxy
          rcases Finset.mem_union.1 hxy with h1 | h2
          · rcases Finset.mem_image.1 h1 with ⟨x', hx', hmk⟩
            rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
            have hP : (x', (i0 * (x' : ZMod p)).val) ∈ Finset.range p ×ˢ Finset.range p :=
              Finset.mem_product.2 ⟨hx', Finset.mem_range.2 (ZMod.val_lt _)⟩
            rw [hB_iff _ hP]; dsimp only; rw [ZMod.natCast_zmod_val]
            have : i0 * i0 = -1 := hi0.symm
            calc _ = (x' : ZMod p) ^ 2 * (1 + i0 * i0) := by ring
              _ = 0 := by rw [this]; ring
          · rcases Finset.mem_image.1 h2 with ⟨x', hx', hmk⟩
            rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
            have hP : (x', (-(i0 * (x' : ZMod p))).val) ∈ Finset.range p ×ˢ Finset.range p :=
              Finset.mem_product.2 ⟨hx', Finset.mem_range.2 (ZMod.val_lt _)⟩
            rw [hB_iff _ hP]; dsimp only; rw [ZMod.natCast_zmod_val]
            have : i0 * i0 = -1 := hi0.symm
            calc _ = (x' : ZMod p) ^ 2 * (1 + i0 * i0) := by ring
              _ = 0 := by rw [this]; ring
      set S1 := (Finset.range p).image (fun x : ℕ => (x, (i0 * (x : ZMod p)).val))
      set S2 := (Finset.range p).image (fun x : ℕ => (x, (-(i0 * (x : ZMod p))).val))
      have hS1 : S1.card = p := by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
      have hS2 : S2.card = p := by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
      have hinter : S1 ∩ S2 = {(0, 0)} := by
        ext ⟨x, y⟩; simp only [Finset.mem_inter, Finset.mem_singleton, Prod.mk.injEq, S1, S2, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨x1, hx1, rfl, hy1⟩, ⟨x2, hx2, hx21, hy2⟩⟩
          rcases hx21 with rfl
          have heq : i0 * (x2 : ZMod p) = -(i0 * (x2 : ZMod p)) := ZMod.val_injective p (hy1.trans hy2.symm)
          have h2 : ((2 : ZMod p) * i0) * (x2 : ZMod p) = 0 := by linear_combination heq
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h0; have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
            have := Nat.le_of_dvd (by norm_num) this; omega
          have hx0 : (x2 : ZMod p) = 0 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero h2ne hi0_ne)
          have hx20 : x2 = 0 := by have := congrArg ZMod.val hx0; simpa [ZMod.val_natCast_of_lt hx2] using this
          subst hx20; exact ⟨rfl, by simp [← hy1]⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨0, hp.pos, rfl, by simp⟩, ⟨0, hp.pos, rfl, by simp⟩⟩
      have hB_card : B.card = 2 * p - 1 := by
        have hu := Finset.card_union_add_card_inter S1 S2
        rw [← hB_eq, hS1, hS2, hinter, Finset.card_singleton] at hu; omega
      have hsq_eq : (p - 1) ^ 2 + (2 * p - 1) = p ^ 2 := by zify [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega]; ring
      omega
    · rw [ite_eq_right h4]
      -- p % 4 = 3: -1 is not a square mod p, so B = {(0, 0)}
      have hnsq : ¬ IsSquare (-1 : ZMod p) := by
        rw [ZMod.exists_sq_eq_neg_one_iff (p := p)]; rcases hp_odd with ⟨k, hk⟩; omega
      have hB_eq : B = {(0, 0)} := by
        ext ⟨x, y⟩; simp only [Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro hxy
          have hP := (Finset.mem_filter.1 hxy).1
          have hx := (Finset.mem_product.1 hP).1; have hy := (Finset.mem_product.1 hP).2
          have h0 := (hB_iff _ hP).1 hxy
          have hx0 : (x : ZMod p) = 0 := by
            by_contra hne
            apply hnsq
            refine ⟨(y : ZMod p) * (x : ZMod p)⁻¹, ?_⟩
            have h1 : (y : ZMod p) ^ 2 = -((x : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_right h0
            calc (-1 : ZMod p) = -((x : ZMod p) ^ 2) * ((x : ZMod p)⁻¹) ^ 2 := by
                    rw [neg_mul, ← mul_pow, mul_inv_cancel₀ hne, one_pow]
              _ = (y : ZMod p) ^ 2 * ((x : ZMod p)⁻¹) ^ 2 := by rw [← h1]
              _ = ((y : ZMod p) * (x : ZMod p)⁻¹) * ((y : ZMod p) * (x : ZMod p)⁻¹) := by ring
          have hy0 : (y : ZMod p) = 0 := by
            rw [hx0, zero_pow (by norm_num), zero_add] at h0; exact sq_eq_zero_iff.1 h0
          exact ⟨by have := congrArg ZMod.val hx0; simpa [ZMod.val_natCast_of_lt (Finset.mem_range.1 hx)] using this,
            by have := congrArg ZMod.val hy0; simpa [ZMod.val_natCast_of_lt (Finset.mem_range.1 hy)] using this⟩
        · rintro ⟨rfl, rfl⟩
          have hP : (0, 0) ∈ Finset.range p ×ˢ Finset.range p := Finset.mem_product.2 ⟨Finset.mem_range.2 hp.pos, Finset.mem_range.2 hp.pos⟩
          exact (hB_iff _ hP).2 (by simp)
      rw [hB_eq, Finset.card_singleton] at htot; omega
  -- Evaluate ∑_{xy ∈ U} psiMod p ⟨xy.1, xy.2⟩ z = U.card - p * Z.card
  have hsum_val : (∑ xy ∈ U, psiMod p ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z) = (U.card : ℝ) - (p : ℝ) * (Z.card : ℝ) := by
    have hrew : ∑ xy ∈ U, psiMod p ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z =
        ∑ xy ∈ U, ((1 : ℝ) - if (p : ℤ) ∣ (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ * z).im then (p : ℝ) else 0) :=
      Finset.sum_congr rfl fun xy _ => by rw [psiMod_prime hp]; split_ifs <;> ring
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum_val, ← card_unitPairs_eq_gPhi hp.one_le, hU_card, hZ_card, psiAvg_prime hp]
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  by_cases h4 : p % 4 = 1
  · rw [ite_eq_left h4, ite_eq_left h4, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  · rw [ite_eq_right h4, ite_eq_right h4, Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2), Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    field_simp [show (p : ℝ) ^ 2 - 1 ≠ 0 by nlinarith, show (p : ℝ) + 1 ≠ 0 by linarith]; ring

/-- **Exact CRT Evaluation of the Local `psiMod` Average mod `8 * g`**:
for odd squarefree `g ≥ 1` and `z` with `2 ∣ z.re`, `¬ 2 ∣ z.im`, `Nat.Coprime g z.norm.natAbs`,
summing `psiMod g a z` over all primary unit classes `a (mod 8g)` with `Im(a * z) ≡ 1 (mod 8)`
and dividing by `gPhi (8 * g)` gives `(1 / 16) * psiAvg g`. -/
theorem sum_psiMod_units_mod_8g {g : ℕ} (hg : 1 ≤ g) (hg_odd : Odd g) (hg_sqf : Squarefree g)
    {z : GaussianInt} (hz_re : (2 : ℤ) ∣ z.re) (hz_im : ¬ (2 : ℤ) ∣ z.im)
    (hcop_gz : Nat.Coprime g z.norm.natAbs) :
    (∑ xy ∈ (Finset.range (8 * g) ×ˢ Finset.range (8 * g)).filter (fun xy =>
        Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) (8 * g) ∧
        Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ ∧
        ((⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ * z).im : ZMod 8) = 1),
      psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z) / (gPhi ((8 * g : ℕ) : GaussianInt) : ℝ) =
      ((1 : ℝ) / 16) * psiAvg g := by
  -- Step 1: Separate mod 8 and mod g via CRT (since Nat.Coprime 8 g)
  have hcop8g : Nat.Coprime 8 g := by
    have h2 : Nat.Coprime 2 g := Nat.prime_two.coprime_iff_not_dvd.2 (fun h => by rcases hg_odd with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega)
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2.pow_left 3
  have : NeZero g := ⟨by omega⟩
  have : NeZero (8 * g) := ⟨by omega⟩
  let e8g := ZMod.chineseRemainder hcop8g
  set S8 := (Finset.range 8 ×ˢ Finset.range 8).filter (fun xy =>
    Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) 8 ∧
    Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ ∧
    ((⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ * z).im : ZMod 8) = 1)
  set Ug := (Finset.range g ×ˢ Finset.range g).filter (fun xy => Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) g)
  have hsplit8g : (∑ xy ∈ (Finset.range (8 * g) ×ˢ Finset.range (8 * g)).filter (fun xy =>
        Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) (8 * g) ∧
        Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ ∧
        ((⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ * z).im : ZMod 8) = 1),
      psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z) =
      (S8.card : ℝ) * ∑ xy ∈ Ug, psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z := by
    rw [show (S8.card : ℝ) * ∑ xy ∈ Ug, psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z =
      ∑ p ∈ S8 ×ˢ Ug, psiMod g ⟨(p.2.1 : ℤ), (p.2.2 : ℤ)⟩ z by
        rw [Finset.sum_product]; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_bij (fun xy _ =>
        (((e8g (xy.1 : ZMod (8 * g))).1.val, (e8g (xy.2 : ZMod (8 * g))).1.val),
         ((e8g (xy.1 : ZMod (8 * g))).2.val, (e8g (xy.2 : ZMod (8 * g))).2.val))) ?_ ?_ ?_ ?_
    · intro xy hxy
      rcases Finset.mem_filter.1 hxy with ⟨_, hcop_xy, hpri, him1⟩
      have h1 : ∀ n : ℕ, (e8g (n : ZMod (8 * g))).1.val ≡ n [MOD 8] := fun n => by
        have : (e8g (n : ZMod (8 * g))).1 = (n : ZMod 8) := by simp [e8g, ZMod.chineseRemainder]
        rw [this]; exact (by rw [ZMod.val_natCast]; exact Nat.mod_modEq n 8)
      have h2 : ∀ n : ℕ, (e8g (n : ZMod (8 * g))).2.val ≡ n [MOD g] := fun n => by
        have : (e8g (n : ZMod (8 * g))).2 = (n : ZMod g) := by simp [e8g, ZMod.chineseRemainder]
        rw [this]; exact (by rw [ZMod.val_natCast]; exact Nat.mod_modEq n g)
      have hc8 : Nat.Coprime ((e8g (xy.1 : ZMod (8 * g))).1.val ^ 2 + (e8g (xy.2 : ZMod (8 * g))).1.val ^ 2) 8 := by
        rw [Nat.coprime_iff_gcd_eq_one, (((h1 xy.1).pow 2).add ((h1 xy.2).pow 2)).gcd_eq]
        exact (hcop_xy.coprime_dvd_right (dvd_mul_right 8 g)).gcd_eq_one
      have hcg : Nat.Coprime ((e8g (xy.1 : ZMod (8 * g))).2.val ^ 2 + (e8g (xy.2 : ZMod (8 * g))).2.val ^ 2) g := by
        rw [Nat.coprime_iff_gcd_eq_one, (((h2 xy.1).pow 2).add ((h2 xy.2).pow 2)).gcd_eq]
        exact (hcop_xy.coprime_dvd_right (dvd_mul_left g 8)).gcd_eq_one
      have hpri8 : Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary
          ⟨((e8g (xy.1 : ZMod (8 * g))).1.val : ℤ), ((e8g (xy.2 : ZMod (8 * g))).1.val : ℤ)⟩ := by
        unfold Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary at hpri ⊢
        dsimp only at hpri ⊢
        have hx8 : (e8g (xy.1 : ZMod (8 * g))).1.val % 8 = xy.1 % 8 := h1 xy.1
        have hy8 : (e8g (xy.2 : ZMod (8 * g))).1.val % 8 = xy.2 % 8 := h1 xy.2
        omega
      have him8 : ((⟨((e8g (xy.1 : ZMod (8 * g))).1.val : ℤ), ((e8g (xy.2 : ZMod (8 * g))).1.val : ℤ)⟩ * z).im : ZMod 8) = 1 := by
        simp only [gmul_im, Int.cast_add, Int.cast_mul, Int.cast_natCast] at him1 ⊢
        have hx8 : ((e8g (xy.1 : ZMod (8 * g))).1.val : ZMod 8) = (xy.1 : ZMod 8) := (ZMod.natCast_eq_natCast_iff _ _ 8).2 (h1 xy.1)
        have hy8 : ((e8g (xy.2 : ZMod (8 * g))).1.val : ZMod 8) = (xy.2 : ZMod 8) := (ZMod.natCast_eq_natCast_iff _ _ 8).2 (h1 xy.2)
        rw [hx8, hy8]; exact him1
      exact Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (ZMod.val_lt (e8g (xy.1 : ZMod (8 * g))).1),
          Finset.mem_range.2 (ZMod.val_lt (e8g (xy.2 : ZMod (8 * g))).1)⟩, hc8, hpri8, him8⟩,
         Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (ZMod.val_lt (e8g (xy.1 : ZMod (8 * g))).2),
          Finset.mem_range.2 (ZMod.val_lt (e8g (xy.2 : ZMod (8 * g))).2)⟩, hcg⟩⟩
    · intro xy1 h1 xy2 h2 heq
      rcases Finset.mem_product.1 (Finset.mem_filter.1 h1).1 with ⟨hx1, hy1⟩
      rcases Finset.mem_product.1 (Finset.mem_filter.1 h2).1 with ⟨hx2, hy2⟩
      have hxe : e8g (xy1.1 : ZMod (8 * g)) = e8g (xy2.1 : ZMod (8 * g)) :=
        Prod.ext (ZMod.val_injective 8 (congrArg (fun t => t.1.1) heq))
          (ZMod.val_injective g (congrArg (fun t => t.2.1) heq))
      have hye : e8g (xy1.2 : ZMod (8 * g)) = e8g (xy2.2 : ZMod (8 * g)) :=
        Prod.ext (ZMod.val_injective 8 (congrArg (fun t => t.1.2) heq))
          (ZMod.val_injective g (congrArg (fun t => t.2.2) heq))
      have hxv := congrArg ZMod.val (e8g.injective hxe)
      have hyv := congrArg ZMod.val (e8g.injective hye)
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hx1), ZMod.val_natCast_of_lt (Finset.mem_range.1 hx2)] at hxv
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hy1), ZMod.val_natCast_of_lt (Finset.mem_range.1 hy2)] at hyv
      exact Prod.ext hxv hyv
    · rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ hmem
      rcases Finset.mem_product.1 hmem with ⟨h1, h2⟩
      rcases Finset.mem_filter.1 h1 with ⟨hp1, hc1, hpri1, him1⟩
      rcases Finset.mem_filter.1 h2 with ⟨hp2, hc2⟩
      rcases Finset.mem_product.1 hp1 with ⟨hx1, hy1⟩
      rcases Finset.mem_product.1 hp2 with ⟨hx2, hy2⟩
      set X := (e8g.symm ((x1 : ZMod 8), (x2 : ZMod g))).val
      set Y := (e8g.symm ((y1 : ZMod 8), (y2 : ZMod g))).val
      have hXe : e8g (X : ZMod (8 * g)) = ((x1 : ZMod 8), (x2 : ZMod g)) := by
        dsimp [X]; rw [ZMod.natCast_zmod_val, e8g.apply_symm_apply]
      have hYe : e8g (Y : ZMod (8 * g)) = ((y1 : ZMod 8), (y2 : ZMod g)) := by
        dsimp [Y]; rw [ZMod.natCast_zmod_val, e8g.apply_symm_apply]
      have hX8 : X ≡ x1 [MOD 8] := (ZMod.natCast_eq_natCast_iff X x1 8).1 (by have := congrArg Prod.fst hXe; simpa [e8g, ZMod.chineseRemainder] using this)
      have hY8 : Y ≡ y1 [MOD 8] := (ZMod.natCast_eq_natCast_iff Y y1 8).1 (by have := congrArg Prod.fst hYe; simpa [e8g, ZMod.chineseRemainder] using this)
      have hXg : X ≡ x2 [MOD g] := (ZMod.natCast_eq_natCast_iff X x2 g).1 (by have := congrArg Prod.snd hXe; simpa [e8g, ZMod.chineseRemainder] using this)
      have hYg : Y ≡ y2 [MOD g] := (ZMod.natCast_eq_natCast_iff Y y2 g).1 (by have := congrArg Prod.snd hYe; simpa [e8g, ZMod.chineseRemainder] using this)
      have hcopX : Nat.Coprime (X ^ 2 + Y ^ 2) (8 * g) :=
        Nat.Coprime.mul_right (by rw [Nat.coprime_iff_gcd_eq_one, ((hX8.pow 2).add (hY8.pow 2)).gcd_eq]; exact hc1.gcd_eq_one)
          (by rw [Nat.coprime_iff_gcd_eq_one, ((hXg.pow 2).add (hYg.pow 2)).gcd_eq]; exact hc2.gcd_eq_one)
      have hpriX : Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary ⟨(X : ℤ), (Y : ℤ)⟩ := by
        unfold Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary at hpri1 ⊢
        dsimp only at hpri1 ⊢
        have hX8' : X % 8 = x1 % 8 := hX8; have hY8' : Y % 8 = y1 % 8 := hY8; omega
      have himX : ((⟨(X : ℤ), (Y : ℤ)⟩ * z).im : ZMod 8) = 1 := by
        simp only [gmul_im, Int.cast_add, Int.cast_mul, Int.cast_natCast] at him1 ⊢
        rw [(ZMod.natCast_eq_natCast_iff X x1 8).2 hX8, (ZMod.natCast_eq_natCast_iff Y y1 8).2 hY8]; exact him1
      refine ⟨(X, Y), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (ZMod.val_lt _), Finset.mem_range.2 (ZMod.val_lt _)⟩, hcopX, hpriX, himX⟩, ?_⟩
      simp only [hXe, hYe, ZMod.val_natCast_of_lt (Finset.mem_range.1 hx1),
        ZMod.val_natCast_of_lt (Finset.mem_range.1 hy1),
        ZMod.val_natCast_of_lt (Finset.mem_range.1 hx2),
        ZMod.val_natCast_of_lt (Finset.mem_range.1 hy2)]
    · intro xy _
      have h2 : ∀ n : ℕ, (g : ℤ) ∣ ((n : ℤ) - ((e8g (n : ZMod (8 * g))).2.val : ℤ)) := fun n => by
        have h : (e8g (n : ZMod (8 * g))).2.val ≡ n [MOD g] := by
          have : (e8g (n : ZMod (8 * g))).2 = (n : ZMod g) := by simp [e8g, ZMod.chineseRemainder]
          rw [this]; exact (by rw [ZMod.val_natCast]; exact Nat.mod_modEq n g)
        exact (Int.natCast_modEq_iff.2 h).dvd
      -- psiMod g w z depends only on w mod g (by symmetry of (w * z).im = (z * w).im!)
      have hcomm1 : psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z = psiMod g z ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ := by
        unfold psiMod; refine Finset.prod_congr rfl fun p _ => by rw [mul_comm]
      have hcomm2 : psiMod g ⟨((e8g (xy.1 : ZMod (8 * g))).2.val : ℤ), ((e8g (xy.2 : ZMod (8 * g))).2.val : ℤ)⟩ z =
          psiMod g z ⟨((e8g (xy.1 : ZMod (8 * g))).2.val : ℤ), ((e8g (xy.2 : ZMod (8 * g))).2.val : ℤ)⟩ := by
        unfold psiMod; refine Finset.prod_congr rfl fun p _ => by rw [mul_comm]
      rw [hcomm1, hcomm2]
      exact psiMod_mod_congr (h2 xy.1) (h2 xy.2)
  -- Step 2: Evaluate (∑_{xy ∈ Ug} psiMod g ⟨xy.1, xy.2⟩ z) / gPhi g = psiAvg g by induction on g
  have hg_avg : ∀ (m : ℕ), 1 ≤ m → Odd m → Squarefree m → Nat.Coprime m z.norm.natAbs →
      (∑ xy ∈ (Finset.range m ×ˢ Finset.range m).filter (fun xy => Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) m),
        psiMod m ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z) / (gPhi ((m : ℕ) : GaussianInt) : ℝ) = psiAvg m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm hm_odd hm_sqf hm_cop
      by_cases hm1 : m = 1
      · subst hm1
        have hU1 : (Finset.range 1 ×ˢ Finset.range 1).filter (fun xy => Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) 1) = {(0, 0)} := by
          decide
        rw [hU1, Finset.sum_singleton, psiMod_one, psiAvg_one, Nat.cast_one, gPhi_one, Nat.cast_one, div_one]
      · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
        rcases hpm with ⟨k, rfl⟩
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by subst hk0; simp at hm
        have hp_odd : Odd p := Odd.of_dvd_nat hm_odd (dvd_mul_right p k)
        have hk_odd : Odd k := Odd.of_dvd_nat hm_odd (dvd_mul_left k p)
        have hnot_pk : ¬ p ∣ k := fun hd => hp.not_isUnit (hm_sqf p (mul_dvd_mul_left p hd))
        have hcop_pk : Nat.Coprime p k := hp.coprime_iff_not_dvd.2 hnot_pk
        have hk_sqf : Squarefree k := hm_sqf.squarefree_of_dvd (dvd_mul_left k p)
        have hp_cop : Nat.Coprime p z.norm.natAbs := hm_cop.coprime_dvd_left (dvd_mul_right p k)
        have hk_cop : Nat.Coprime k z.norm.natAbs := hm_cop.coprime_dvd_left (dvd_mul_left k p)
        have hk_lt : k < p * k := lt_mul_of_one_lt_left (by omega) hp.one_lt
        have : NeZero p := ⟨hp.ne_zero⟩
        have : NeZero k := ⟨by omega⟩
        have : NeZero (p * k) := ⟨by positivity⟩
        let epk := ZMod.chineseRemainder hcop_pk
        -- Factor the sum over U_{p*k} as (sum over U_p) * (sum over U_k) via CRT!
        have hsum_mul : (∑ xy ∈ (Finset.range (p * k) ×ˢ Finset.range (p * k)).filter (fun xy => Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) (p * k)),
              psiMod (p * k) ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z) =
            (∑ xy ∈ (Finset.range p ×ˢ Finset.range p).filter (fun xy => Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) p),
              psiMod p ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z) *
            (∑ xy ∈ (Finset.range k ×ˢ Finset.range k).filter (fun xy => Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) k),
              psiMod k ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          refine Finset.sum_bij (fun xy _ =>
              (((epk (xy.1 : ZMod (p * k))).1.val, (epk (xy.2 : ZMod (p * k))).1.val),
               ((epk (xy.1 : ZMod (p * k))).2.val, (epk (xy.2 : ZMod (p * k))).2.val))) ?_ ?_ ?_ ?_
          · intro xy hxy
            have hcop_xy := (Finset.mem_filter.1 hxy).2
            have h1 : ∀ n : ℕ, (epk (n : ZMod (p * k))).1.val ≡ n [MOD p] := fun n => by
              have : (epk (n : ZMod (p * k))).1 = (n : ZMod p) := by simp [epk, ZMod.chineseRemainder]
              rw [this]; exact (by rw [ZMod.val_natCast]; exact Nat.mod_modEq n p)
            have h2 : ∀ n : ℕ, (epk (n : ZMod (p * k))).2.val ≡ n [MOD k] := fun n => by
              have : (epk (n : ZMod (p * k))).2 = (n : ZMod k) := by simp [epk, ZMod.chineseRemainder]
              rw [this]; exact (by rw [ZMod.val_natCast]; exact Nat.mod_modEq n k)
            exact Finset.mem_product.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (ZMod.val_lt _), Finset.mem_range.2 (ZMod.val_lt _)⟩,
                by rw [Nat.coprime_iff_gcd_eq_one, (((h1 xy.1).pow 2).add ((h1 xy.2).pow 2)).gcd_eq]; exact (hcop_xy.coprime_dvd_right (dvd_mul_right p k)).gcd_eq_one⟩,
               Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (ZMod.val_lt _), Finset.mem_range.2 (ZMod.val_lt _)⟩,
                by rw [Nat.coprime_iff_gcd_eq_one, (((h2 xy.1).pow 2).add ((h2 xy.2).pow 2)).gcd_eq]; exact (hcop_xy.coprime_dvd_right (dvd_mul_left k p)).gcd_eq_one⟩⟩
          · intro xy1 h1 xy2 h2 heq
            rcases Finset.mem_product.1 (Finset.mem_filter.1 h1).1 with ⟨hx1, hy1⟩
            rcases Finset.mem_product.1 (Finset.mem_filter.1 h2).1 with ⟨hx2, hy2⟩
            have hxe : epk (xy1.1 : ZMod (p * k)) = epk (xy2.1 : ZMod (p * k)) :=
              Prod.ext (ZMod.val_injective p (congrArg (fun t => t.1.1) heq))
                (ZMod.val_injective k (congrArg (fun t => t.2.1) heq))
            have hye : epk (xy1.2 : ZMod (p * k)) = epk (xy2.2 : ZMod (p * k)) :=
              Prod.ext (ZMod.val_injective p (congrArg (fun t => t.1.2) heq))
                (ZMod.val_injective k (congrArg (fun t => t.2.2) heq))
            have hxv := congrArg ZMod.val (epk.injective hxe)
            have hyv := congrArg ZMod.val (epk.injective hye)
            rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hx1), ZMod.val_natCast_of_lt (Finset.mem_range.1 hx2)] at hxv
            rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hy1), ZMod.val_natCast_of_lt (Finset.mem_range.1 hy2)] at hyv
            exact Prod.ext hxv hyv
          · rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ hmem
            rcases Finset.mem_product.1 hmem with ⟨h1, h2⟩
            rcases Finset.mem_filter.1 h1 with ⟨hp1, hc1⟩
            rcases Finset.mem_filter.1 h2 with ⟨hp2, hc2⟩
            rcases Finset.mem_product.1 hp1 with ⟨hx1, hy1⟩
            rcases Finset.mem_product.1 hp2 with ⟨hx2, hy2⟩
            set X := (epk.symm ((x1 : ZMod p), (x2 : ZMod k))).val
            set Y := (epk.symm ((y1 : ZMod p), (y2 : ZMod k))).val
            have hXe : epk (X : ZMod (p * k)) = ((x1 : ZMod p), (x2 : ZMod k)) := by
              dsimp [X]; rw [ZMod.natCast_zmod_val, epk.apply_symm_apply]
            have hYe : epk (Y : ZMod (p * k)) = ((y1 : ZMod p), (y2 : ZMod k)) := by
              dsimp [Y]; rw [ZMod.natCast_zmod_val, epk.apply_symm_apply]
            have hXp : X ≡ x1 [MOD p] := (ZMod.natCast_eq_natCast_iff X x1 p).1 (by have := congrArg Prod.fst hXe; simpa [epk, ZMod.chineseRemainder] using this)
            have hYp : Y ≡ y1 [MOD p] := (ZMod.natCast_eq_natCast_iff Y y1 p).1 (by have := congrArg Prod.fst hYe; simpa [epk, ZMod.chineseRemainder] using this)
            have hXk : X ≡ x2 [MOD k] := (ZMod.natCast_eq_natCast_iff X x2 k).1 (by have := congrArg Prod.snd hXe; simpa [epk, ZMod.chineseRemainder] using this)
            have hYk : Y ≡ y2 [MOD k] := (ZMod.natCast_eq_natCast_iff Y y2 k).1 (by have := congrArg Prod.snd hYe; simpa [epk, ZMod.chineseRemainder] using this)
            have hcopX : Nat.Coprime (X ^ 2 + Y ^ 2) (p * k) :=
              Nat.Coprime.mul_right (by rw [Nat.coprime_iff_gcd_eq_one, ((hXp.pow 2).add (hYp.pow 2)).gcd_eq]; exact hc1.gcd_eq_one)
                (by rw [Nat.coprime_iff_gcd_eq_one, ((hXk.pow 2).add (hYk.pow 2)).gcd_eq]; exact hc2.gcd_eq_one)
            refine ⟨(X, Y), Finset.mem_filter.2 ⟨Finset.mem_product.2
              ⟨Finset.mem_range.2 (ZMod.val_lt _), Finset.mem_range.2 (ZMod.val_lt _)⟩, hcopX⟩, ?_⟩
            simp only [hXe, hYe, ZMod.val_natCast_of_lt (Finset.mem_range.1 hx1),
              ZMod.val_natCast_of_lt (Finset.mem_range.1 hy1),
              ZMod.val_natCast_of_lt (Finset.mem_range.1 hx2),
              ZMod.val_natCast_of_lt (Finset.mem_range.1 hy2)]
          · intro xy _
            rw [psiMod_mul_of_coprime hcop_pk]
            have h1 : ∀ n : ℕ, (p : ℤ) ∣ ((n : ℤ) - ((epk (n : ZMod (p * k))).1.val : ℤ)) := fun n => by
              have h : (epk (n : ZMod (p * k))).1.val ≡ n [MOD p] := by
                have : (epk (n : ZMod (p * k))).1 = (n : ZMod p) := by simp [epk, ZMod.chineseRemainder]
                rw [this]; exact (by rw [ZMod.val_natCast]; exact Nat.mod_modEq n p)
              exact (Int.natCast_modEq_iff.2 h).dvd
            have h2 : ∀ n : ℕ, (k : ℤ) ∣ ((n : ℤ) - ((epk (n : ZMod (p * k))).2.val : ℤ)) := fun n => by
              have h : (epk (n : ZMod (p * k))).2.val ≡ n [MOD k] := by
                have : (epk (n : ZMod (p * k))).2 = (n : ZMod k) := by simp [epk, ZMod.chineseRemainder]
                rw [this]; exact (by rw [ZMod.val_natCast]; exact Nat.mod_modEq n k)
              exact (Int.natCast_modEq_iff.2 h).dvd
            have hmp : psiMod p ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z =
                psiMod p ⟨((epk (xy.1 : ZMod (p * k))).1.val : ℤ), ((epk (xy.2 : ZMod (p * k))).1.val : ℤ)⟩ z := by
              have hc1 : psiMod p ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z = psiMod p z ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ := by
                unfold psiMod; exact Finset.prod_congr rfl fun r _ => by rw [mul_comm]
              have hc2 : psiMod p ⟨((epk (xy.1 : ZMod (p * k))).1.val : ℤ), ((epk (xy.2 : ZMod (p * k))).1.val : ℤ)⟩ z =
                  psiMod p z ⟨((epk (xy.1 : ZMod (p * k))).1.val : ℤ), ((epk (xy.2 : ZMod (p * k))).1.val : ℤ)⟩ := by
                unfold psiMod; exact Finset.prod_congr rfl fun r _ => by rw [mul_comm]
              rw [hc1, hc2]; exact psiMod_mod_congr (h1 xy.1) (h1 xy.2)
            have hmk : psiMod k ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z =
                psiMod k ⟨((epk (xy.1 : ZMod (p * k))).2.val : ℤ), ((epk (xy.2 : ZMod (p * k))).2.val : ℤ)⟩ z := by
              have hc1 : psiMod k ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z = psiMod k z ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ := by
                unfold psiMod; exact Finset.prod_congr rfl fun r _ => by rw [mul_comm]
              have hc2 : psiMod k ⟨((epk (xy.1 : ZMod (p * k))).2.val : ℤ), ((epk (xy.2 : ZMod (p * k))).2.val : ℤ)⟩ z =
                  psiMod k z ⟨((epk (xy.1 : ZMod (p * k))).2.val : ℤ), ((epk (xy.2 : ZMod (p * k))).2.val : ℤ)⟩ := by
                unfold psiMod; exact Finset.prod_congr rfl fun r _ => by rw [mul_comm]
              rw [hc1, hc2]; exact psiMod_mod_congr (h2 xy.1) (h2 xy.2)
            rw [hmp, hmk]
        rw [hsum_mul, gPhi_natCast_mul hp.one_le hk1 hcop_pk, Nat.cast_mul, mul_div_mul_comm,
          sum_psiMod_units_mod_prime hp hp_odd hp_cop, ih k hk_lt hk1 hk_odd hk_sqf hk_cop,
          psiAvg_mul_of_coprime hcop_pk]
  rw [hsplit8g, gPhi_natCast_mul (by omega : 1 ≤ 8) hg hcop8g, gPhi_eight, Nat.cast_mul,
    card_primary_im1_mod8 hz_re hz_im, mul_div_mul_comm, hg_avg g hg hg_odd hg_sqf hcop_gz]
  norm_num

end LocalPsiModUnits

end

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
