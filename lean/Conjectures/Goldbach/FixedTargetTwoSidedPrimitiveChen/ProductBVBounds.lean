import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.SmallPrimeSieve

/-!
# Two-Sided Primitive Chen: Product Sieve BV Bridge, Term 1 Lower Bound, and Term 2 Upper Bound

This module provides:
1. The `BoundingSieve` wrapper `p2Sieve` for medium primes `P₂(K₀, N, u)` with
   `HasDimensionOneLocalProductBound` and exact `suzukiVProduct` / `mainSum` formulas.
2. The universal CRT product-sieve AP expansion and 3-way injective Bombieri-Vinogradov
   error bound over `(q, d1, d2) ↦ q * d1 * d2`.
3. `term1_lower`: the exact Rosser-Iwaniec lower bound for `roughSet K0 N` using
   the product sieve inequality `B₁ A₂ - (B₁ - A₁) B₂ ≤ 1_{U₁} 1_{U₂}`.
4. `term2_upper`: the exact Rosser-Iwaniec upper bound for `∑_{q ∈ [zM, yM]} |sliceSet K0 N q|`
   using `B₁ B₂` and `A2Upper.upper_general` / `CtsThreeHalves.upper_at_three_halves` / `A2B.a2b`.
-/

namespace TwoSidedPrimitiveChen

open scoped BigOperators
open Finset Filter Topology
open Classical
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open GoldbachRoughFifth
open OAI.LargePrimeGaps

/-! ### Section 1: `BoundingSieve` Wrapper for `P₂(K₀, N, u)` -/

/-- Dummy-support `BoundingSieve` carrying `prodPrimes = P2Prod K0 N u` and
`nu = progressionDensity`, used directly with explicit Rosser weights. -/
noncomputable def p2Sieve (K0 : ℝ) (N u : ℕ) (hy2 : 2 ≤ y0 K0 N) : BoundingSieve where
  support := ∅
  prodPrimes := P2Prod K0 N u
  prodPrimes_squarefree := P2Prod_squarefree K0 N u
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 1
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime := fun p hp _ => by
    rw [progressionDensity_prime hp]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact div_pos one_pos (by linarith)
  nu_lt_one_of_prime := fun p hp hd => by
    have hmem : p ∈ P2 K0 N u := by
      rw [← P2Prod_primeFactors]
      exact Nat.mem_primeFactors.mpr ⟨hp, hd, (P2Prod_squarefree K0 N u).ne_zero⟩
    have hgt : y0 K0 N < p := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hmem).1).1
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    rw [progressionDensity_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Uniform dimension-one local product bound for `p2Sieve` (for any `K0, N, u`). -/
theorem p2Sieve_local :
    ∃ Kloc : ℝ, 2 ≤ Kloc ∧ ∀ (K0 : ℝ) (N u : ℕ) (hy2 : 2 ≤ y0 K0 N),
      HasDimensionOneLocalProductBound (p2Sieve K0 N u hy2) Kloc := by
  obtain ⟨J, _, hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J, le_max_left _ _, ?_⟩
  intro K0 N u hy2 z₁ z₂ hz₁ hz₁₂
  let B := (P2Prod K0 N u).primeFactors.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂)
  have hprime : ∀ q ∈ B, q.Prime ∧ 2 < q := by
    intro q hq
    have hm : q ∈ P2 K0 N u := by
      rw [← P2Prod_primeFactors]; exact (Finset.mem_filter.mp hq).1
    have hP : q.Prime := (Finset.mem_filter.mp hm).2.1
    have hgt : y0 K0 N < q := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).1
    exact ⟨hP, by omega⟩
  change (∏ p ∈ B, (1 - progressionDensity p)⁻¹) ≤ _
  calc (∏ p ∈ B, (1 - progressionDensity p)⁻¹)
      = ∏ p ∈ B, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [progressionDensity_prime (hprime p hp).1]
    _ ≤ Real.log z₂ / Real.log z₁ * (1 + J / Real.log z₁) :=
        hbound B hprime z₁ z₂ hz₁ hz₁₂ (fun _ hq => (Finset.mem_filter.mp hq).2)
    _ ≤ Real.log z₂ / Real.log z₁ * (1 + max 2 J / Real.log z₁) := by
        have hla : 0 < Real.log z₁ := Real.log_pos (by linarith)
        have hlb : 0 ≤ Real.log z₂ := Real.log_nonneg (by linarith)
        gcongr
        exact le_max_right _ _

lemma p2Sieve_supportedBelow_eq {K0 : ℝ} {N u z : ℕ} {hy2 : 2 ≤ y0 K0 N} (huz : u ≤ z) :
    suzukiSupportedBelow (p2Sieve K0 N u hy2) z = P2 K0 N u := by
  unfold suzukiSupportedBelow
  change (P2Prod K0 N u).primeFactors.filter (fun p => p < z) = P2 K0 N u
  rw [P2Prod_primeFactors]
  apply Finset.filter_eq_self.mpr
  intro p hp
  have hlt : p < u := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2
  omega

lemma p2Sieve_suzukiVProduct_eq {K0 : ℝ} {N u z : ℕ} {hy2 : 2 ≤ y0 K0 N} (huz : u ≤ z) :
    suzukiVProduct (p2Sieve K0 N u hy2) (z : ℝ) = V2 K0 N u := by
  unfold suzukiVProduct V2
  change (∏ p ∈ (P2Prod K0 N u).primeFactors.filter (fun p : ℕ => (p : ℝ) < (z : ℝ)),
    (1 - progressionDensity p)) = _
  rw [P2Prod_primeFactors]
  have hfilt : (P2 K0 N u).filter (fun p : ℕ => (p : ℝ) < (z : ℝ)) = P2 K0 N u := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    have hlt : p < u := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2
    exact_mod_cast lt_of_lt_of_le hlt huz
  rw [hfilt]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [progressionDensity_prime (Finset.mem_filter.mp hp).2.1]

lemma p2Sieve_mainSum_eq {K0 : ℝ} {N u : ℕ} {hy2 : 2 ≤ y0 K0 N} (w : ℕ → ℝ) :
    (p2Sieve K0 N u hy2).mainSum w =
      ∑ d2 ∈ (P2Prod K0 N u).divisors, w d2 / (d2.totient : ℝ) := by
  unfold BoundingSieve.mainSum
  change (∑ d2 ∈ (P2Prod K0 N u).divisors, w d2 * progressionDensity d2) = _
  refine Finset.sum_congr rfl fun d2 _ => ?_
  change w d2 * ((d2.totient : ℝ))⁻¹ = w d2 / (d2.totient : ℝ)
  rw [div_eq_mul_inv]

lemma V2_pos (K0 : ℝ) (N u : ℕ) (hy2 : 2 ≤ y0 K0 N) : 0 < V2 K0 N u := by
  unfold V2
  refine Finset.prod_pos fun q hq => ?_
  have hgt : y0 K0 N < q := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hq).1).1
  have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by omega)
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

lemma V1_pos {K0 : ℝ} {N : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N) : 0 < V1 K0 N := by
  unfold V1
  refine Finset.prod_pos fun q hq => ?_
  have h3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  unfold localCount
  split_ifs with hqsm
  · have h5 : 5 ≤ q := (Q0_props h12 hN (Finset.mem_filter.mp hqsm).1).2.1
    have h5R : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h5
    push_cast
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  · have h3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h3
    push_cast
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

lemma VallNotN_ge_V (N y : ℕ) : Taske724d7d203de1af512de02c5_V y ≤ VallNotN N y := by
  unfold Taske724d7d203de1af512de02c5_V VallNotN
  have hsub : (Finset.Icc 3 (y - 1)).filter (fun q => q.Prime ∧ ¬ q ∣ N) ⊆
      (Finset.Icc 3 (y - 1)).filter Nat.Prime := by
    intro q hq
    obtain ⟨hI, hP, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hI, hP⟩
  exact prod_subset_ge_of_mem_Icc01 hsub
    (fun q hq => by
      have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have : 0 < (q : ℝ) - 1 := by linarith
      exact sub_nonneg.mpr ((div_le_one this).mpr (by linarith)))
    (fun q hq => by
      have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have : 0 < (q : ℝ) - 1 := by linarith
      exact sub_le_self 1 (by positivity))

/-! ### Section 2: CRT Product-Sieve Expansion and Injective BV Error Bound -/

/-- Weighted prime sum on `Ioc (N / 3) (2 * N / 3)` with extra divisor `q ∣ N - p`,
small weight `w1` on `P1Prod`, and medium weight `w2` on `P2Prod u`. -/
noncomputable def prodWeightedSum (K0 : ℝ) (N u q : ℕ) (w1 w2 : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter (fun p => q ∣ (N - p)),
    bvPrimeWeight p *
      (∑ d1 ∈ (P1Prod K0 N).divisors, w1 d1 * (if badDiv K0 N d1 p then 1 else 0)) *
      (∑ d2 ∈ (P2Prod K0 N u).divisors, w2 d2 * (if d2 ∣ (N - p) then 1 else 0))

/-- Exact CRT congruence reduction for a single triple `(q, d1, d2)` and residue `a ∈ resSet d1`. -/
lemma crt_single_class_eq {K0 : ℝ} {N u q d1 d2 a : ℕ}
    (h12 : 12 ∣ N) (hN : 12 ≤ N)
    (hq_cop_N : Nat.Coprime q N) (hq_cop_d1 : Nat.Coprime q d1) (hq_cop_d2 : Nat.Coprime q d2)
    (hd1 : d1 ∣ P1Prod K0 N) (hd2 : d2 ∣ P2Prod K0 N u)
    (ha : a ∈ resSet K0 N d1) :
    ∃ c : ℕ, c < q * d1 * d2 ∧ Nat.Coprime c (q * d1 * d2) ∧
      (∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter (fun p =>
          q ∣ (N - p) ∧ d2 ∣ (N - p) ∧ HMod.hMod p d1 = a), bvPrimeWeight p) =
        bvAPMass bvPrimeWeight (N / 3) (2 * N / 3) (q * d1 * d2) c := by
  have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero (P1Prod_squarefree K0 N).ne_zero)
  have hd2_pos : 0 < d2 := Nat.pos_of_dvd_of_pos hd2 (Nat.pos_of_ne_zero (P2Prod_squarefree K0 N u).ne_zero)
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.coprime_zero_left] at hq_cop_N
    omega
  have hd1_cop_d2 : Nat.Coprime d1 d2 :=
    (P1Prod_coprime_P2Prod K0 N u).coprime_dvd_left hd1 |>.coprime_dvd_right hd2
  have hcop_d1_qd2 : Nat.Coprime d1 (q * d2) :=
    Nat.Coprime.mul_right hq_cop_d1.symm hd1_cop_d2
  have hqd2_cop_N : Nat.Coprime (q * d2) N :=
    Nat.Coprime.mul_left hq_cop_N ((P2Prod_coprime_N K0 N u).coprime_dvd_left hd2)
  obtain ⟨ha_lt, ha_cop⟩ := resSet_coprime h12 hN hd1 ha
  let x := (Nat.chineseRemainder hcop_d1_qd2 a (HMod.hMod N (q * d2))).1
  let m := q * d1 * d2
  have hm_eq : m = d1 * (q * d2) := by dsimp [m]; ring
  have hm_pos : 0 < m := by positivity
  let c := HMod.hMod x m
  have hc_lt : c < m := Nat.mod_lt x hm_pos
  have hc_d1 : HMod.hMod c d1 = a := by
    have h1 : HMod.hMod x d1 = HMod.hMod a d1 :=
      (Nat.chineseRemainder hcop_d1_qd2 a (HMod.hMod N (q * d2))).2.1
    have hd1_m : d1 ∣ m := hm_eq ▸ dvd_mul_right d1 (q * d2)
    dsimp [c]
    rw [Nat.mod_mod_of_dvd x hd1_m, h1, Nat.mod_eq_of_lt ha_lt]
  have hc_qd2 : HMod.hMod c (q * d2) = HMod.hMod N (q * d2) := by
    have h2 : HMod.hMod x (q * d2) = HMod.hMod (HMod.hMod N (q * d2)) (q * d2) :=
      (Nat.chineseRemainder hcop_d1_qd2 a (HMod.hMod N (q * d2))).2.2
    have hqd2_m : q * d2 ∣ m := hm_eq ▸ dvd_mul_left (q * d2) d1
    dsimp [c]
    rw [Nat.mod_mod_of_dvd x hqd2_m, h2, Nat.mod_mod]
  have hc_cop : Nat.Coprime c m := by
    rw [hm_eq]
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hc_d1]
      exact ha_cop
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hc_qd2, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hqd2_cop_N.symm
  refine ⟨c, hc_lt, hc_cop, ?_⟩
  unfold bvAPMass
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hpLo, hpHi⟩, hqp, hd2p, hpd1⟩
    refine ⟨⟨hpLo, hpHi⟩, ?_⟩
    have hpN : p ≤ N := by omega
    have hqd2_dvd : q * d2 ∣ N - p := hq_cop_d2.mul_dvd_of_dvd_of_dvd hqp hd2p
    have hmod_qd2 : HMod.hMod p (q * d2) = HMod.hMod N (q * d2) :=
      (Nat.modEq_iff_dvd' hpN).mpr hqd2_dvd
    have h1 : p ≡ c [MOD d1] := by change HMod.hMod p d1 = HMod.hMod c d1; rw [hpd1, hc_d1]
    have h2 : p ≡ c [MOD q * d2] := by
      change HMod.hMod p (q * d2) = HMod.hMod c (q * d2); rw [hmod_qd2, hc_qd2]
    have h3 : p ≡ c [MOD d1 * (q * d2)] := (Nat.modEq_and_modEq_iff_modEq_mul hcop_d1_qd2).mp ⟨h1, h2⟩
    have h3' : p ≡ c [MOD q * d1 * d2] := by rwa [← hm_eq] at h3
    exact h3'
  · rintro ⟨⟨hpLo, hpHi⟩, hmod⟩
    have hpN : p ≤ N := by omega
    have hmod' : p ≡ c [MOD d1 * (q * d2)] := by
      have h0 : p ≡ c [MOD m] := hmod
      rwa [hm_eq] at h0
    have ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop_d1_qd2).mpr hmod'
    change HMod.hMod p d1 = HMod.hMod c d1 at h1
    change HMod.hMod p (q * d2) = HMod.hMod c (q * d2) at h2
    rw [hc_d1] at h1
    rw [hc_qd2] at h2
    have hqd2_dvd : q * d2 ∣ N - p := (Nat.modEq_iff_dvd' hpN).mp h2
    exact ⟨⟨hpLo, hpHi⟩, (dvd_mul_right q d2).trans hqd2_dvd,
      (dvd_mul_left d2 q).trans hqd2_dvd, h1⟩

/-- Error bound for a single modulus `m` and coprime class `c < m` on `Ioc (N/3) (2N/3)`. -/
lemma single_class_ap_error {N m c : ℕ} (h12 : 12 ∣ N) (hc : c < m) (hcop : Nat.Coprime c m) :
    |bvAPMass bvPrimeWeight (N / 3) (2 * N / 3) m c - ((Mof N : ℝ) / 2) / (m.totient : ℝ)| ≤
      (endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) +
      (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) +
      (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) := by
  have hxy : N / 3 ≤ 2 * N / 3 := by omega
  have hyN : 2 * N / 3 ≤ N := by omega
  have hmain : ((2 * N / 3 : ℕ) : ℝ) / (m.totient : ℝ) - ((N / 3 : ℕ) : ℝ) / (m.totient : ℝ) =
      ((Mof N : ℝ) / 2) / (m.totient : ℝ) := by
    obtain ⟨k, rfl⟩ := h12
    have h1 : 2 * (12 * k) / 3 = 8 * k := by omega
    have h2 : 12 * k / 3 = 4 * k := by omega
    have h3 : Mof (12 * k) = 8 * k := by unfold Mof; omega
    rw [h1, h2, h3]; push_cast; ring
  have h1 := bvAPMass_prime_error_from_prefix hxy hyN m c (fun y => (y : ℝ) / (m.totient : ℝ))
  rw [hmain] at h1
  have heq_ap : ∀ Y : ℕ,
      bvAPMass ArithmeticFunction.vonMangoldt 0 Y m c =
        residuePrefix ArithmeticFunction.vonMangoldt Y m c := by
    intro Y
    unfold bvAPMass residuePrefix residueSlice
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_filter, Nat.mod_eq_of_lt hc]
  have he1 : |bvAPMass ArithmeticFunction.vonMangoldt 0 (2 * N / 3) m c -
      ((2 * N / 3 : ℕ) : ℝ) / (m.totient : ℝ)| ≤ (endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) := by
    rw [heq_ap]; exact endpointClassError_le (2 * N / 3) hc hcop
  have he2 : |bvAPMass ArithmeticFunction.vonMangoldt 0 (N / 3) m c -
      ((N / 3 : ℕ) : ℝ) / (m.totient : ℝ)| ≤ (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) := by
    rw [heq_ap]; exact endpointClassError_le (N / 3) hc hcop
  linarith

/-- Master error decomposition for `prodWeightedSum K0 N u q w1 w2` for a single `q`. -/
theorem prodWeightedSum_error_le {K0 : ℝ} {N u q D2 : ℕ} {w1 w2 : ℕ → ℝ}
    (h12 : 12 ∣ N) (hN : 12 ≤ N)
    (hq_cop_N : Nat.Coprime q N) (hq_cop_P1 : Nat.Coprime q (P1Prod K0 N))
    (hq_cop_P2 : Nat.Coprime q (P2Prod K0 N u))
    (hw1_supp : ∀ d1 : ℕ, d1 ∣ P1Prod K0 N → ¬ d1.primeFactors.card ≤ 2 * truncT N + 1 → w1 d1 = 0)
    (hw1_bd : ∀ d1 : ℕ, |w1 d1| ≤ 1)
    (hw2_supp : ∀ d2 : ℕ, d2 ∣ P2Prod K0 N u → ¬ d2 < D2 → w2 d2 = 0)
    (hw2_bd : ∀ d2 : ℕ, |w2 d2| ≤ 1) :
    |prodWeightedSum K0 N u q w1 w2 -
      ((Mof N : ℝ) / 2) / (q.totient : ℝ) *
        (∑ d1 ∈ (P1Prod K0 N).divisors, w1 d1 * omega1 K0 N d1) *
        (∑ d2 ∈ (P2Prod K0 N u).divisors, w2 d2 / (d2.totient : ℝ))| ≤
    ∑ d1 ∈ (P1Prod K0 N).divisors.filter (fun d1 => d1.primeFactors.card ≤ 2 * truncT N + 1),
      ∑ d2 ∈ (P2Prod K0 N u).divisors.filter (fun d2 => d2 < D2),
        ((resSet K0 N d1).card : ℝ) *
          ((endpointError ((2 * N / 3 : ℕ) : ℝ) (q * d1 * d2) : ℝ) +
           (endpointError ((N / 3 : ℕ) : ℝ) (q * d1 * d2) : ℝ) +
           (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))) := by
  let D1set := (P1Prod K0 N).divisors.filter (fun d1 => d1.primeFactors.card ≤ 2 * truncT N + 1)
  let D2set := (P2Prod K0 N u).divisors.filter (fun d2 => d2 < D2)
  -- Expand `prodWeightedSum` into a sum over `d1 ∈ D1set, d2 ∈ D2set`
  have hexp : prodWeightedSum K0 N u q w1 w2 =
      ∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
        w1 d1 * w2 d2 *
          ∑ a ∈ resSet K0 N d1,
            ∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter
                (fun p => q ∣ (N - p) ∧ d2 ∣ (N - p) ∧ HMod.hMod p d1 = a),
              bvPrimeWeight p := by
    unfold prodWeightedSum
    have hinner : ∀ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter (fun p => q ∣ (N - p)),
        bvPrimeWeight p *
          (∑ d1 ∈ (P1Prod K0 N).divisors, w1 d1 * (if badDiv K0 N d1 p then 1 else 0)) *
          (∑ d2 ∈ (P2Prod K0 N u).divisors, w2 d2 * (if d2 ∣ (N - p) then 1 else 0)) =
        ∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
          w1 d1 * w2 d2 *
            (if badDiv K0 N d1 p ∧ d2 ∣ (N - p) then bvPrimeWeight p else 0) := by
      intro p _
      have h1 : (∑ d1 ∈ (P1Prod K0 N).divisors, w1 d1 * (if badDiv K0 N d1 p then 1 else 0)) =
          ∑ d1 ∈ D1set, w1 d1 * (if badDiv K0 N d1 p then 1 else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d1 hd1 hnot => ?_
        have hd1_dvd := Nat.dvd_of_mem_divisors hd1
        have hgt : ¬ d1.primeFactors.card ≤ 2 * truncT N + 1 := fun h =>
          hnot (Finset.mem_filter.mpr ⟨hd1, h⟩)
        rw [hw1_supp d1 hd1_dvd hgt, zero_mul]
      have h2 : (∑ d2 ∈ (P2Prod K0 N u).divisors, w2 d2 * (if d2 ∣ (N - p) then 1 else 0)) =
          ∑ d2 ∈ D2set, w2 d2 * (if d2 ∣ (N - p) then 1 else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d2 hd2 hnot => ?_
        have hd2_dvd := Nat.dvd_of_mem_divisors hd2
        have hge : ¬ d2 < D2 := fun h => hnot (Finset.mem_filter.mpr ⟨hd2, h⟩)
        rw [hw2_supp d2 hd2_dvd hge, zero_mul]
      rw [h1, h2, Finset.mul_sum (s := D1set), Finset.sum_mul]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      by_cases hb1 : badDiv K0 N d1 p <;> by_cases hb2 : d2 ∣ (N - p) <;>
        simp [hb1, hb2] <;> ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1 hd1 => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hd1_pos : 0 < d1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd1).1
    have hsplit : (∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter (fun p => q ∣ (N - p)),
        if badDiv K0 N d1 p ∧ d2 ∣ (N - p) then bvPrimeWeight p else 0) =
        ∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter
          (fun p => q ∣ (N - p) ∧ d2 ∣ (N - p) ∧ badDiv K0 N d1 p), bvPrimeWeight p := by
      rw [← Finset.sum_filter, Finset.filter_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter]; tauto
    rw [hsplit]
    have hbi : (Finset.Ioc (N / 3) (2 * N / 3)).filter
        (fun p => q ∣ (N - p) ∧ d2 ∣ (N - p) ∧ badDiv K0 N d1 p) =
        (resSet K0 N d1).biUnion fun a =>
          (Finset.Ioc (N / 3) (2 * N / 3)).filter
            (fun p => q ∣ (N - p) ∧ d2 ∣ (N - p) ∧ HMod.hMod p d1 = a) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_biUnion, badDiv_iff_mem_resSet hd1_pos]
      constructor
      · rintro ⟨hI, hq, hd2, hmem⟩
        exact ⟨HMod.hMod p d1, hmem, hI, hq, hd2, rfl⟩
      · rintro ⟨a, ha, hI, hq, hd2, hmod⟩
        exact ⟨hI, hq, hd2, hmod ▸ ha⟩
    rw [hbi, Finset.sum_biUnion]
    intro a1 _ a2 _ hne
    exact Finset.disjoint_left.mpr fun p h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
  -- Also expand the main term over `D1set × D2set`
  have hmain_exp : ((Mof N : ℝ) / 2) / (q.totient : ℝ) *
        (∑ d1 ∈ (P1Prod K0 N).divisors, w1 d1 * omega1 K0 N d1) *
        (∑ d2 ∈ (P2Prod K0 N u).divisors, w2 d2 / (d2.totient : ℝ)) =
      ∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
        w1 d1 * w2 d2 *
          ∑ _a ∈ resSet K0 N d1, ((Mof N : ℝ) / 2) / ((q * d1 * d2).totient : ℝ) := by
    have h1 : (∑ d1 ∈ (P1Prod K0 N).divisors, w1 d1 * omega1 K0 N d1) =
        ∑ d1 ∈ D1set, w1 d1 * omega1 K0 N d1 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d1 hd1 hnot => ?_
      have hgt : ¬ d1.primeFactors.card ≤ 2 * truncT N + 1 := fun h =>
        hnot (Finset.mem_filter.mpr ⟨hd1, h⟩)
      rw [hw1_supp d1 (Nat.dvd_of_mem_divisors hd1) hgt, zero_mul]
    have h2 : (∑ d2 ∈ (P2Prod K0 N u).divisors, w2 d2 / (d2.totient : ℝ)) =
        ∑ d2 ∈ D2set, w2 d2 / (d2.totient : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d2 hd2 hnot => ?_
      have hge : ¬ d2 < D2 := fun h => hnot (Finset.mem_filter.mpr ⟨hd2, h⟩)
      rw [hw2_supp d2 (Nat.dvd_of_mem_divisors hd2) hge, zero_div]
    rw [h1, h2, Finset.mul_sum (s := D1set), Finset.sum_mul]
    refine Finset.sum_congr rfl fun d1 hd1 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d2 hd2 => ?_
    have hd1_dvd : d1 ∣ P1Prod K0 N := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1
    have hd2_dvd : d2 ∣ P2Prod K0 N u := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1
    have hcop1 : Nat.Coprime q d1 := hq_cop_P1.coprime_dvd_right hd1_dvd
    have hcop2 : Nat.Coprime q d2 := hq_cop_P2.coprime_dvd_right hd2_dvd
    have hcop12 : Nat.Coprime d1 d2 :=
      (P1Prod_coprime_P2Prod K0 N u).coprime_dvd_left hd1_dvd |>.coprime_dvd_right hd2_dvd
    have htot : (q * d1 * d2).totient = q.totient * d1.totient * d2.totient := by
      rw [Nat.totient_mul (Nat.Coprime.mul_left hcop2 hcop12), Nat.totient_mul hcop1]
    rw [Finset.sum_const, nsmul_eq_mul, htot]
    unfold omega1
    push_cast
    ring
  rw [hexp, hmain_exp, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d1 hd1 => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d2 hd2 => ?_)
  have hd1_dvd : d1 ∣ P1Prod K0 N := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1
  have hd2_dvd : d2 ∣ P2Prod K0 N u := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1
  have hcop1 : Nat.Coprime q d1 := hq_cop_P1.coprime_dvd_right hd1_dvd
  have hcop2 : Nat.Coprime q d2 := hq_cop_P2.coprime_dvd_right hd2_dvd
  have hfact : w1 d1 * w2 d2 *
        (∑ a ∈ resSet K0 N d1, ∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter
          (fun p => q ∣ (N - p) ∧ d2 ∣ (N - p) ∧ HMod.hMod p d1 = a), bvPrimeWeight p) -
      w1 d1 * w2 d2 *
        (∑ _a ∈ resSet K0 N d1, ((Mof N : ℝ) / 2) / ((q * d1 * d2).totient : ℝ)) =
      w1 d1 * w2 d2 *
        ∑ a ∈ resSet K0 N d1,
          ((∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter
              (fun p => q ∣ (N - p) ∧ d2 ∣ (N - p) ∧ HMod.hMod p d1 = a), bvPrimeWeight p) -
            ((Mof N : ℝ) / 2) / ((q * d1 * d2).totient : ℝ)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [hfact, abs_mul, abs_mul]
  have hw12 : |w1 d1| * |w2 d2| ≤ 1 := by
    have h1 := hw1_bd d1; have h2 := hw2_bd d2
    have h1n : 0 ≤ |w1 d1| := abs_nonneg _; have h2n : 0 ≤ |w2 d2| := abs_nonneg _
    nlinarith
  have hsum_le : |∑ a ∈ resSet K0 N d1,
      ((∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter
          (fun p => q ∣ (N - p) ∧ d2 ∣ (N - p) ∧ HMod.hMod p d1 = a), bvPrimeWeight p) -
        ((Mof N : ℝ) / 2) / ((q * d1 * d2).totient : ℝ))| ≤
      ((resSet K0 N d1).card : ℝ) *
        ((endpointError ((2 * N / 3 : ℕ) : ℝ) (q * d1 * d2) : ℝ) +
         (endpointError ((N / 3 : ℕ) : ℝ) (q * d1 * d2) : ℝ) +
         (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ a ∈ resSet K0 N d1, _)
        ≤ ∑ _a ∈ resSet K0 N d1,
            ((endpointError ((2 * N / 3 : ℕ) : ℝ) (q * d1 * d2) : ℝ) +
             (endpointError ((N / 3 : ℕ) : ℝ) (q * d1 * d2) : ℝ) +
             (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨c, hc_lt, hc_cop, heq_c⟩ :=
            crt_single_class_eq h12 hN hq_cop_N hcop1 hcop2 hd1_dvd hd2_dvd ha
          rw [heq_c]
          exact single_class_ap_error h12 hc_lt hc_cop
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw12).trans hsum_le

/-- Three-way unique factorization injectivity: `(q, d1, d2) ↦ q * d1 * d2` is injective when
`y0 K0 N < u`, `q` is either `1` or a prime `≥ u`, `d1 ∣ P1Prod K0 N`, `d2 ∣ P2Prod K0 N u`. -/
lemma triple_prod_injective {K0 : ℝ} {N u : ℕ} (hyu : y0 K0 N < u)
    {q1 q2 d1a d1b d2a d2b : ℕ}
    (hq1 : q1 = 1 ∨ (q1.Prime ∧ u ≤ q1)) (hq2 : q2 = 1 ∨ (q2.Prime ∧ u ≤ q2))
    (hd1a : d1a ∣ P1Prod K0 N) (hd1b : d1b ∣ P1Prod K0 N)
    (hd2a : d2a ∣ P2Prod K0 N u) (hd2b : d2b ∣ P2Prod K0 N u)
    (heq : q1 * d1a * d2a = q2 * d1b * d2b) :
    q1 = q2 ∧ d1a = d1b ∧ d2a = d2b := by
  have hrec : ∀ {q d1 d2 : ℕ}, (q = 1 ∨ (q.Prime ∧ u ≤ q)) →
      d1 ∣ P1Prod K0 N → d2 ∣ P2Prod K0 N u →
      d1 = ∏ r ∈ (q * d1 * d2).primeFactors.filter (fun r => r ≤ y0 K0 N), r ∧
      d2 = ∏ r ∈ (q * d1 * d2).primeFactors.filter (fun r => y0 K0 N < r ∧ r < u), r ∧
      q = ∏ r ∈ (q * d1 * d2).primeFactors.filter (fun r => u ≤ r), r := by
    intro q d1 d2 hq hd1 hd2
    have hsf1 : Squarefree d1 := (P1Prod_squarefree K0 N).squarefree_of_dvd hd1
    have hsf2 : Squarefree d2 := (P2Prod_squarefree K0 N u).squarefree_of_dvd hd2
    have hsfq : Squarefree q := by
      rcases hq with rfl | ⟨hP, _⟩
      · exact squarefree_one
      · exact hP.squarefree
    have hd1_ne : d1 ≠ 0 := hsf1.ne_zero
    have hd2_ne : d2 ≠ 0 := hsf2.ne_zero
    have hq_ne : q ≠ 0 := hsfq.ne_zero
    have hpf : (q * d1 * d2).primeFactors = q.primeFactors ∪ d1.primeFactors ∪ d2.primeFactors := by
      rw [Nat.primeFactors_mul (mul_ne_zero hq_ne hd1_ne) hd2_ne, Nat.primeFactors_mul hq_ne hd1_ne]
    have h1sub : d1.primeFactors ⊆ P1 K0 N := by
      rw [← P1Prod_primeFactors]; exact Nat.primeFactors_mono hd1 (P1Prod_squarefree K0 N).ne_zero
    have h2sub : d2.primeFactors ⊆ P2 K0 N u := by
      rw [← P2Prod_primeFactors]; exact Nat.primeFactors_mono hd2 (P2Prod_squarefree K0 N u).ne_zero
    have hq_range : ∀ r ∈ q.primeFactors, u ≤ r := by
      intro r hr
      rcases hq with rfl | ⟨hP, hqu⟩
      · simp at hr
      · rw [hP.primeFactors, Finset.mem_singleton] at hr; omega
    have h1_range : ∀ r ∈ d1.primeFactors, r ≤ y0 K0 N := fun r hr =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (h1sub hr)).1).2
    have h2_range : ∀ r ∈ d2.primeFactors, y0 K0 N < r ∧ r < u := fun r hr =>
      Finset.mem_Ioo.mp (Finset.mem_filter.mp (h2sub hr)).1
    have h1_eq : (q * d1 * d2).primeFactors.filter (fun r => r ≤ y0 K0 N) = d1.primeFactors := by
      rw [hpf]; ext r
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨(hrq | hr1) | hr2, hle⟩
        · have := hq_range r hrq; omega
        · exact hr1
        · have := (h2_range r hr2).1; omega
      · intro hr1; exact ⟨Or.inl (Or.inr hr1), h1_range r hr1⟩
    have h2_eq : (q * d1 * d2).primeFactors.filter (fun r => y0 K0 N < r ∧ r < u) = d2.primeFactors := by
      rw [hpf]; ext r
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨(hrq | hr1) | hr2, hgt, hlt⟩
        · have := hq_range r hrq; omega
        · have := h1_range r hr1; omega
        · exact hr2
      · intro hr2; exact ⟨Or.inr hr2, h2_range r hr2⟩
    have hq_eq : (q * d1 * d2).primeFactors.filter (fun r => u ≤ r) = q.primeFactors := by
      rw [hpf]; ext r
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨(hrq | hr1) | hr2, hge⟩
        · exact hrq
        · have := h1_range r hr1; omega
        · have := (h2_range r hr2).2; omega
      · intro hrq; exact ⟨Or.inl (Or.inl hrq), hq_range r hrq⟩
    rw [h1_eq, h2_eq, hq_eq, Nat.prod_primeFactors_of_squarefree hsf1,
      Nat.prod_primeFactors_of_squarefree hsf2, Nat.prod_primeFactors_of_squarefree hsfq]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨h1a, h2a, hqa⟩ := hrec hq1 hd1a hd2a
  obtain ⟨h1b, h2b, hqb⟩ := hrec hq2 hd1b hd2b
  rw [heq] at h1a h2a hqa
  exact ⟨hqa.trans hqb.symm, h1a.trans h1b.symm, h2a.trans h2b.symm⟩

/-- Eventual Bombieri-Vinogradov bound for the sum of AP errors up to `(N / 3)^(4996 / 10000)`. -/
theorem bv_sum_error_bound (K0 : ℝ) (hK0 : 100 ≤ K0) :
    ∃ Cbv : ℝ, 0 < Cbv ∧ ∀ᶠ N : ℕ in atTop,
      2 * (Real.log (N : ℝ)) ^ (14 : ℕ) *
        (∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊,
          ((endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) +
           (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) +
           (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)))) ≤
      Cbv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) := by
  obtain ⟨M1, hM1, hBV⟩ := roughFifthBVSubHalf (4996 / 10000 : ℝ) (25 : ℝ) (by norm_num) (by norm_num)
  have h13 : Tendsto (fun N : ℕ => ((N / 3 : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨3 * (⌈max b 0⌉₊ + 1), fun N hN => ?_⟩
    have : ⌈max b 0⌉₊ ≤ N / 3 := by omega
    exact (le_max_left b 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast this))
  have h23 : Tendsto (fun N : ℕ => ((2 * N / 3 : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨3 * (⌈max b 0⌉₊ + 1), fun N hN => ?_⟩
    have : ⌈max b 0⌉₊ ≤ 2 * N / 3 := by omega
    exact (le_max_left b 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast this))
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpp : ∀ᶠ N : ℕ in atTop,
      2 * (Real.log (N : ℝ)) ^ (14 : ℕ) *
        ((N : ℝ) ^ (4996 / 10000 : ℝ) * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))) ≤
      (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) := by
    have ho := eventually_log_rpow_le_rpow (25 : ℝ) (s := (2 / 10000 : ℝ)) (by norm_num)
    have h4 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ (N : ℝ) ^ (2 / 10000 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 10000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop 100, hlog.eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually ho, h4] with N hN hlog2 hoN h4N
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hpow25 : (Real.log (N : ℝ)) ^ (25 : ℕ) ≤ (N : ℝ) ^ (2 / 10000 : ℝ) := by
      simpa [Real.rpow_natCast] using hoN
    have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    rw [hsqrt, Real.rpow_neg hLpos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hL25 : (Real.log (N : ℝ)) ^ (14 : ℕ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (10 : ℝ) =
        (Real.log (N : ℝ)) ^ (25 : ℕ) := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hN1 : (N : ℝ) ^ (4996 / 10000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) *
        (N : ℝ) ^ (2 / 10000 : ℝ) * (N : ℝ) ^ (2 / 10000 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      norm_num
    calc 2 * (Real.log (N : ℝ)) ^ (14 : ℕ) *
            ((N : ℝ) ^ (4996 / 10000 : ℝ) * (2 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ))) *
            (Real.log (N : ℝ)) ^ (10 : ℝ)
        = (N : ℝ) ^ (4996 / 10000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) *
            (4 * ((Real.log (N : ℝ)) ^ (14 : ℕ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (10 : ℝ))) := by
          ring
      _ = (N : ℝ) ^ (4996 / 10000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) *
            (4 * (Real.log (N : ℝ)) ^ (25 : ℕ)) := by rw [hL25]
      _ ≤ (N : ℝ) ^ (4996 / 10000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) *
            ((N : ℝ) ^ (2 / 10000 : ℝ) * (N : ℝ) ^ (2 / 10000 : ℝ)) := by
          gcongr
      _ = (N : ℝ) := by rw [← mul_assoc]; exact hN1
  refine ⟨4 * M1 * (2 : ℝ) ^ (25 : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1000, hlog.eventually_ge_atTop 4,
    h13.eventually hBV, h23.eventually hBV, hpp] with N hN hlog4 hBV1 hBV2 hppN
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have h13_le_23 : ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊ ≤
      ⌊((2 * N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊ := by
    refine Nat.floor_mono (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
    exact_mod_cast (by omega : N / 3 ≤ 2 * N / 3)
  have hsum_split : (∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊,
      ((endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) +
       (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) +
       (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)))) =
      (∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊,
        (endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ)) +
      (∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊,
        (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ)) +
      ((⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊ : ℕ) : ℝ) *
        (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  rw [hsum_split]
  have hterm2 : (∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊,
      (endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ)) ≤
      M1 * ((2 * N / 3 : ℕ) : ℝ) * (Real.log ((2 * N / 3 : ℕ) : ℝ)) ^ (-(25 : ℝ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h13_le_23)
      (fun m _ _ => (endpointError _ m).coe_nonneg)).trans hBV2
  have hlog_cmp1 : (Real.log ((N / 3 : ℕ) : ℝ)) ^ (-(25 : ℝ)) ≤
      (2 : ℝ) ^ (25 : ℝ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ)) :=
    Taske724d7d203de1af512de02c5_chen_A1_lower_aux_log_compare (by omega) (by omega) (by omega) 25 (by norm_num)
  have hlog_cmp2 : (Real.log ((2 * N / 3 : ℕ) : ℝ)) ^ (-(25 : ℝ)) ≤
      (2 : ℝ) ^ (25 : ℝ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ)) :=
    Taske724d7d203de1af512de02c5_chen_A1_lower_aux_log_compare (by omega) (by omega) (by omega) 25 (by norm_num)
  have h1N : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N / 3 ≤ N)
  have h2N : ((2 * N / 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * N / 3 ≤ N)
  have hE1 : M1 * ((N / 3 : ℕ) : ℝ) * (Real.log ((N / 3 : ℕ) : ℝ)) ^ (-(25 : ℝ)) ≤
      M1 * (2 : ℝ) ^ (25 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_cmp1 (show 0 ≤ M1 * ((N / 3 : ℕ) : ℝ) by positivity)
    have h2 : M1 * ((N / 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (25 : ℝ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ))) ≤
        M1 * (N : ℝ) * ((2 : ℝ) ^ (25 : ℝ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ))) := by gcongr
    linarith [h1.trans h2]
  have hE2 : M1 * ((2 * N / 3 : ℕ) : ℝ) * (Real.log ((2 * N / 3 : ℕ) : ℝ)) ^ (-(25 : ℝ)) ≤
      M1 * (2 : ℝ) ^ (25 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_cmp2 (show 0 ≤ M1 * ((2 * N / 3 : ℕ) : ℝ) by positivity)
    have h2 : M1 * ((2 * N / 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (25 : ℝ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ))) ≤
        M1 * (N : ℝ) * ((2 : ℝ) ^ (25 : ℝ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ))) := by gcongr
    linarith [h1.trans h2]
  have hPP : ((⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊ : ℕ) : ℝ) *
      (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) ≤
      (N : ℝ) ^ (4996 / 10000 : ℝ) * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
    have hfl : ((⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (4996 / 10000 : ℝ) :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) h1N (by norm_num))
    have hpsi := Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N))
    exact mul_le_mul hfl hpsi (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (by positivity)
  have hlog_drop : (Real.log (N : ℝ)) ^ (14 : ℕ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ)) ≤
      (Real.log (N : ℝ)) ^ (-(10 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hlogN_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hcomb : 2 * (Real.log (N : ℝ)) ^ (14 : ℕ) *
      (2 * (M1 * (2 : ℝ) ^ (25 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ)))) ≤
      4 * M1 * (2 : ℝ) ^ (25 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) := by
    calc 2 * (Real.log (N : ℝ)) ^ (14 : ℕ) *
          (2 * (M1 * (2 : ℝ) ^ (25 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ))))
        = 4 * M1 * (2 : ℝ) ^ (25 : ℝ) * (N : ℝ) *
            ((Real.log (N : ℝ)) ^ (14 : ℕ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ))) := by ring
      _ ≤ 4 * M1 * (2 : ℝ) ^ (25 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_drop (by positivity)
  have hsum_bound :
      (∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊,
        (endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ)) +
      (∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊,
        (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ)) +
      ((⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊ : ℕ) : ℝ) *
        (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) ≤
      2 * (M1 * (2 : ℝ) ^ (25 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(25 : ℝ))) +
      (N : ℝ) ^ (4996 / 10000 : ℝ) * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
    linarith [hterm2.trans hE2, hBV1.trans hE1, hPP]
  have hmul := mul_le_mul_of_nonneg_left hsum_bound (show 0 ≤ 2 * (Real.log (N : ℝ)) ^ (14 : ℕ) by positivity)
  linarith

/-! ### Section 3: Term 1 Lower Bound (`term1_lower`) -/

/-- Helper: `U2 K0 N u p ↔ Nat.Coprime (P2Prod K0 N u) (N - p)`. -/
lemma U2_iff_coprime_P2Prod {K0 : ℝ} {N u p : ℕ} :
    U2 K0 N u p ↔ Nat.Coprime (P2Prod K0 N u) (N - p) := by
  constructor
  · intro hU2
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hqP, hqg⟩ := Nat.exists_prime_and_dvd hne
    have hqP2 : q ∈ P2 K0 N u := by
      rw [← P2Prod_primeFactors]
      exact Nat.mem_primeFactors.mpr
        ⟨hqP, hqg.trans (Nat.gcd_dvd_left _ _), (P2Prod_squarefree K0 N u).ne_zero⟩
    exact hU2 q hqP2 (hqg.trans (Nat.gcd_dvd_right _ _))
  · intro hcop q hq hqd
    have hqP : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hqP2 : q ∣ P2Prod K0 N u := by
      rw [← P2Prod_primeFactors] at hq
      exact (Nat.mem_primeFactors.mp hq).2.1
    have hg := Nat.dvd_gcd hqP2 hqd
    rw [hcop.gcd_eq_one] at hg
    exact hqP.not_dvd_one hg

/-- Helper: divisor sum over `P2Prod` equals divisor sum over `gcd P2Prod m`. -/
lemma sum_divisors_P2Prod_ite (K0 : ℝ) (N u m : ℕ) (w : ℕ → ℝ) :
    (∑ d2 ∈ (P2Prod K0 N u).divisors, w d2 * (if d2 ∣ m then 1 else 0)) =
      ∑ d2 ∈ (Nat.gcd (P2Prod K0 N u) m).divisors, w d2 := by
  have hsub : (Nat.gcd (P2Prod K0 N u) m).divisors ⊆ (P2Prod K0 N u).divisors :=
    Nat.divisors_subset_of_dvd (P2Prod_squarefree K0 N u).ne_zero (Nat.gcd_dvd_left _ _)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d2 hd2 => ?_
    have hdm : d2 ∣ m := (Nat.dvd_of_mem_divisors hd2).trans (Nat.gcd_dvd_right _ _)
    rw [ite_eq_left hdm, mul_one]
  · intro d2 hd2 hnot
    have hnd : ¬ d2 ∣ m := fun hdm => hnot (Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd2) hdm,
       Nat.ne_of_gt (Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero (P2Prod_squarefree K0 N u).ne_zero))⟩)
    rw [ite_eq_right hnd, mul_zero]

/-- Helper: `1 / (log N * (log log N)^2)` lower bound for `V1 K0 N * V2 K0 N (zM N)`. -/
lemma V1_mul_V2_lower (K0 : ℝ) (hK0 : 100 ≤ K0) :
    ∃ cV12 : ℝ, 0 < cV12 ∧ ∀ᶠ N : ℕ in atTop, 12 ∣ N →
      cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤ V1 K0 N * V2 K0 N (zM N) := by
  obtain ⟨c1, hc1, hV1rel⟩ := V1_lower_relative
  obtain ⟨cV, hcV, hVlow⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_lower
  refine ⟨c1 * cV, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1000, scale_order_eventually K0 hK0, hV1rel K0 hK0]
    with N hN ⟨hy2, hyz, hz3⟩ hV1 h12
  have hrel := (hV1 h12).1
  have hprod : V1Std K0 N * V2 K0 N (zM N) = VallNotN N (zM N) :=
    V1Std_mul_V2_eq_VallNotN hy2 hyz
  have hV_le : Taske724d7d203de1af512de02c5_V (zM N) ≤ VallNotN N (zM N) := VallNotN_ge_V N (zM N)
  have hz3' : 3 ≤ zM N := by omega
  have hV_low := hVlow (zM N) hz3'
  have hz_le_N : (zM N : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show zM N ≤ N by omega)
  have hlogz_pos : 0 < Real.log (zM N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < zM N))
  have hlogz_le : Real.log (zM N : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hz_le_N
  have hV_N : cV / Real.log (N : ℝ) ≤ VallNotN N (zM N) :=
    (div_le_div_of_nonneg_left hcV.le hlogz_pos hlogz_le).trans (hV_low.trans hV_le)
  have hV2_nn : 0 ≤ V2 K0 N (zM N) := (V2_pos K0 N (zM N) hy2).le
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
    have hN3 : (Real.exp (Real.exp 0) : ℝ) < (N : ℝ) := by
      have h1 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
      rw [Real.exp_zero]; exact lt_trans h1 (by exact_mod_cast (by omega : 3 < N))
    have hlog1 : 1 < Real.log (N : ℝ) := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by
        have := Real.exp_one_lt_d9; linarith [show (3 : ℝ) < (N : ℝ) by exact_mod_cast (by omega : 3 < N)])
    exact Real.log_pos hlog1
  calc c1 * cV / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))
      = (c1 / Real.log (Real.log (N : ℝ))) * (cV / Real.log (N : ℝ)) := by ring
    _ ≤ (c1 / Real.log (Real.log (N : ℝ))) * VallNotN N (zM N) :=
        mul_le_mul_of_nonneg_left hV_N (by positivity)
    _ = ((c1 / Real.log (Real.log (N : ℝ))) * V1Std K0 N) * V2 K0 N (zM N) := by
        rw [← hprod]; ring
    _ ≤ V1 K0 N * V2 K0 N (zM N) := mul_le_mul_of_nonneg_right hrel hV2_nn

set_option maxHeartbeats 1600000 in
/-- Term 1 Rosser-Iwaniec lower bound for `roughSet K0 N`. -/
theorem term1_lower (K0 : ℝ) (hK0 : 100 ≤ K0) :
    ∀ᶠ N : ℕ in atTop, 12 ∣ N →
      (1 - Taske724d7d203de1af512de02c5_slack) * Taske724d7d203de1af512de02c5_a1 *
        ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (Mof N : ℝ) ≤
      ((roughSet K0 N).card : ℝ) := by
  set sl := Taske724d7d203de1af512de02c5_slack
  set a1 := Taske724d7d203de1af512de02c5_a1
  set s0 := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0
  have hsl : 0 < sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have ha1 : 0 < a1 := by
    dsimp [a1, Taske724d7d203de1af512de02c5_a1]
    have h1 : 0 < Real.log (3 - 8 * Taske724d7d203de1af512de02c5_slack) :=
      Real.log_pos (by unfold Taske724d7d203de1af512de02c5_slack; norm_num)
    have h2 : 0 < 4 - 8 * Taske724d7d203de1af512de02c5_slack := by
      unfold Taske724d7d203de1af512de02c5_slack; norm_num
    positivity
  obtain ⟨Kloc, hKloc, hlocal⟩ := p2Sieve_local
  let ρ := a1 * sl / 10
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨D0_lo, hdens_lo⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_density Kloc hKloc ρ hρ
  obtain ⟨D0_hi, hdens_hi⟩ :=
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.CentralUpperSieve.upper_at_two hKloc one_pos
  obtain ⟨Cbv, hCbv, hBV⟩ := bv_sum_error_bound K0 hK0
  obtain ⟨c1, hc1, hV1rel⟩ := V1_lower_relative
  obtain ⟨cV12, hcV12, hV12low⟩ := V1_mul_V2_lower K0 hK0
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  -- Eventual growth helpers for `D1`, `D1up`, `V1` relative error, and BV error
  have hN_pow : ∀ᶠ N : ℕ in atTop,
      ((⌈(zM N : ℝ) ^ s0⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (4992 / 10000 : ℝ) ∧
      ((⌈(zM N : ℝ) ^ (2 : ℝ)⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (4992 / 10000 : ℝ) ∧
      (N : ℝ) ^ (4994 / 10000 : ℝ) ≤ ((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ) ∧
      D0_lo ≤ ⌈(zM N : ℝ) ^ s0⌉₊ ∧ D0_hi ≤ ⌈(zM N : ℝ) ^ (2 : ℝ)⌉₊ := by
    have hN0002 : ∀ᶠ N : ℕ in atTop, (100 : ℝ) ≤ (N : ℝ) ^ (2 / 10000 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 10000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have hDlo_ev : ∀ᶠ N : ℕ in atTop, ((max D0_lo D0_hi : ℕ) : ℝ) ≤ ((N : ℝ) / 2) ^ (1 / 4 : ℝ) := by
      have h := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_atTop_atTop.mpr fun b => ⟨⌈2 * max b 0⌉₊, fun N hN => by
          have : 2 * max b 0 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
          linarith [le_max_left b 0]⟩ : Tendsto (fun N : ℕ => (N : ℝ) / 2) atTop atTop)).eventually_ge_atTop
            ((max D0_lo D0_hi : ℕ) : ℝ)
      exact h
    filter_upwards [eventually_ge_atTop 10000, hN0002, hDlo_ev] with N hN h0002 hDbig
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hMle : (Mof N : ℝ) ≤ (N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 2 * N / 3 ≤ N)
    have hMge : (N : ℝ) / 2 ≤ (Mof N : ℝ) := by
      unfold Mof
      have : N ≤ 2 * (2 * N / 3) := by omega
      have hR : (N : ℝ) ≤ 2 * ((2 * N / 3 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hN18 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      have h : (2 : ℝ) ^ (8 : ℕ) ≤ (10000 : ℝ) := by norm_num
      have h10000 : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h' := Real.rpow_le_rpow (by positivity) (h.trans h10000) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h'
    have hz_le : (zM N : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
      unfold zM Taske724d7d203de1af512de02c5_z
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ))).le
      have h2 := Real.rpow_le_rpow (by positivity) hMle (by norm_num : (0 : ℝ) ≤ 1 / 8)
      linarith
    have hs0_eq : s0 = 499 / 125 := by
      dsimp [s0, Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0, Taske724d7d203de1af512de02c5_slack]
      norm_num
    have hD1_le : ((⌈(zM N : ℝ) ^ s0⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (4992 / 10000 : ℝ) := by
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (zM N : ℝ) ^ s0)).le
      have h2 : (zM N : ℝ) ^ s0 ≤ ((3 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ s0 :=
        Real.rpow_le_rpow (by positivity) hz_le (by rw [hs0_eq]; norm_num)
      have h3 : ((3 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ s0 =
          (3 / 2 : ℝ) ^ s0 * (N : ℝ) ^ (499 / 1000 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le, hs0_eq]
        congr 2; norm_num
      have h4 : (3 / 2 : ℝ) ^ s0 ≤ (81 / 16 : ℝ) := by
        have hle4 : s0 ≤ 4 := by rw [hs0_eq]; norm_num
        calc (3 / 2 : ℝ) ^ s0 ≤ (3 / 2 : ℝ) ^ (4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hle4
          _ = 81 / 16 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have hN499 : (1 : ℝ) ≤ (N : ℝ) ^ (499 / 1000 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      have hsplit : (N : ℝ) ^ (4992 / 10000 : ℝ) =
          (N : ℝ) ^ (2 / 10000 : ℝ) * (N : ℝ) ^ (499 / 1000 : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      nlinarith
    have hD1up_le : ((⌈(zM N : ℝ) ^ (2 : ℝ)⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (4992 / 10000 : ℝ) := by
      have hz1 : (1 : ℝ) ≤ (zM N : ℝ) := by
        unfold zM Taske724d7d203de1af512de02c5_z
        have : (1 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast (by unfold Mof; omega : 1 ≤ Mof N)) (by norm_num)
        exact this.trans (Nat.le_ceil _)
      have hle : (zM N : ℝ) ^ (2 : ℝ) ≤ (zM N : ℝ) ^ s0 :=
        Real.rpow_le_rpow_of_exponent_le hz1 (by rw [hs0_eq]; norm_num)
      have hceil : ⌈(zM N : ℝ) ^ (2 : ℝ)⌉₊ ≤ ⌈(zM N : ℝ) ^ s0⌉₊ := Nat.ceil_mono hle
      exact (show ((⌈(zM N : ℝ) ^ (2 : ℝ)⌉₊ : ℕ) : ℝ) ≤ ((⌈(zM N : ℝ) ^ s0⌉₊ : ℕ) : ℝ) by
        exact_mod_cast hceil).trans hD1_le
    have hthird : (N : ℝ) ^ (4994 / 10000 : ℝ) ≤ ((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ) := by
      have h1 : (N : ℝ) / 4 ≤ ((N / 3 : ℕ) : ℝ) := by
        have : N ≤ 4 * (N / 3) := by omega
        have hR : (N : ℝ) ≤ 4 * ((N / 3 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have h2 : ((N : ℝ) / 4) ^ (4996 / 10000 : ℝ) =
          (1 / 4 : ℝ) ^ (4996 / 10000 : ℝ) * (N : ℝ) ^ (4996 / 10000 : ℝ) := by
        rw [show (N : ℝ) / 4 = (1 / 4 : ℝ) * (N : ℝ) by ring,
          Real.mul_rpow (by positivity) hNpos.le]
      have h4inv : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (4996 / 10000 : ℝ) := by
        have h : (1 / 4 : ℝ) ^ (1 : ℝ) ≤ (1 / 4 : ℝ) ^ (4996 / 10000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        simpa using h
      have hsplit : (N : ℝ) ^ (4996 / 10000 : ℝ) =
          (N : ℝ) ^ (2 / 10000 : ℝ) * (N : ℝ) ^ (4994 / 10000 : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 4996 / 10000)
      have h4 : (N : ℝ) ^ (4994 / 10000 : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (4996 / 10000 : ℝ) := by
        rw [hsplit]
        have hnn : 0 ≤ (N : ℝ) ^ (4994 / 10000 : ℝ) := by positivity
        nlinarith
      have h5 : (1 / 4 : ℝ) * (N : ℝ) ^ (4996 / 10000 : ℝ) ≤
          (1 / 4 : ℝ) ^ (4996 / 10000 : ℝ) * (N : ℝ) ^ (4996 / 10000 : ℝ) :=
        mul_le_mul_of_nonneg_right h4inv (by positivity)
      linarith [h4.trans (h5.trans (h2 ▸ h3))]
    have hz_ge : ((N : ℝ) / 2) ^ (1 / 8 : ℝ) ≤ (zM N : ℝ) := by
      unfold zM Taske724d7d203de1af512de02c5_z
      exact (Real.rpow_le_rpow (by positivity) hMge (by norm_num)).trans (Nat.le_ceil _)
    have hD2_ge : ((N : ℝ) / 2) ^ (1 / 4 : ℝ) ≤ ((⌈(zM N : ℝ) ^ (2 : ℝ)⌉₊ : ℕ) : ℝ) := by
      have h1 : (((N : ℝ) / 2) ^ (1 / 8 : ℝ)) ^ (2 : ℝ) ≤ (zM N : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hz_ge (by norm_num)
      rw [← Real.rpow_mul (by positivity), show (1 / 8 : ℝ) * 2 = 1 / 4 by norm_num] at h1
      exact h1.trans (Nat.le_ceil _)
    have hDhi_ok : D0_hi ≤ ⌈(zM N : ℝ) ^ (2 : ℝ)⌉₊ := by
      have h1 : (D0_hi : ℝ) ≤ ((⌈(zM N : ℝ) ^ (2 : ℝ)⌉₊ : ℕ) : ℝ) :=
        (show (D0_hi : ℝ) ≤ ((max D0_lo D0_hi : ℕ) : ℝ) by exact_mod_cast le_max_right _ _).trans
          (hDbig.trans hD2_ge)
      exact_mod_cast h1
    have hDlo_ok : D0_lo ≤ ⌈(zM N : ℝ) ^ s0⌉₊ := by
      have hz1 : (1 : ℝ) ≤ (zM N : ℝ) := by
        have : (1 : ℝ) ≤ ((N : ℝ) / 2) ^ (1 / 8 : ℝ) :=
          Real.one_le_rpow (by linarith [show (10000 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]) (by norm_num)
        exact this.trans hz_ge
      have hle : ⌈(zM N : ℝ) ^ (2 : ℝ)⌉₊ ≤ ⌈(zM N : ℝ) ^ s0⌉₊ :=
        Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hz1 (by rw [hs0_eq]; norm_num))
      have h1 : (D0_lo : ℝ) ≤ ((⌈(zM N : ℝ) ^ (2 : ℝ)⌉₊ : ℕ) : ℝ) :=
        (show (D0_lo : ℝ) ≤ ((max D0_lo D0_hi : ℕ) : ℝ) by exact_mod_cast le_max_left _ _).trans
          (hDbig.trans hD2_ge)
      exact (show D0_lo ≤ ⌈(zM N : ℝ) ^ (2 : ℝ)⌉₊ by exact_mod_cast h1).trans hle
    exact ⟨hD1_le, hD1up_le, hthird, hDlo_ok, hDhi_ok⟩
  let Cup : ℝ := Real.exp Real.eulerMascheroniConstant + 1
  have hCup : 0 < Cup := by dsimp [Cup]; positivity
  -- Eventual log-dominance for Brun tail and BV error
  have hdom : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ (-(8 : ℝ)) ≤
        min (sl / 10 * (c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ 2))
            (a1 * sl / (25 * Cup) * (c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ 2)) ∧
      2 * Cbv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) ≤
        (a1 * sl / 10) * ((Mof N : ℝ) / 2) *
          (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
    have hL2 : ∀ᶠ N : ℕ in atTop, Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
      filter_upwards [hlog.eventually_ge_atTop 2] with N hN
      exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hL6 : ∀ᶠ N : ℕ in atTop,
        max (10 / (sl * c1 * c1))
            (max (25 * Cup / (a1 * sl * c1 * c1)) (160 * Cbv / (a1 * sl * cV12))) ≤
          (Real.log (N : ℝ)) ^ (6 : ℕ) :=
      ((tendsto_pow_atTop (by norm_num : (6 : ℕ) ≠ 0)).comp hlog).eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop 1000, hlog.eventually_ge_atTop 2, hll.eventually_ge_atTop 1,
      hL2, hL6] with N hN hlog2 hll1 hll_le h6
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    have hMge : (N : ℝ) / 4 ≤ (Mof N : ℝ) / 2 := by
      unfold Mof
      have : N ≤ 2 * (2 * N / 3) := by omega
      have hR : (N : ℝ) ≤ 2 * ((2 * N / 3 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h8_le_2 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) * (Real.log (N : ℝ)) ^ (2 : ℕ) =
        ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hLpos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hne : Real.log (N : ℝ) ≠ 0 := hLpos.ne'
      field_simp [hne]
    have h10_le_2 : (Real.log (N : ℝ)) ^ (-(10 : ℝ)) * (Real.log (N : ℝ)) ^ (2 : ℕ) ≤
        ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hLpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hL1 : 1 ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) := by nlinarith
      have hne : Real.log (N : ℝ) ≠ 0 := hLpos.ne'
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
      calc (Real.log (N : ℝ)) ^ (2 : ℕ)
          = (Real.log (N : ℝ)) ^ (2 : ℕ) * 1 := by ring
        _ ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) * (Real.log (N : ℝ)) ^ (2 : ℕ) := by gcongr
        _ = ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ * (Real.log (N : ℝ)) ^ (10 : ℕ) := by
            field_simp [hne]
    have hinv6 : ∀ B : ℝ, 0 < B → B ≤ (Real.log (N : ℝ)) ^ (6 : ℕ) →
        ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ ≤ B⁻¹ := fun B hB hle =>
      inv_anti₀ hB hle
    have hll_sq_le : (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hll_pos.le hll_le 2
    constructor
    · rw [le_min_iff]
      constructor
      · have hb := hinv6 (10 / (sl * c1 * c1)) (by positivity) ((le_max_left _ _).trans h6)
        rw [inv_div] at hb
        have h1 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) ≤
            (sl * c1 * c1) / 10 := by
          calc (Real.log (N : ℝ)) ^ (-(8 : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ)
              ≤ (Real.log (N : ℝ)) ^ (-(8 : ℝ)) * (Real.log (N : ℝ)) ^ (2 : ℕ) :=
                mul_le_mul_of_nonneg_left hll_sq_le (Real.rpow_nonneg hLpos.le _)
            _ = ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ := h8_le_2
            _ ≤ (sl * c1 * c1) / 10 := hb
        have h2 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) ≤ (sl * c1 * c1 / 10) / (Real.log (Real.log (N : ℝ))) ^ 2 :=
          (le_div_iff₀ (by positivity)).mpr h1
        linarith [show sl / 10 * (c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ 2) =
          (sl * c1 * c1 / 10) / (Real.log (Real.log (N : ℝ))) ^ 2 by ring]
      · have hb := hinv6 (25 * Cup / (a1 * sl * c1 * c1)) (by positivity)
          ((le_max_left _ _).trans ((le_max_right _ _).trans h6))
        rw [inv_div] at hb
        have h1 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) ≤
            (a1 * sl * c1 * c1) / (25 * Cup) := by
          calc (Real.log (N : ℝ)) ^ (-(8 : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ)
              ≤ (Real.log (N : ℝ)) ^ (-(8 : ℝ)) * (Real.log (N : ℝ)) ^ (2 : ℕ) :=
                mul_le_mul_of_nonneg_left hll_sq_le (Real.rpow_nonneg hLpos.le _)
            _ = ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ := h8_le_2
            _ ≤ (a1 * sl * c1 * c1) / (25 * Cup) := hb
        have h2 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) ≤
            (a1 * sl * c1 * c1 / (25 * Cup)) / (Real.log (Real.log (N : ℝ))) ^ 2 :=
          (le_div_iff₀ (by positivity)).mpr h1
        linarith [show a1 * sl / (25 * Cup) * (c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ 2) =
          (a1 * sl * c1 * c1 / (25 * Cup)) / (Real.log (Real.log (N : ℝ))) ^ 2 by ring]
    · have hb := hinv6 (160 * Cbv / (a1 * sl * cV12)) (by positivity)
        ((le_max_right _ _).trans ((le_max_right _ _).trans h6))
      rw [inv_div] at hb
      have hprod_le : Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hll_le hLpos.le
      have h1 : (Real.log (N : ℝ)) ^ (-(10 : ℝ)) * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
          a1 * sl * cV12 / (160 * Cbv) := by
        calc (Real.log (N : ℝ)) ^ (-(10 : ℝ)) * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))
            ≤ (Real.log (N : ℝ)) ^ (-(10 : ℝ)) * (Real.log (N : ℝ)) ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hLpos.le _)
          _ ≤ ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ := h10_le_2
          _ ≤ a1 * sl * cV12 / (160 * Cbv) := hb
      have h2 : 2 * Cbv * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) ≤
          (a1 * sl / 80) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
        have hpos : 0 < Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by positivity
        rw [show (a1 * sl / 80) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) =
          (a1 * sl * cV12 / 80) / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) by ring,
          le_div_iff₀ hpos]
        have hCbv' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Cbv by positivity)
        have heq : 2 * Cbv * (a1 * sl * cV12 / (160 * Cbv)) = a1 * sl * cV12 / 80 := by
          field_simp [hCbv.ne']; ring
        linarith
      calc 2 * Cbv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ))
          = (N : ℝ) * (2 * Cbv * (Real.log (N : ℝ)) ^ (-(10 : ℝ))) := by ring
        _ ≤ (N : ℝ) * ((a1 * sl / 80) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (a1 * sl / 20) * ((N : ℝ) / 4) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
            ring
        _ ≤ (a1 * sl / 10) * ((Mof N : ℝ) / 2) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
            have h1' : a1 * sl / 20 ≤ a1 * sl / 10 := by linarith [mul_pos ha1 hsl]
            have h2' : (a1 * sl / 20) * ((N : ℝ) / 4) ≤ (a1 * sl / 10) * ((Mof N : ℝ) / 2) :=
              mul_le_mul h1' hMge (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h2' (by positivity)
  filter_upwards [eventually_ge_atTop 10000, scale_order_eventually K0 hK0,
    brun_main_term_error K0 hK0, brun_support_and_class_bounds K0 hK0,
    hV1rel K0 hK0, hV12low, hBV, hN_pow, hdom]
    with N hN ⟨hy2, hyz, hz3⟩ hbrun hsupp hV1r hV12 hBVN ⟨hD1_le, hD1up_le, hthird, hDlo_ok, hDhi_ok⟩
      ⟨hdom1, hdom2⟩ h12
  let D1 := ⌈(zM N : ℝ) ^ s0⌉₊
  let D1up := ⌈(zM N : ℝ) ^ (2 : ℝ)⌉₊
  let P2p := P2Prod K0 N (zM N)
  let S2 := p2Sieve K0 N (zM N) hy2
  let wB1 := brunW K0 N (2 * truncT N)
  let wA1 := brunW K0 N (2 * truncT N + 1)
  let wDiff : ℕ → ℝ := fun d1 => wB1 d1 - wA1 d1
  let wA2 := lowerRosserWeight P2p D1
  let wB2 := upperRosserWeight P2p D1up
  -- Check `zM N < D1` and `zM N < D1up` and `1 < D1up` for Rosser certificates
  have hz_ge3 : 3 ≤ zM N := by omega
  have hz_lt_D1up : zM N < D1up := by
    have hsq : (zM N : ℝ) < (zM N : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : (3 : ℝ) ≤ (zM N : ℝ) := by exact_mod_cast hz_ge3
      nlinarith
    have hltR : (zM N : ℝ) < (D1up : ℝ) := hsq.trans_le (Nat.le_ceil _)
    exact_mod_cast hltR
  have hD1up_le_D1 : D1up ≤ D1 := by
    have hz1 : (1 : ℝ) ≤ (zM N : ℝ) := by exact_mod_cast (by omega : 1 ≤ zM N)
    have hs0_ge2 : (2 : ℝ) ≤ s0 := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_bounds.1
    exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hz1 hs0_ge2)
  have hcert_lo : IsLowerRosserCertificate P2p D1 :=
    lowerRosserWeight_certificate (P2Prod_squarefree K0 N (zM N)) (P2Prod_squarefree K0 N (zM N)).ne_zero
      (fun p hp => by
        rw [P2Prod_primeFactors] at hp
        have hlt : p < zM N := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2
        omega)
  have hcert_hi : IsUpperRosserCertificate P2p D1up :=
    upperRosserWeight_certificate (P2Prod_squarefree K0 N (zM N)) (P2Prod_squarefree K0 N (zM N)).ne_zero
      (by omega)
      (fun p hp => by
        rw [P2Prod_primeFactors] at hp
        have hlt : p < zM N := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2
        omega)
  -- Pointwise product sieve inequality summed over `p ∈ Ioc (N/3) (2N/3)`
  have hpointwise : prodWeightedSum K0 N (zM N) 1 wB1 wA2 -
      prodWeightedSum K0 N (zM N) 1 wDiff wB2 ≤
      ((roughSet K0 N).card : ℝ) * Real.log (Mof N : ℝ) := by
    have hfilt1 : (Finset.Ioc (N / 3) (2 * N / 3)).filter (fun p => 1 ∣ (N - p)) =
        Finset.Ioc (N / 3) (2 * N / 3) := Finset.filter_eq_self.mpr fun _ _ => one_dvd _
    unfold prodWeightedSum
    rw [hfilt1, ← Finset.sum_sub_distrib]
    have hle_sum : (∑ p ∈ Finset.Ioc (N / 3) (2 * N / 3),
        (bvPrimeWeight p *
          (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * (if badDiv K0 N d1 p then 1 else 0)) *
          (∑ d2 ∈ P2p.divisors, wA2 d2 * (if d2 ∣ N - p then 1 else 0)) -
         bvPrimeWeight p *
          (∑ d1 ∈ (P1Prod K0 N).divisors, wDiff d1 * (if badDiv K0 N d1 p then 1 else 0)) *
          (∑ d2 ∈ P2p.divisors, wB2 d2 * (if d2 ∣ N - p then 1 else 0)))) ≤
        ∑ p ∈ Finset.Ioc (N / 3) (2 * N / 3),
          bvPrimeWeight p *
            ((if U1 K0 N p then (1 : ℝ) else 0) * (if U2 K0 N (zM N) p then (1 : ℝ) else 0)) := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hwt_nn : 0 ≤ bvPrimeWeight p := by
        unfold bvPrimeWeight; split_ifs
        · exact Real.log_natCast_nonneg _
        · exact le_rfl
      have hdiff_eq : (∑ d1 ∈ (P1Prod K0 N).divisors, wDiff d1 * (if badDiv K0 N d1 p then 1 else 0)) =
          brunInd K0 N (2 * truncT N) p - brunInd K0 N (2 * truncT N + 1) p := by
        unfold brunInd
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        dsimp [wDiff, wB1, wA1]; ring
      rw [hdiff_eq]
      have hbr := brunInd_bounds K0 N (truncT N) p
      have hcop_iff := U2_iff_coprime_P2Prod (K0 := K0) (N := N) (u := zM N) (p := p)
      have ha2_le : (∑ d2 ∈ P2p.divisors, wA2 d2 * (if d2 ∣ N - p then 1 else 0)) ≤
          if U2 K0 N (zM N) p then (1 : ℝ) else 0 := by
        rw [sum_divisors_P2Prod_ite]
        have h1 := lowerRosserWeight_divisor_sum hcert_lo (Nat.gcd_dvd_left P2p (N - p))
        have hiff : Nat.gcd P2p (N - p) = 1 ↔ U2 K0 N (zM N) p := by
          rw [hcop_iff, Nat.Coprime]
        simpa [hiff] using h1
      have hb2_ge : (if U2 K0 N (zM N) p then (1 : ℝ) else 0) ≤
          ∑ d2 ∈ P2p.divisors, wB2 d2 * (if d2 ∣ N - p then 1 else 0) := by
        rw [sum_divisors_P2Prod_ite]
        have h1 := upperRosserWeight_divisor_sum hcert_hi (Nat.gcd_dvd_left P2p (N - p))
        have hiff : Nat.gcd P2p (N - p) = 1 ↔ U2 K0 N (zM N) p := by
          rw [hcop_iff, Nat.Coprime]
        simpa [hiff] using h1
      have hprod_le := product_sieve_lower
        (u1 := if U1 K0 N p then (1 : ℝ) else 0) (u2 := if U2 K0 N (zM N) p then (1 : ℝ) else 0)
        (by split_ifs <;> simp) (by split_ifs <;> simp) hbr.1 hbr.2 ha2_le hb2_ge
      change bvPrimeWeight p * brunInd K0 N (2 * truncT N) p * _ -
        bvPrimeWeight p * (brunInd K0 N (2 * truncT N) p - brunInd K0 N (2 * truncT N + 1) p) * _ ≤ _
      have hfac := mul_le_mul_of_nonneg_left hprod_le hwt_nn
      linarith
    refine hle_sum.trans ?_
    -- Bound `∑_{p ∈ Ioc (N/3) (2N/3)} bvPrimeWeight p * 1_{U1} 1_{U2} ≤ |roughSet| * log (Mof N)`
    have hsub : (Finset.Ioc (N / 3) (2 * N / 3)).filter
        (fun p => p.Prime ∧ U1 K0 N p ∧ U2 K0 N (zM N) p) ⊆ roughSet K0 N := by
      intro p hp
      obtain ⟨hI, hP, h1, h2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hP, h1, h2⟩
    have hrhs_eq : (∑ p ∈ Finset.Ioc (N / 3) (2 * N / 3),
        bvPrimeWeight p * ((if U1 K0 N p then (1 : ℝ) else 0) * (if U2 K0 N (zM N) p then (1 : ℝ) else 0))) =
        ∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter
          (fun p => p.Prime ∧ U1 K0 N p ∧ U2 K0 N (zM N) p), Real.log (p : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold bvPrimeWeight
      by_cases hP : p.Prime <;> by_cases h1 : U1 K0 N p <;> by_cases h2 : U2 K0 N (zM N) p <;>
        simp [hP, h1, h2]
    rw [hrhs_eq]
    calc (∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter
            (fun p => p.Prime ∧ U1 K0 N p ∧ U2 K0 N (zM N) p), Real.log (p : ℝ))
        ≤ ∑ _p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter
            (fun p => p.Prime ∧ U1 K0 N p ∧ U2 K0 N (zM N) p), Real.log (Mof N : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
          exact Real.log_le_log hp_pos (by exact_mod_cast hI.2)
      _ = (((Finset.Ioc (N / 3) (2 * N / 3)).filter
            (fun p => p.Prime ∧ U1 K0 N p ∧ U2 K0 N (zM N) p)).card : ℝ) * Real.log (Mof N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((roughSet K0 N).card : ℝ) * Real.log (Mof N : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
            (Real.log_natCast_nonneg _)
  -- Now bound the two BV error terms via `prodWeightedSum_error_le` + `triple_prod_injective` + `hBVN`
  have herr_gen : ∀ (w1 w2 : ℕ → ℝ) (D2 : ℕ),
      ((D2 : ℝ) ≤ (N : ℝ) ^ (4992 / 10000 : ℝ)) →
      (∀ d1, d1 ∣ P1Prod K0 N → ¬ d1.primeFactors.card ≤ 2 * truncT N + 1 → w1 d1 = 0) →
      (∀ d1, |w1 d1| ≤ 1) →
      (∀ d2, d2 ∣ P2p → ¬ d2 < D2 → w2 d2 = 0) →
      (∀ d2, |w2 d2| ≤ 1) →
      |prodWeightedSum K0 N (zM N) 1 w1 w2 -
        ((Mof N : ℝ) / 2) *
          (∑ d1 ∈ (P1Prod K0 N).divisors, w1 d1 * omega1 K0 N d1) *
          (S2.mainSum w2)| ≤
        Cbv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) := by
    intro w1 w2 D2 hD2le hw1s hw1b hw2s hw2b
    have h1 := prodWeightedSum_error_le (K0 := K0) (N := N) (u := zM N) (q := 1) (D2 := D2)
      h12 (by omega) (Nat.coprime_one_left _) (Nat.coprime_one_left _) (Nat.coprime_one_left _)
      hw1s hw1b hw2s hw2b
    rw [Nat.totient_one, Nat.cast_one, div_one, ← p2Sieve_mainSum_eq (hy2 := hy2)] at h1
    refine h1.trans ?_
    let D1f := (P1Prod K0 N).divisors.filter (fun d1 => d1.primeFactors.card ≤ 2 * truncT N + 1)
    let D2f := P2p.divisors.filter (fun d2 => d2 < D2)
    let errF : ℕ → ℝ := fun m =>
      (endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) +
      (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) +
      (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))
    have herrF_nn : ∀ m, 0 ≤ errF m := fun m => by
      exact add_nonneg (add_nonneg (endpointError _ m).coe_nonneg (endpointError _ m).coe_nonneg)
        (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
    have hstep1 : (∑ d1 ∈ D1f, ∑ d2 ∈ D2f, ((resSet K0 N d1).card : ℝ) * errF (1 * d1 * d2)) ≤
        2 * (Real.log (N : ℝ)) ^ (14 : ℕ) * ∑ d1 ∈ D1f, ∑ d2 ∈ D2f, errF (1 * d1 * d2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d1 hd1 => ?_
      rw [Finset.mul_sum]
      obtain ⟨hd1d, hd1c⟩ := Finset.mem_filter.mp hd1
      have hcard := (hsupp h12 d1 (Nat.dvd_of_mem_divisors hd1d) hd1c).2
      exact Finset.sum_le_sum fun d2 _ => mul_le_mul_of_nonneg_right hcard (herrF_nn _)
    have hstep2 : (∑ d1 ∈ D1f, ∑ d2 ∈ D2f, errF (1 * d1 * d2)) ≤
        ∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊, errF m := by
      rw [← Finset.sum_product']
      have hinj : Set.InjOn (fun x : ℕ × ℕ => 1 * x.1 * x.2) (D1f ×ˢ D2f : Finset (ℕ × ℕ)) := by
        intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb heq
        dsimp only at heq
        have ha1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).1
        have ha2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp ha).2).1
        have hb1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).1
        have hb2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hb).2).1
        have h := triple_prod_injective hyz (Or.inl rfl) (Or.inl rfl) ha1 hb1 ha2 hb2 heq
        exact Prod.ext h.2.1 h.2.2
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => herrF_nn m)
      intro m hm
      obtain ⟨⟨d1, d2⟩, hmem, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hd1, hd2⟩ := Finset.mem_product.mp hmem
      obtain ⟨hd1d, hd1c⟩ := Finset.mem_filter.mp hd1
      obtain ⟨hd2d, hd2lt⟩ := Finset.mem_filter.mp hd2
      have hd1_pos : 1 ≤ d1 := Nat.pos_of_mem_divisors hd1d
      have hd2_pos : 1 ≤ d2 := Nat.pos_of_mem_divisors hd2d
      have hd1_le := (hsupp h12 d1 (Nat.dvd_of_mem_divisors hd1d) hd1c).1
      have hd2_le : (d2 : ℝ) ≤ (N : ℝ) ^ (4992 / 10000 : ℝ) :=
        (show (d2 : ℝ) ≤ (D2 : ℝ) by exact_mod_cast hd2lt.le).trans hD2le
      have hmul_le : ((1 * d1 * d2 : ℕ) : ℝ) ≤ ((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        calc ((1 * d1 * d2 : ℕ) : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by push_cast; ring
          _ ≤ (N : ℝ) ^ (1 / 5000 : ℝ) * (N : ℝ) ^ (4992 / 10000 : ℝ) :=
              mul_le_mul hd1_le hd2_le (by positivity) (by positivity)
          _ = (N : ℝ) ^ (4994 / 10000 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
          _ ≤ ((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ) := hthird
      exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity),
        (Nat.le_floor_iff (by positivity)).mpr hmul_le⟩
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hstep2 (by positivity)).trans hBVN)
  -- Apply `herr_gen` to `(wB1, wA2)` and `(wDiff, wB2)`
  have herr1 := herr_gen wB1 wA2 D1 hD1_le
    (fun d1 _ hgt => by unfold wB1 brunW; exact ite_eq_right (fun hc => hgt (by omega)))
    (fun d1 => by unfold wB1 brunW; split_ifs <;> simp)
    (lowerRosserWeight_hasLowerLevelSupport P2p D1)
    (abs_lowerRosserWeight_le_one P2p D1)
  have herr2 := herr_gen wDiff wB2 D1up hD1up_le
    (fun d1 _ hgt => by
      dsimp [wDiff, wB1, wA1]; unfold brunW
      rw [ite_eq_right (fun hc => hgt (by omega)), ite_eq_right (fun hc => hgt hc.2), sub_self])
    (fun d1 => by
      dsimp [wDiff, wB1, wA1]; unfold brunW
      by_cases h1 : d1 ∣ P1Prod K0 N ∧ d1.primeFactors.card ≤ 2 * truncT N
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩, sub_self, abs_zero]; norm_num
      · by_cases h2 : d1 ∣ P1Prod K0 N ∧ d1.primeFactors.card ≤ 2 * truncT N + 1
        · rw [ite_eq_right h1, ite_eq_left h2, zero_sub, abs_neg, abs_pow, abs_neg, abs_one, one_pow]
        · rw [ite_eq_right h1, ite_eq_right h2, sub_self, abs_zero]; norm_num)
    (upperRosserWeight_hasUpperLevelSupport P2p D1up)
    (abs_upperRosserWeight_le_one P2p D1up)
  -- Main term bounds for `wB1`, `wDiff`, `wA2`, `wB2`
  have hMB1_err := hbrun h12 (2 * truncT N) le_rfl
  have hMA1_err := hbrun h12 (2 * truncT N + 1) (by omega)
  have hV1_low_sq : c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ 2 ≤ V1 K0 N := by
    have hr := hV1r h12
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
      have hlog1 : 1 < Real.log (N : ℝ) := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1)
          (by have := Real.exp_one_lt_d9; linarith [show (3 : ℝ) < (N : ℝ) by exact_mod_cast (by omega : 3 < N)])
      exact Real.log_pos hlog1
    calc c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ 2
        = (c1 / Real.log (Real.log (N : ℝ))) * (c1 / Real.log (Real.log (N : ℝ))) := by ring
      _ ≤ (c1 / Real.log (Real.log (N : ℝ))) * V1Std K0 N :=
          mul_le_mul_of_nonneg_left hr.2 (by positivity)
      _ ≤ V1 K0 N := hr.1
  have hMB1_ge : (1 - sl / 10) * V1 K0 N ≤
      ∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1 := by
    have h1 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) ≤ (sl / 10) * V1 K0 N :=
      (hdom1.trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left hV1_low_sq (by positivity))
    have h2 := (abs_le.mp hMB1_err).1
    linarith
  have hMDiff_le : ∑ d1 ∈ (P1Prod K0 N).divisors, wDiff d1 * omega1 K0 N d1 ≤
      (2 * a1 * sl / (25 * Cup)) * V1 K0 N := by
    have hsum_eq : (∑ d1 ∈ (P1Prod K0 N).divisors, wDiff d1 * omega1 K0 N d1) =
        (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) -
        (∑ d1 ∈ (P1Prod K0 N).divisors, wA1 d1 * omega1 K0 N d1) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d1 _ => by dsimp [wDiff]; ring
    rw [hsum_eq]
    have h1 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) ≤ (a1 * sl / (25 * Cup)) * V1 K0 N :=
      (hdom1.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left hV1_low_sq (by positivity))
    have hb := (abs_le.mp hMB1_err).2
    have ha := (abs_le.mp hMA1_err).1
    have h2x : (a1 * sl / (25 * Cup)) * V1 K0 N + (a1 * sl / (25 * Cup)) * V1 K0 N =
        (2 * a1 * sl / (25 * Cup)) * V1 K0 N := by ring
    linarith
  have hMDiff_nn : 0 ≤ ∑ d1 ∈ (P1Prod K0 N).divisors, wDiff d1 * omega1 K0 N d1 := by
    refine Finset.sum_nonneg fun d1 hd1 => ?_
    have hnn_om : 0 ≤ omega1 K0 N d1 := by unfold omega1; positivity
    have hnn_w : 0 ≤ wDiff d1 := by
      dsimp [wDiff, wB1, wA1]; unfold brunW
      by_cases h1 : d1 ∣ P1Prod K0 N ∧ d1.primeFactors.card ≤ 2 * truncT N
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩, sub_self]
      · by_cases h2 : d1 ∣ P1Prod K0 N ∧ d1.primeFactors.card ≤ 2 * truncT N + 1
        · rw [ite_eq_right h1, ite_eq_left h2]
          have hcard : d1.primeFactors.card = 2 * truncT N + 1 := by
            have h2a := h2.1; have h2b := h2.2
            by_contra hne; exact h1 ⟨h2a, by omega⟩
          rw [hcard, pow_succ, pow_mul]; norm_num
        · rw [ite_eq_right h1, ite_eq_right h2, sub_self]
    exact mul_nonneg hnn_w hnn_om
  -- Lower bound on `S2.mainSum wA2` via `Taske724d7d203de1af512de02c5_chen_A1_lower_aux_density`
  have hzc_ge : zM N ≤ ⌈(D1 : ℝ) ^ (1 / Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0)⌉₊ := by
    have hs0_pos : 0 < s0 := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_bounds.2.2
    have h1 : (zM N : ℝ) ^ s0 ≤ (D1 : ℝ) := Nat.le_ceil _
    have h2 := Real.rpow_le_rpow (by positivity) h1 (div_nonneg zero_le_one hs0_pos.le)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hs0_pos.ne', Real.rpow_one] at h2
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hMA2_ge : (a1 - ρ) * V2 K0 N (zM N) ≤ S2.mainSum wA2 := by
    have h1 := hdens_lo D1 hDlo_ok S2 (hlocal K0 N (zM N) hy2) (by omega)
    dsimp only at h1
    rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_lowerFactor_eq,
      p2Sieve_suzukiVProduct_eq hzc_ge, p2Sieve_supportedBelow_eq hzc_ge] at h1
    change (a1 - ρ) * V2 K0 N (zM N) ≤ S2.mainSum (lowerRosserWeight S2.prodPrimes D1)
    rw [mainSum_lowerRosserWeight_eq_setDensitySum S2 D1]
    simpa [S2, p2Sieve, P2Prod_primeFactors] using h1
  -- Upper bound on `S2.mainSum wB2` via `CentralUpperSieve.upper_at_two`
  have hzc2_ge : zM N ≤ ⌈(D1up : ℝ) ^ (1 / 2 : ℝ)⌉₊ := by
    have h1 : (zM N : ℝ) ^ (2 : ℝ) ≤ (D1up : ℝ) := Nat.le_ceil _
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h2
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hMB2_le : S2.mainSum wB2 ≤ Cup * V2 K0 N (zM N) := by
    have hcut : ∀ p ∈ S2.prodPrimes.primeFactors, p < ⌈(D1up : ℝ) ^ (1 / 2 : ℝ)⌉₊ := by
      intro p hp
      change p ∈ P2p.primeFactors at hp
      rw [P2Prod_primeFactors] at hp
      have hlt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2
      omega
    have h1 := hdens_hi D1up hDhi_ok S2 (hlocal K0 N (zM N) hy2) (by omega) hcut
    rwa [p2Sieve_suzukiVProduct_eq hzc2_ge] at h1
  -- Combine everything cleanly!
  have hV1_pos := V1_pos (K0 := K0) h12 (by omega)
  have hV2_pos := V2_pos K0 N (zM N) hy2
  have hM2_nn : (0 : ℝ) ≤ (Mof N : ℝ) / 2 := by positivity
  have hTermA : (1 - sl / 10) * (a1 - ρ) * ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) ≤
      ((Mof N : ℝ) / 2) * (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) * S2.mainSum wA2 := by
    have ha1ρ : 0 ≤ a1 - ρ := by dsimp [ρ, sl, Taske724d7d203de1af512de02c5_slack]; nlinarith
    have h1 := mul_le_mul hMB1_ge hMA2_ge (mul_nonneg ha1ρ hV2_pos.le)
      (le_trans (by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; positivity) hMB1_ge)
    have h2 := mul_le_mul_of_nonneg_left h1 hM2_nn
    linarith
  have hTermB : ((Mof N : ℝ) / 2) * (∑ d1 ∈ (P1Prod K0 N).divisors, wDiff d1 * omega1 K0 N d1) *
      S2.mainSum wB2 ≤ (4 * a1 * sl / 50) * ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) := by
    have h1 : (∑ d1 ∈ (P1Prod K0 N).divisors, wDiff d1 * omega1 K0 N d1) * S2.mainSum wB2 ≤
        (∑ d1 ∈ (P1Prod K0 N).divisors, wDiff d1 * omega1 K0 N d1) * (Cup * V2 K0 N (zM N)) :=
      mul_le_mul_of_nonneg_left hMB2_le hMDiff_nn
    have h2 : (∑ d1 ∈ (P1Prod K0 N).divisors, wDiff d1 * omega1 K0 N d1) * (Cup * V2 K0 N (zM N)) ≤
        ((2 * a1 * sl / (25 * Cup)) * V1 K0 N) * (Cup * V2 K0 N (zM N)) :=
      mul_le_mul_of_nonneg_right hMDiff_le (by positivity)
    have hcancel : ((2 * a1 * sl / (25 * Cup)) * V1 K0 N) * (Cup * V2 K0 N (zM N)) =
        (4 * a1 * sl / 50) * V1 K0 N * V2 K0 N (zM N) := by
      field_simp [hCup.ne']; ring
    rw [hcancel] at h2
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hM2_nn
    linarith
  have hErr_tot : 2 * Cbv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) ≤
      (a1 * sl / 10) * ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) := by
    have h1 := hV12 h12
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (a1 * sl / 10) * ((Mof N : ℝ) / 2) by positivity)
    linarith
  have he1 := (abs_le.mp herr1).1
  have he2 := (abs_le.mp herr2).2
  have hcoeff : (1 - sl) * a1 ≤ (1 - sl / 10) * (a1 - ρ) - 4 * a1 * sl / 50 - a1 * sl / 10 := by
    dsimp [ρ, sl, Taske724d7d203de1af512de02c5_slack]; nlinarith
  have hmain_comb : (1 - sl) * a1 * ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) ≤
      ((roughSet K0 N).card : ℝ) * Real.log (Mof N : ℝ) := by
    have hscale := mul_le_mul_of_nonneg_right hcoeff
      (show 0 ≤ ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) by positivity)
    linarith
  have hlogM_pos : 0 < Real.log (Mof N : ℝ) :=
    Real.log_pos (by unfold Mof; exact_mod_cast (by omega : 1 < 2 * N / 3))
  exact (div_le_iff₀ hlogM_pos).mpr hmain_comb

end TwoSidedPrimitiveChen
