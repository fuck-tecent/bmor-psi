import Conjectures.EmberEdisonNumberTheory.PrimeGap186FromPhysicalIntegrals.GeometricSieve

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

private alias gap186AddLeAdd := add_le_add
private alias gap186AddPow := add_pow
private alias gap186IntegralComplexOfReal := integral_complex_ofReal
private alias gap186IntegralOneDivOfPos := integral_one_div_of_pos
private alias gap186MapNeZero := map_ne_zero
private alias gap186MulInvRev := mul_inv_rev
private alias gap186NeZeroOfDvdNeZero := ne_zero_of_dvd_ne_zero
private alias gap186NegApply := neg_apply
private alias gap186PermOfProdEqProd := perm_of_prod_eq_prod
private abbrev gap186Primorial := primorial
private alias gap186SumApply := sum_apply
private alias gap186TendstoRpowAtTop := tendsto_rpow_atTop
private alias gap186TsumSubtype := tsum_subtype

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186.PhysicalIntegralBridge

section

open scoped ContDiff

open Classical in
theorem sifted_short_subpower_coherent_log_saving
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 10 ^ 10)
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega < 59519 / 100000 - τ)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ < 1058 / 3125 - τ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ +
          5 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        64 * sieveOmega + 20 * δ +
          2 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ l : Fin 6,
      ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
      let z := x ^ ((9519 : ℝ) / 50000)
      let M0 := x ^ (1 - (1058 : ℝ) / 3125)
      let S0 : ArithmeticFunction ℝ :=
        ⟨fun n => if (n : ℝ) ≤ M0 then
          ∑ ps ∈ siftedPrimeTuples x l, ∑ d ∈ n.divisorsAntidiagonal,
            if d.1 = ps.prod then smallPrimeMobius z d.2 else 0 else 0, by simp⟩
      let ρx : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        Finsupp.single n
          (((S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ)
      let Q : Finset ℕ :=
        (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
          (fun q => q ∣ ∏ p ∈ I, p ∧
            Nonempty (DenseDivisibilityWitness Y j q))
      (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤ K * x / (Real.log x) ^ A := by
  obtain ⟨r0, hr0, hretreat⟩ := central_typeII_parameter_retreat j sieveOmega δ
    ((1 / 2 : ℝ) - 40481 / 100000 + τ) hsource
  let dl : ℝ := 59519 / 100000 - τ - ((1 / 2 : ℝ) + 2 * sieveOmega)
  let ds : ℝ := 1058 / 3125 - τ - ((1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ)
  have hdl : 0 < dl := sub_pos.mpr hlevel
  have hds : 0 < ds := sub_pos.mpr hsmooth
  let r : ℝ := min r0 (min (dl / 4) (ds / 18))
  have hr : 0 < r := lt_min hr0 (lt_min (by positivity) (by positivity))
  have hrr0 : r ≤ r0 := min_le_left _ _
  have hrl : r ≤ dl / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hrs : r ≤ ds / 18 := (min_le_right _ _).trans (min_le_right _ _)
  have hlevel' : (1 / 2 : ℝ) + 2 * (sieveOmega + r) <
      59519 / 100000 - τ := by
    dsimp only [dl] at hdl hrl
    linarith
  have hsmooth' : (1 / 4 : ℝ) + 7 * (sieveOmega + r) + 2 * (δ + r) <
      1058 / 3125 - τ := by
    dsimp only [ds] at hds hrs
    linarith
  have hsource' :
      (j = 1 ∧ 54 * (sieveOmega + r) + 15 * (δ + r) +
          5 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        68 * (sieveOmega + r) + 14 * (δ + r) < 1) ∨
      (j = 2 ∧ 56 * (sieveOmega + r) + 16 * (δ + r) +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        68 * (sieveOmega + r) + 14 * (δ + r) < 1) ∨
      (j = 3 ∧ 72 * (sieveOmega + r) + 24 * (δ + r) < 1 ∧
        48 * (sieveOmega + r) + 16 * (δ + r) +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        64 * (sieveOmega + r) + 20 * (δ + r) +
          2 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1) := by
    rcases hretreat with ⟨hj, h₁, h₂⟩ | ⟨hj, h₁, h₂⟩ | ⟨hj, h₁, h₂, h₃⟩
    · exact Or.inl ⟨hj, by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨hj, by linarith, by linarith⟩)
    · exact Or.inr (Or.inr ⟨hj, by linarith, by linarith, by linarith⟩)
  obtain ⟨Xr, hXr⟩ := eventually_atTop.mp
    (central_subpower_modulus_family_subset j sieveOmega δ r hr L0 hL0 hL0sub)
  intro A hA
  obtain ⟨K, Xp, hK, hXp, hp⟩ :=
    sifted_short_pure_power_coherent_log_saving τ hτ hτsmall hDeligne j (sieveOmega + r) (δ + r)
      (by linarith) (by linarith) hlevel' hsmooth' hsource' A hA
  refine ⟨K, max Xp Xr, hK,
    (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le
      (hXp.trans (le_max_left _ _)), ?_⟩
  intro x hx l Y hY I hI a ha z M0 S0 ρx Q
  have hxp : Xp ≤ x := (le_max_left _ _).trans hx
  have hxr : Xr ≤ x := (le_max_right _ _).trans hx
  have hsubset := hXr x hxr Y hY I
  have hbound := hp x hxp l I hI a ha
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun q _ _ => norm_nonneg (fullDiscrepancy ρx q a))).trans hbound

open Classical in
theorem sifted_short_lower_tier_distribution
    (l : Fin 6)
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : Fin 2) (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega <
      59519 / 100000 - 1 / (10 : ℝ) ^ 10)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ <
      1058 / 3125 - 1 / (10 : ℝ) ^ 10)
    (hI : if j = 0 then
      54 * sieveOmega + 15 * δ + 5 * (1 / 2 - 40481 / 100000 + 1 / (10 : ℝ) ^ 10) < 1
      else
      56 * sieveOmega + 16 * δ + 4 * (1 / 2 - 40481 / 100000 + 1 / (10 : ℝ) ^ 10) < 1)
    (hII : 68 * sieveOmega + 14 * δ < 1)
    (_hIIIold : (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 <
      1 / 2 - 40481 / 100000 + 1 / (10 : ℝ) ^ 10)
    (_hthree : (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 <
      19 / 200 - 1 / (10 : ℝ) ^ 10)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
      let z := x ^ ((9519 : ℝ) / 50000)
      let M0 := x ^ (1 - (1058 : ℝ) / 3125)
      let S0 : ArithmeticFunction ℝ :=
        ⟨fun n => if (n : ℝ) ≤ M0 then
          ∑ ps ∈ siftedPrimeTuples x l, ∑ d ∈ n.divisorsAntidiagonal,
            if d.1 = ps.prod then smallPrimeMobius z d.2 else 0 else 0, by simp⟩
      let ρx : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        Finsupp.single n
          (((S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ)
      let Q : Finset ℕ :=
        (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
          (fun q => q ∣ ∏ p ∈ I, p ∧ Nonempty
            (DenseDivisibilityWitness Y (j.val + 1) q))
      (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤ K * x / (Real.log x) ^ A := by
  have hsource :
      (j.val + 1 = 1 ∧ 54 * sieveOmega + 15 * δ +
          5 * ((1 / 2 : ℝ) - 40481 / 100000 + 1 / 10 ^ 10) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j.val + 1 = 2 ∧ 56 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + 1 / 10 ^ 10) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j.val + 1 = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + 1 / 10 ^ 10) < 1 ∧
        64 * sieveOmega + 20 * δ +
          2 * ((1 / 2 : ℝ) - 40481 / 100000 + 1 / 10 ^ 10) < 1) := by
    by_cases hj : j = 0
    · exact Or.inl ⟨by simp [hj], by simpa only [ite_eq_left hj] using hI, hII⟩
    · have hjval : j.val = 1 := by
        have hlt := j.isLt
        have hne : j.val ≠ 0 := by
          intro he
          exact hj (Fin.ext he)
        omega
      exact Or.inr (Or.inl ⟨by omega, by simpa only [ite_eq_right hj] using hI, hII⟩)
  intro A hA
  obtain ⟨K, X, hK, hX, hdist⟩ :=
    sifted_short_subpower_coherent_log_saving
      (1 / 10 ^ 10) (by norm_num) (le_refl _) hDeligne (j.val + 1) sieveOmega δ hω hδ
      hlevel hsmooth hsource L0 hL0 hL0sub A hA
  exact ⟨K, X, hK, hX, fun x hx Y hY I hI a ha => hdist x hx l Y hY I hI a ha⟩

open Classical in
theorem sifted_short_triply_dense_distribution
    (l : Fin 6)
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega <
      59519 / 100000 - 1 / (10 : ℝ) ^ 10)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ <
      1058 / 3125 - 1 / (10 : ℝ) ^ 10)
    (hI : 72 * sieveOmega + 24 * δ < 1)
    (hII : (1 / 4 : ℝ) + 12 * sieveOmega + 4 * δ <
      40481 / 100000 - 1 / (10 : ℝ) ^ 10)
    (hIII : 32 * sieveOmega + 10 * δ <
      40481 / 100000 - 1 / (10 : ℝ) ^ 10)
    (_hthree : (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 <
      19 / 200 - 1 / (10 : ℝ) ^ 10)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
      let z := x ^ ((9519 : ℝ) / 50000)
      let M0 := x ^ (1 - (1058 : ℝ) / 3125)
      let S0 : ArithmeticFunction ℝ :=
        ⟨fun n => if (n : ℝ) ≤ M0 then
          ∑ ps ∈ siftedPrimeTuples x l, ∑ d ∈ n.divisorsAntidiagonal,
            if d.1 = ps.prod then smallPrimeMobius z d.2 else 0 else 0, by simp⟩
      let ρx : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        Finsupp.single n
          (((S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ)
      let Q : Finset ℕ :=
        (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
          (fun q => q ∣ ∏ p ∈ I, p ∧
            Nonempty (DenseDivisibilityWitness Y 3 q))
      (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤ K * x / (Real.log x) ^ A := by
  have hsource :
      (3 = 1 ∧ 54 * sieveOmega + 15 * δ +
          5 * ((1 / 2 : ℝ) - 40481 / 100000 + 1 / 10 ^ 10) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (3 = 2 ∧ 56 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + 1 / 10 ^ 10) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (3 = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + 1 / 10 ^ 10) < 1 ∧
        64 * sieveOmega + 20 * δ +
          2 * ((1 / 2 : ℝ) - 40481 / 100000 + 1 / 10 ^ 10) < 1) := by
    exact Or.inr (Or.inr ⟨rfl, hI, by linarith, by linarith⟩)
  intro A hA
  obtain ⟨K, X, hK, hX, hdist⟩ :=
    sifted_short_subpower_coherent_log_saving
      (1 / 10 ^ 10) (by norm_num) (le_refl _) hDeligne 3 sieveOmega δ hω hδ
      hlevel hsmooth hsource L0 hL0 hL0sub A hA
  exact ⟨K, X, hK, hX, fun x hx Y hY I hI a ha => hdist x hx l Y hY I hI a ha⟩

end

open Classical in
theorem minorantHB_five_closed_expansion
    (A B U Θ t : ℝ) (hA : 1 ≤ A) (hAB : A ≤ B) (hU : 0 ≤ U)
    (hBU : B ≤ U ^ 5) (hΘ : 1 < Θ) (hΘtwo : Θ ≤ 2)
    (ht : 0 ≤ t) (htten : t ≤ 10) (n : ℕ) :
    (if A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B then
      ((Real.rpow (n : ℝ) (-t) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
    else 0) =
      ∑ r : Fin 5, (((-1 : ℝ) ^ r.val * ((5 : ℕ).choose (r.val + 1) : ℝ) : ℝ) : ℂ) *
        (if A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B then
          ∑ ν ∈ minorantHBBoxes (r.val + 1) A B Θ,
            (∏ i, minorantHBLocalizedSlot (r.val + 1) U Θ t ν i).coeff n
        else 0) := by
  by_cases hn : A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B
  · simp only [ite_eq_left hn]
    have hid := heathBrown_identity
      (K := 5) (by norm_num) hU (hn.2.trans hBU)
    have heval : ArithmeticFunction.vonMangoldt n =
        ∑ r ∈ Finset.range 5, ((-1 : ℝ) ^ r * ((5 : ℕ).choose (r + 1) : ℝ)) *
          ((arithmeticFunctionLowCutoff U
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) ^ (r + 1) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ r * ArithmeticFunction.log) n := by
      rw [hid, heathBrownSum]
      have hsum (s : Finset ℕ) (f : ℕ → ArithmeticFunction ℝ) :
          (∑ r ∈ s, f r) n = ∑ r ∈ s, f r n :=
        map_sum (⟨⟨fun g : ArithmeticFunction ℝ => g n, rfl⟩,
          fun _ _ => rfl⟩ : ArithmeticFunction ℝ →+ ℝ) f s
      rw [hsum]
      simp only [IsSMulApply.smul_apply, smul_eq_mul]
    rw [heval, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hl := (minorantHB_box_localization (r.val + 1) (by omega)
      A B U Θ t hA hAB hΘ hΘtwo ht htten).2.1 n
    simp only [ite_eq_left hn, Nat.add_sub_cancel] at hl
    rw [← hl]
    push_cast
    ring
  · simp only [ite_eq_right hn, mul_zero, Finset.sum_const_zero]

open Classical in
theorem minorantHB_three_closed_factor_expansion
    (A B t : Fin 3 → ℝ) (U Θ : ℝ) (p : Fin 3 → ℕ)
    (hA : ∀ c, 1 ≤ A c) (hAB : ∀ c, A c ≤ B c) (hU : 0 ≤ U)
    (hBU : ∀ c, B c ≤ U ^ 5) (hΘ : 1 < Θ) (hΘtwo : Θ ≤ 2)
    (ht : ∀ c, 0 ≤ t c) (htten : ∀ c, t c ≤ 10) :
    (∏ c : Fin 3, if A c ≤ (p c : ℝ) ∧ (p c : ℝ) ≤ B c then
      ((Real.rpow (p c : ℝ) (-t c) * ArithmeticFunction.vonMangoldt (p c) : ℝ) : ℂ)
      else 0) =
    ∑ r : Fin 3 → Fin 5,
      (∏ c : Fin 3,
        (((-1 : ℝ) ^ (r c).val * ((5 : ℕ).choose ((r c).val + 1) : ℝ) : ℝ) : ℂ)) *
      ∑ ν ∈ Fintype.piFinset (fun c : Fin 3 =>
        minorantHBBoxes ((r c).val + 1) (A c) (B c) Θ),
        ∏ c : Fin 3, if A c ≤ (p c : ℝ) ∧ (p c : ℝ) ≤ B c then
          ∑ d ∈ Fintype.piFinset (fun i : Fin (2 * ((r c).val + 1)) =>
            (minorantHBLocalizedSlot ((r c).val + 1) U Θ (t c) (ν c) i).coeff.support),
            if (∏ i, d i) = p c then
              ∏ i, (minorantHBLocalizedSlot ((r c).val + 1) U Θ (t c) (ν c) i).coeff (d i)
            else 0
        else 0 := by
  have hscalar (c : Fin 3) := minorantHB_five_closed_expansion
    (A c) (B c) U Θ (t c) (hA c) (hAB c) hU (hBU c)
      hΘ hΘtwo (ht c) (htten c) (p c)
  simp_rw [hscalar]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.prod_mul_distrib]
  congr 1
  conv_lhs => simp only [Finset.ite_sum_zero]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  refine Finset.prod_congr rfl (fun c _ => ?_)
  split_ifs
  · exact minorantHB_product_coefficient
      (fun i : Fin (2 * ((r c).val + 1)) =>
        minorantHBLocalizedSlot ((r c).val + 1) U Θ (t c) (ν c) i) (p c)
  · rfl

open Classical in
theorem minorantHB_three_factor_term_support
    (A B t : Fin 3 → ℝ) (U Θ : ℝ) (p : Fin 3 → ℕ) (r : Fin 3 → Fin 5)
    (ν d : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ)
    (hterm : (∏ c : Fin 3,
      if A c ≤ (p c : ℝ) ∧ (p c : ℝ) ≤ B c ∧ (∏ i, d c i) = p c then
        ∏ i, (minorantHBLocalizedSlot ((r c).val + 1) U Θ (t c) (ν c) i).coeff (d c i)
      else 0) ≠ 0) :
    (∀ c, A c ≤ (p c : ℝ) ∧ (p c : ℝ) ≤ B c ∧ (∏ i, d c i) = p c) ∧
    (∀ c i, d c i ∈
      (minorantHBLocalizedSlot ((r c).val + 1) U Θ (t c) (ν c) i).coeff.support) ∧
    (∀ c i, i.val < (r c).val + 1 → 0 < d c i ∧ (d c i : ℝ) ≤ U) := by
  have hnz (c : Fin 3) :
      (if A c ≤ (p c : ℝ) ∧ (p c : ℝ) ≤ B c ∧ (∏ i, d c i) = p c then
        ∏ i, (minorantHBLocalizedSlot ((r c).val + 1) U Θ (t c) (ν c) i).coeff (d c i)
      else 0) ≠ 0 := (Finset.prod_ne_zero_iff.mp hterm) c (Finset.mem_univ c)
  have hc (c : Fin 3) :
      A c ≤ (p c : ℝ) ∧ (p c : ℝ) ≤ B c ∧ (∏ i, d c i) = p c := by
    by_contra h
    exact hnz c (ite_eq_right h)
  have hs (c : Fin 3) (i : Fin (2 * ((r c).val + 1))) :
      d c i ∈ (minorantHBLocalizedSlot ((r c).val + 1) U Θ (t c) (ν c) i).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    have h := hnz c
    rw [ite_eq_left (hc c)] at h
    exact (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i)
  exact ⟨hc, hs, fun c i hi => minorantHBLocalizedSlot_moebius_support
    ((r c).val + 1) U Θ (t c) (ν c) i hi (d c i) (hs c i)⟩

theorem minorantHB_five_source_cutoff (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ Real.rpow x (9 / 100 : ℝ) ∧
      Real.rpow x (40481 / 100000 + (1 / 10 ^ 10 : ℝ) / 10) ≤
        (Real.rpow x (9 / 100 : ℝ)) ^ 5 := by
  refine ⟨Real.rpow_nonneg (zero_le_one.trans hx) _, ?_⟩
  change x ^ (40481 / 100000 + (1 / 10 ^ 10 : ℝ) / 10) ≤
    (x ^ (9 / 100 : ℝ)) ^ (5 : ℕ)
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx)]
  apply Real.rpow_le_rpow_of_exponent_le hx
  norm_num

open Classical in

noncomputable def sourceT4ExponentMask (α : Fin 4 → ℝ) : Bool :=
  decide ((9519 : ℝ) / 50000 ≤ α 2 ∧ α 2 < α 1 ∧ α 1 < α 0 ∧
    α 0 < (40481 : ℝ) / 100000 ∧ (59519 : ℝ) / 100000 < α 0 + α 1 ∧
    α 1 < 1 - (1058 : ℝ) / 3125 - (40481 : ℝ) / 100000 ∧ α 2 ≤ α 3)

open Classical in

noncomputable def sourceU1ExponentMask (α : Fin 4 → ℝ) : Bool :=
  decide ((9519 : ℝ) / 50000 ≤ α 2 ∧ α 2 < α 1 ∧ α 1 < (40481 : ℝ) / 100000 ∧
    α 2 + α 3 < (40481 : ℝ) / 100000 ∧
    α 1 < 1 - (1058 : ℝ) / 3125 - (40481 : ℝ) / 100000 ∧ α 2 ≤ α 3)

open Classical in
theorem sum_four_prime_divisorsAntidiagonal {A : Type*} [AddCommMonoid A]
    (n : ℕ) (w : (Fin 4 → ℕ) → A) :
    (∑ a ∈ n.divisorsAntidiagonal, ∑ b ∈ a.2.divisorsAntidiagonal,
      ∑ c ∈ b.2.divisorsAntidiagonal,
        if a.1.Prime ∧ b.1.Prime ∧ c.1.Prime ∧ c.2.Prime then
          w ![a.1, b.1, c.1, c.2] else 0) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n),
        if (∏ i, p i) = n then w p else 0 := by
  let S : Finset (Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    (n.divisorsAntidiagonal.sigma (fun a =>
      a.2.divisorsAntidiagonal.sigma (fun b => b.2.divisorsAntidiagonal))).filter
        (fun v => v.1.1.Prime ∧ v.2.1.1.Prime ∧ v.2.2.1.Prime ∧ v.2.2.2.Prime)
  let T : Finset (Fin 4 → ℕ) :=
    (Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n)).filter (fun p => ∏ i, p i = n)
  let f : (Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, ℕ × ℕ) → Fin 4 → ℕ :=
    fun v => ![v.1.1, v.2.1.1, v.2.2.1, v.2.2.2]
  calc
    _ = ∑ v ∈ S, w (f v) := by
      simp only [S, f, Finset.sum_filter, Finset.sum_sigma]
    _ = ∑ p ∈ T, w p := by
      refine Finset.sum_bij (fun v _ => f v) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro v hv
        obtain ⟨hvs, hp, hq, hr, hs⟩ := Finset.mem_filter.mp hv
        obtain ⟨ha, hbc⟩ := Finset.mem_sigma.mp hvs
        obtain ⟨hb, hc⟩ := Finset.mem_sigma.mp hbc
        have hproduct : ∏ i, f v i = n := by
          rw [Fin.prod_univ_four]
          change v.1.1 * v.2.1.1 * v.2.2.1 * v.2.2.2 = n
          rw [Nat.mul_assoc, Nat.mul_assoc, (Nat.mem_divisorsAntidiagonal.mp hc).1,
            (Nat.mem_divisorsAntidiagonal.mp hb).1, (Nat.mem_divisorsAntidiagonal.mp ha).1]
        have hprime (i : Fin 4) : (f v i).Prime := by
          fin_cases i
          · simpa [f] using hp
          · simpa [f] using hq
          · simpa [f] using hr
          · simpa [f] using hs
        apply Finset.mem_filter.mpr
        refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hproduct⟩
        apply Nat.mem_primesLE.mpr
        refine ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp ha).2) ?_,
          hprime i⟩
        rw [← hproduct]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      · intro v hv u hu heq
        have h0 : v.1.1 = u.1.1 := congrArg (fun p : Fin 4 → ℕ => p 0) heq
        have h1 : v.2.1.1 = u.2.1.1 := congrArg (fun p : Fin 4 → ℕ => p 1) heq
        have h2 : v.2.2.1 = u.2.2.1 := congrArg (fun p : Fin 4 → ℕ => p 2) heq
        have h3 : v.2.2.2 = u.2.2.2 := congrArg (fun p : Fin 4 → ℕ => p 3) heq
        obtain ⟨_, hvt⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hv).1
        obtain ⟨hvb, hvc⟩ := Finset.mem_sigma.mp hvt
        obtain ⟨_, hut⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hu).1
        obtain ⟨hub, huc⟩ := Finset.mem_sigma.mp hut
        have hb : v.2.1.2 = u.2.1.2 := by
          rw [← (Nat.mem_divisorsAntidiagonal.mp hvc).1,
            ← (Nat.mem_divisorsAntidiagonal.mp huc).1, h2, h3]
        have ha : v.1.2 = u.1.2 := by
          rw [← (Nat.mem_divisorsAntidiagonal.mp hvb).1,
            ← (Nat.mem_divisorsAntidiagonal.mp hub).1, h1, hb]
        exact Sigma.ext (Prod.ext h0 ha)
          (heq_of_eq (Sigma.ext (Prod.ext h1 hb) (heq_of_eq (Prod.ext h2 h3))))
      · intro p hp
        obtain ⟨hpp, hpn⟩ := Finset.mem_filter.mp hp
        have hprime (i : Fin 4) := Nat.prime_of_mem_primesLE (Fintype.mem_piFinset.mp hpp i)
        have hn : n ≠ 0 := by
          rw [← hpn]
          exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hprime i).ne_zero)
        have hprod : p 0 * (p 1 * (p 2 * p 3)) = n := by
          simpa only [Fin.prod_univ_four, Nat.mul_assoc] using hpn
        let v : Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, ℕ × ℕ :=
          ⟨(p 0, p 1 * (p 2 * p 3)), ⟨(p 1, p 2 * p 3), (p 2, p 3)⟩⟩
        have hv : v ∈ S := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩,
            hprime 0, hprime 1, hprime 2, hprime 3⟩
          · exact Nat.mem_divisorsAntidiagonal.mpr ⟨hprod, hn⟩
          · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,
              mul_ne_zero (hprime 1).ne_zero (mul_ne_zero (hprime 2).ne_zero (hprime 3).ne_zero)⟩
          · exact Nat.mem_divisorsAntidiagonal.mpr
              ⟨rfl, mul_ne_zero (hprime 2).ne_zero (hprime 3).ne_zero⟩
        refine ⟨v, hv, ?_⟩
        funext i
        fin_cases i <;> simp [f, v]
    _ = _ := by simp only [T, Finset.sum_filter]

open Classical in
theorem sum_four_prime_divisorsAntidiagonal_residual_first
    {A : Type*} [AddCommMonoid A] (n : ℕ) (w : (Fin 4 → ℕ) → A) :
    (∑ a ∈ n.divisorsAntidiagonal, ∑ b ∈ a.2.divisorsAntidiagonal,
      ∑ c ∈ b.2.divisorsAntidiagonal,
        if a.1.Prime ∧ b.1.Prime ∧ c.1.Prime ∧ c.2.Prime then
          w ![c.2, a.1, b.1, c.1] else 0) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n),
        if (∏ i, p i) = n then w p else 0 := by
  let f : (Fin 4 → ℕ) → Fin 4 → ℕ := fun p => ![p 3, p 0, p 1, p 2]
  have hstart :
      (∑ a ∈ n.divisorsAntidiagonal, ∑ b ∈ a.2.divisorsAntidiagonal,
        ∑ c ∈ b.2.divisorsAntidiagonal,
          if a.1.Prime ∧ b.1.Prime ∧ c.1.Prime ∧ c.2.Prime then
            w ![c.2, a.1, b.1, c.1] else 0) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n),
        if (∏ i, p i) = n then w (f p) else 0 := by
    simpa [f] using sum_four_prime_divisorsAntidiagonal n (fun p => w (f p))
  rw [hstart]
  refine Finset.sum_bij (fun p _ => f p) ?_ ?_ ?_ ?_
  · intro p hp
    apply Fintype.mem_piFinset.mpr
    intro i
    fin_cases i
    · simpa [f] using Fintype.mem_piFinset.mp hp 3
    · simpa [f] using Fintype.mem_piFinset.mp hp 0
    · simpa [f] using Fintype.mem_piFinset.mp hp 1
    · simpa [f] using Fintype.mem_piFinset.mp hp 2
  · intro p _ q _ hpq
    funext i
    fin_cases i
    · exact congrArg (fun p : Fin 4 → ℕ => p 1) hpq
    · exact congrArg (fun p : Fin 4 → ℕ => p 2) hpq
    · exact congrArg (fun p : Fin 4 → ℕ => p 3) hpq
    · exact congrArg (fun p : Fin 4 → ℕ => p 0) hpq
  · intro p hp
    refine ⟨![p 1, p 2, p 3, p 0], ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i
      · simpa using Fintype.mem_piFinset.mp hp 1
      · simpa using Fintype.mem_piFinset.mp hp 2
      · simpa using Fintype.mem_piFinset.mp hp 3
      · simpa using Fintype.mem_piFinset.mp hp 0
    · funext i
      fin_cases i <;> simp [f]
  · intro p _
    have hprod : (∏ i, f p i) = ∏ i, p i := by
      simp only [Fin.prod_univ_four]
      change p 3 * p 0 * p 1 * p 2 = p 0 * p 1 * p 2 * p 3
      ac_rfl
    rw [hprod]

open Classical in
theorem sourceU1_eq_four_prime_tuple_sum (x : ℝ) (hx : 1 < x) (n : ℕ) :
    sourceU1 x n =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n),
        if (∏ i, p i) = n then
          (if sourceU1ExponentMask (fun i => Real.logb x (p i : ℝ)) then (1 : ℝ) else 0)
        else 0 := by
  have hshape (ps : List ℕ) (hps : ps ∈ siftedPrimeTuples x (5 : Fin 6)) :
      ∃ p q r : ℕ, ps = [p, q, r] := by
    have hm := (mem_siftedPrimeTuples_iff x hx (5 : Fin 6) ps).mp hps
    rcases ps with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨s, ss⟩⟩⟩⟩ <;> simp at hm ⊢
  have hstart := sum_triple_list_divisorsAntidiagonal (siftedPrimeTuples x (5 : Fin 6))
    hshape (fun _ r => if r.Prime then (1 : ℝ) else 0) n
  change sourceU1 x n = _ at hstart
  rw [hstart, ← sum_four_prime_divisorsAntidiagonal_residual_first n
    (fun p => if sourceU1ExponentMask (fun i => Real.logb x (p i : ℝ)) then 1 else 0)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hm := mem_siftedPrimeTuples_iff x hx (5 : Fin 6) [a.1, b.1, c.1]
  dsimp only at hm
  simp only [hm]
  simp [sourceU1ExponentMask, ← ite_and, and_assoc, and_left_comm, and_comm]

open Classical in
theorem sourceT4_eventually_eq_four_prime_tuple_sum :
    ∃ X : ℝ, 3 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∀ n : ℕ,
      x ≤ (n : ℝ) → (n : ℝ) ≤ 2 * x →
      sourceT4 x n =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n),
          if (∏ i, p i) = n then
            (if sourceT4ExponentMask (fun i => Real.logb x (p i : ℝ)) then (1 : ℝ) else 0)
          else 0 := by
  obtain ⟨X, hX, hres⟩ := sourceT4_eventually_residual_prime
  refine ⟨X, hX, ?_⟩
  intro x hx n hnlo hnhi
  have hxOne : 1 < x := (by norm_num : (1 : ℝ) < 3).trans_le (hX.trans hx)
  rw [← sum_four_prime_divisorsAntidiagonal n
    (fun p => if sourceT4ExponentMask (fun i => Real.logb x (p i : ℝ)) then 1 else 0)]
  change (∑ a ∈ n.divisorsAntidiagonal, ∑ b ∈ a.2.divisorsAntidiagonal,
    ∑ c ∈ b.2.divisorsAntidiagonal, _) = _
  refine Finset.sum_congr rfl (fun a ha => ?_)
  refine Finset.sum_congr rfl (fun b hb => ?_)
  refine Finset.sum_congr rfl (fun c hc => ?_)
  let α (p : ℕ) : ℝ := Real.logb x (p : ℝ)
  let P : Prop := a.1.Prime ∧ b.1.Prime ∧ c.1.Prime ∧
    (9519 : ℝ) / 50000 ≤ α c.1 ∧ α c.1 < α b.1 ∧ α b.1 < α a.1 ∧
    α a.1 < (40481 : ℝ) / 100000 ∧ (59519 : ℝ) / 100000 < α a.1 + α b.1 ∧
    α b.1 < 1 - (1058 : ℝ) / 3125 - (40481 : ℝ) / 100000
  change (if P then roughWeight (c.1 : ℝ) c.2 else 0) =
    if a.1.Prime ∧ b.1.Prime ∧ c.1.Prime ∧ c.2.Prime then
      (if sourceT4ExponentMask ![α a.1, α b.1, α c.1, α c.2] then 1 else 0) else 0
  by_cases hP : P
  · rw [ite_eq_left hP]
    obtain ⟨hp, hq, hr, hξ, hrq, hqp, hpa, hpq, hζ⟩ := hP
    by_cases hs : c.2.Prime
    · have horder : α c.1 ≤ α c.2 ↔ (c.1 : ℝ) ≤ (c.2 : ℝ) :=
        Real.logb_le_logb hxOne (Nat.cast_pos.mpr hr.pos) (Nat.cast_pos.mpr hs.pos)
      have hm : sourceT4ExponentMask ![α a.1, α b.1, α c.1, α c.2] =
          decide ((c.1 : ℝ) ≤ (c.2 : ℝ)) := by
        simp [sourceT4ExponentMask, hξ, hrq, hqp, hpa, hpq, hζ, horder]
      rw [ite_eq_left ⟨hp, hq, hr, hs⟩, hm]
      rw [roughWeight_eq_ite_minFac (c.1 : ℝ) hs.ne_zero hs.ne_one, hs.minFac_eq]
      simp
    · rw [ite_eq_right (fun h => hs h.2.2.2)]
      by_contra hrough
      have hn : n = a.1 * b.1 * c.1 * c.2 := by
        symm
        rw [Nat.mul_assoc, Nat.mul_assoc, (Nat.mem_divisorsAntidiagonal.mp hc).1,
          (Nat.mem_divisorsAntidiagonal.mp hb).1, (Nat.mem_divisorsAntidiagonal.mp ha).1]
      exact hs ((hres x hx n a.1 b.1 c.1 c.2 hnlo hnhi hn
        hp hq hr hξ hrq hqp hpa hpq hζ hrough).1)
  · rw [ite_eq_right hP]
    by_cases hprime : a.1.Prime ∧ b.1.Prime ∧ c.1.Prime ∧ c.2.Prime
    · rw [ite_eq_left hprime]
      symm
      apply ite_eq_right
      intro hm
      have hcuts : (9519 : ℝ) / 50000 ≤ α c.1 ∧ α c.1 < α b.1 ∧
          α b.1 < α a.1 ∧ α a.1 < (40481 : ℝ) / 100000 ∧
          (59519 : ℝ) / 100000 < α a.1 + α b.1 ∧
          α b.1 < 1 - (1058 : ℝ) / 3125 - (40481 : ℝ) / 100000 ∧ α c.1 ≤ α c.2 := by
        unfold sourceT4ExponentMask at hm
        simpa using of_decide_eq_true hm
      exact hP ⟨hprime.1, hprime.2.1, hprime.2.2.1, hcuts.1, hcuts.2.1,
        hcuts.2.2.1, hcuts.2.2.2.1, hcuts.2.2.2.2.1, hcuts.2.2.2.2.2.1⟩
    · rw [ite_eq_right hprime]

open Classical in
theorem sourceT4_sub_sourceU1_eventually_central_tuple_sum :
    ∃ X : ℝ, 3 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∀ n : ℕ,
      x ≤ (n : ℝ) → (n : ℝ) ≤ 2 * x →
      let α : (Fin 4 → ℕ) → Fin 4 → ℝ := fun p i => Real.logb x (p i : ℝ)
      let w : (Fin 4 → ℕ) → ℝ := fun p =>
        (if sourceT4ExponentMask (α p) then 1 else 0) -
          (if sourceU1ExponentMask (α p) then 1 else 0)
      sourceT4 x n - sourceU1 x n =
        (∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n),
          if (∏ i, p i) = n then w p else 0) ∧
      (∀ p : Fin 4 → ℕ, |w p| ≤ 1) ∧
      ∀ p ∈ Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n),
        (∏ i, p i) = n → w p ≠ 0 →
        (∀ i, (9519 : ℝ) / 50000 ≤ α p i) ∧
        ∃ S : Finset (Fin 4), S.Nonempty ∧ S ≠ Finset.univ ∧
          (40481 : ℝ) / 100000 ≤ ∑ i ∈ S, α p i ∧
            (∑ i ∈ S, α p i) ≤ (59519 : ℝ) / 100000 := by
  obtain ⟨X, hX, hT4⟩ := sourceT4_eventually_eq_four_prime_tuple_sum
  let Y : ℝ := max X (Real.exp ((10 : ℝ) ^ 10 * Real.log 2))
  refine ⟨Y, hX.trans (le_max_left _ _), ?_⟩
  intro x hx n hnlo hnhi α w
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hxOne : 1 < x := (by norm_num : (1 : ℝ) < 3).trans_le (hX.trans hxX)
  have hxPos : 0 < x := zero_lt_one.trans hxOne
  have hlogx : 0 < Real.log x := Real.log_pos hxOne
  have hlogLarge : (10 : ℝ) ^ 10 * Real.log 2 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hxPos).mpr ((le_max_right _ _).trans hx)
  have hsmall : Real.logb x 2 ≤ (1 / 10 ^ 10 : ℝ) := by
    apply (div_le_iff₀ hlogx).mpr
    nlinarith only [hlogLarge]
  refine ⟨?_, ?_, ?_⟩
  · rw [hT4 x hxX n hnlo hnhi, sourceU1_eq_four_prime_tuple_sum x hxOne,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases hp : (∏ i, p i) = n <;> simp only [hp, ite_true, ite_false, w, α, sub_zero]
  · intro p
    dsimp only [w]
    cases sourceT4ExponentMask (α p) <;> cases sourceU1ExponentMask (α p) <;> norm_num
  · intro p hp hprod hw
    have hprime (i : Fin 4) := Nat.prime_of_mem_primesLE (Fintype.mem_piFinset.mp hp i)
    have hnonneg (i : Fin 4) : 0 ≤ α p i :=
      Real.logb_nonneg hxOne (by exact_mod_cast (hprime i).one_le)
    have hsum : (∑ i, α p i) = Real.logb x (n : ℝ) := by
      rw [← hprod, Nat.cast_prod]
      exact (Real.logb_prod Finset.univ _
        (fun i _ => (Nat.cast_pos.mpr (hprime i).pos).ne')).symm
    have hslo : 1 ≤ ∑ i, α p i := by
      rw [hsum]
      have h := Real.logb_le_logb_of_le hxOne hxPos hnlo
      simpa only [Real.logb_self_eq_one hxOne] using h
    have hshi : (∑ i, α p i) ≤ 1 + (1 / 10 ^ 10 : ℝ) := by
      rw [hsum]
      have h := Real.logb_le_logb_of_le hxOne (hxPos.trans_le hnlo) hnhi
      rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hxPos.ne',
        Real.logb_self_eq_one hxOne] at h
      linarith only [h, hsmall]
    apply minorant_t4_sub_u1_typeII_support (α p) hnonneg hslo hshi
    simpa only [w, sourceT4ExponentMask, sourceU1ExponentMask, decide_eq_true_eq] using hw

open Classical in
theorem minorantHB_three_closed_tuple_expansion
    (A B t : Fin 3 → ℝ) (U Θ : ℝ) (p : Fin 3 → ℕ)
    (hA : ∀ c, 1 ≤ A c) (hAB : ∀ c, A c ≤ B c) (hU : 0 ≤ U)
    (hBU : ∀ c, B c ≤ U ^ 5) (hΘ : 1 < Θ) (hΘtwo : Θ ≤ 2)
    (ht : ∀ c, 0 ≤ t c) (htten : ∀ c, t c ≤ 10) :
    (∏ c : Fin 3, if A c ≤ (p c : ℝ) ∧ (p c : ℝ) ≤ B c then
      ((Real.rpow (p c : ℝ) (-t c) * ArithmeticFunction.vonMangoldt (p c) : ℝ) : ℂ)
      else 0) =
    ∑ r : Fin 3 → Fin 5,
      (∏ c : Fin 3,
        (((-1 : ℝ) ^ (r c).val * ((5 : ℕ).choose ((r c).val + 1) : ℝ) : ℝ) : ℂ)) *
      ∑ ν ∈ Fintype.piFinset (fun c : Fin 3 =>
        minorantHBBoxes ((r c).val + 1) (A c) (B c) Θ),
        ∑ d ∈ Fintype.piFinset (fun c : Fin 3 =>
          Fintype.piFinset (fun i : Fin (2 * ((r c).val + 1)) =>
            (minorantHBLocalizedSlot ((r c).val + 1) U Θ (t c) (ν c) i).coeff.support)),
          ∏ c : Fin 3,
            if A c ≤ (p c : ℝ) ∧ (p c : ℝ) ≤ B c ∧ (∏ i, d c i) = p c then
              ∏ i, (minorantHBLocalizedSlot ((r c).val + 1) U Θ (t c) (ν c) i).coeff (d c i)
            else 0 := by
  rw [minorantHB_three_closed_factor_expansion A B t U Θ p hA hAB hU hBU
    hΘ hΘtwo ht htten]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  have hprod := Finset.prod_univ_sum
    (fun c : Fin 3 => Fintype.piFinset
      (fun i : Fin (2 * ((r c).val + 1)) =>
        (minorantHBLocalizedSlot ((r c).val + 1) U Θ (t c) (ν c) i).coeff.support))
    (fun (c : Fin 3) (d : Fin (2 * ((r c).val + 1)) → ℕ) =>
      if A c ≤ (p c : ℝ) ∧ (p c : ℝ) ≤ B c ∧ (∏ i, d i) = p c then
        ∏ i, (minorantHBLocalizedSlot ((r c).val + 1) U Θ (t c) (ν c) i).coeff (d i)
      else (0 : ℂ))
  refine Eq.trans ?_ hprod
  refine Finset.prod_congr rfl (fun c _ => ?_)
  by_cases hc : A c ≤ (p c : ℝ) ∧ (p c : ℝ) ≤ B c
  · simp only [ite_eq_left hc]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases hd : (∏ i, d i) = p c
    · rw [ite_eq_left hd, ite_eq_left ⟨hc.1, hc.2, hd⟩]
    · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.2.2)]
  · rw [ite_eq_right hc]
    symm
    apply Finset.sum_eq_zero
    intro d _
    exact ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)

open Classical in
theorem minorantHB_three_source_term_geometry :
    let τ : ℝ := 1 / 10 ^ 10
    let a : ℝ := 40481 / 100000
    let ζ : ℝ := 1 - 1058 / 3125 - a
    ∃ X : ℝ, 2 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ Θ : ℝ, 1 < Θ → Θ ≤ 2 →
      ∀ (r : Fin 3 → Fin 5) (p : Fin 3 → ℕ) (t : Fin 3 → ℝ),
        (∀ c, 0 ≤ t c) → (∀ c, t c ≤ 10) →
      ∀ ν d : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ,
        ν ∈ Fintype.piFinset (fun c : Fin 3 =>
          minorantHBBoxes ((r c).val + 1) (x ^ (ζ - τ / 10)) (x ^ (a + τ / 10)) Θ) →
        (x ≤ ((∏ c, p c : ℕ) : ℝ) ∧ ((∏ c, p c : ℕ) : ℝ) ≤ 3 * x) →
        (∏ c : Fin 3,
          if x ^ (ζ - τ / 10) ≤ (p c : ℝ) ∧ (p c : ℝ) ≤ x ^ (a + τ / 10) ∧
            (∏ i, d c i) = p c then
            ∏ i, (minorantHBLocalizedSlot ((r c).val + 1) (x ^ (9 / 100 : ℝ))
              Θ (t c) (ν c) i).coeff (d c i)
          else 0) ≠ 0 →
        let α : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℝ :=
          fun c i => Real.logb x (Θ ^ ν c i)
        Fintype.card (Σ c : Fin 3, Fin (2 * ((r c).val + 1))) ≤ 30 ∧
          (∀ c i, 0 ≤ α c i) ∧
          (∀ c : Fin 3, ζ - τ / 5 ≤ ∑ i, α c i) ∧
          |(∑ c, ∑ i, α c i) - 1| ≤ τ / 1000 ∧
          ∀ (c : Fin 3) (i : Fin (2 * ((r c).val + 1))),
            i.val < (r c).val + 1 → α c i ≤ 1 / 10 := by
  intro τ a ζ
  obtain ⟨X, hX, hgeometry⟩ := minorant_three_prime_localized_exponent_geometry
  refine ⟨X, hX, ?_⟩
  intro x hx Θ hΘ hΘtwo r p t ht htten ν d hν htotal hterm
  have hxone : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans (hX.trans hx)
  have hA : 1 ≤ x ^ (ζ - τ / 10) :=
    Real.one_le_rpow hxone (by norm_num [ζ, a, τ])
  have hAB : x ^ (ζ - τ / 10) ≤ x ^ (a + τ / 10) :=
    Real.rpow_le_rpow_of_exponent_le hxone (by norm_num [ζ, a, τ])
  obtain ⟨hc, hs, hmu⟩ := minorantHB_three_factor_term_support
    (fun _ => x ^ (ζ - τ / 10)) (fun _ => x ^ (a + τ / 10)) t
      (x ^ (9 / 100 : ℝ)) Θ p r ν d hterm
  apply hgeometry x hx Θ hΘ hΘtwo r p ν d
  · exact fun c => (hc c).2.2
  · intro c i
    have hb := (minorantHB_box_localization ((r c).val + 1) (by omega)
      (x ^ (ζ - τ / 10)) (x ^ (a + τ / 10)) (x ^ (9 / 100 : ℝ))
        Θ (t c) hA hAB hΘ hΘtwo (ht c) (htten c)).2.2
    have hw := hb (ν c) (Fintype.mem_piFinset.mp hν c) i (d c i) (hs c i)
    exact ⟨hw.1, hw.2.1⟩
  · exact fun c => ⟨(hc c).1, (hc c).2.1⟩
  · exact htotal
  · exact fun c i hi => (hmu c i hi).2

open Classical in
theorem minorantHB_three_source_term_cases :
    let τ : ℝ := 1 / 10 ^ 10
    let a : ℝ := 40481 / 100000
    let ζ : ℝ := 1 - 1058 / 3125 - a
    ∃ X : ℝ, 2 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ Θ : ℝ, 1 < Θ → Θ ≤ 2 →
      ∀ (r : Fin 3 → Fin 5) (p : Fin 3 → ℕ) (t : Fin 3 → ℝ),
        (∀ c, 0 ≤ t c) → (∀ c, t c ≤ 10) →
      ∀ ν d : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ,
        ν ∈ Fintype.piFinset (fun c : Fin 3 =>
          minorantHBBoxes ((r c).val + 1) (x ^ (ζ - τ / 10)) (x ^ (a + τ / 10)) Θ) →
        (x ≤ ((∏ c, p c : ℕ) : ℝ) ∧ ((∏ c, p c : ℕ) : ℝ) ≤ 3 * x) →
        (∏ c : Fin 3,
          if x ^ (ζ - τ / 10) ≤ (p c : ℝ) ∧ (p c : ℝ) ≤ x ^ (a + τ / 10) ∧
            (∏ i, d c i) = p c then
            ∏ i, (minorantHBLocalizedSlot ((r c).val + 1) (x ^ (9 / 100 : ℝ))
              Θ (t c) (ν c) i).coeff (d c i)
          else 0) ≠ 0 →
        let α : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℝ :=
          fun c i => Real.logb x (Θ ^ ν c i)
        let I := Σ c : Fin 3, Fin (2 * ((r c).val + 1))
        Fintype.card I ≤ 30 ∧
          ((∃ s : I,
            (r s.1).val + 1 ≤ s.2.val ∧ 1058 / 3125 - τ ≤ α s.1 s.2) ∨
          (∃ S : Finset I,
            a - τ ≤ ∑ s ∈ S, α s.1 s.2 ∧
              (∑ s ∈ S, α s.1 s.2) ≤ 59519 / 100000 + τ) ∨
          (∃ s t u : I,
            s ≠ t ∧ s ≠ u ∧ t ≠ u ∧
            (r s.1).val + 1 ≤ s.2.val ∧ (r t.1).val + 1 ≤ t.2.val ∧
            (r u.1).val + 1 ≤ u.2.val ∧
            (19 / 100 - τ ≤ α s.1 s.2 ∧ α s.1 s.2 ≤ 81 / 200 + τ) ∧
            (19 / 100 - τ ≤ α t.1 t.2 ∧ α t.1 t.2 ≤ 81 / 200 + τ) ∧
            (19 / 100 - τ ≤ α u.1 u.2 ∧ α u.1 u.2 ≤ 81 / 200 + τ) ∧
            119 / 200 - τ ≤ α s.1 s.2 + α t.1 t.2 ∧
            119 / 200 - τ ≤ α s.1 s.2 + α u.1 u.2 ∧
            119 / 200 - τ ≤ α t.1 t.2 + α u.1 u.2)) := by
  intro τ a ζ
  obtain ⟨X, hX, hgeometry⟩ := minorantHB_three_source_term_geometry
  refine ⟨X, hX, ?_⟩
  intro x hx Θ hΘ hΘtwo r p t ht htten ν d hν htotal hterm α I
  have hg := hgeometry x hx Θ hΘ hΘtwo r p t ht htten ν d hν htotal hterm
  refine ⟨hg.1, ?_⟩
  exact minorant_three_prime_colored_slot_trichotomy τ
    (by norm_num [τ]) (by norm_num [τ]) r α hg.2.1 hg.2.2.1
    hg.2.2.2.1 hg.2.2.2.2

section

open scoped ContDiff
open Classical in

noncomputable def minorantHBUnmaskedFive (A B U Θ t : ℝ) : ℕ →₀ ℂ :=
  ∑ r : Fin 5,
    (((-1 : ℝ) ^ r.val * ((5 : ℕ).choose (r.val + 1) : ℝ) : ℝ) : ℂ) •
      ∑ ν ∈ minorantHBBoxes (r.val + 1) A B Θ,
        (∏ i, minorantHBLocalizedSlot (r.val + 1) U Θ t ν i).coeff

noncomputable def minorantHBClosedMangoldt (A B t : ℝ) : ℕ →₀ ℂ :=
  ∑ n ∈ Finset.Icc ⌈A⌉₊ ⌊B⌋₊,
    Finsupp.single n ((Real.rpow (n : ℝ) (-t) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

open Classical in
theorem minorantHBClosedMangoldt_apply (A B t : ℝ)
    (hB : 0 ≤ B) (n : ℕ) :
    minorantHBClosedMangoldt A B t n =
      if A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B then
        ((Real.rpow (n : ℝ) (-t) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
      else 0 := by
  have hmem : n ∈ Finset.Icc ⌈A⌉₊ ⌊B⌋₊ ↔ A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B := by
    rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hB]
  simp only [minorantHBClosedMangoldt, Finsupp.finsetSum_apply,
    Finsupp.single_apply, Finset.sum_ite_eq', hmem]

open Classical in
theorem minorantHB_box_remainder
    (j : ℕ) (hj : 0 < j) (A B U Θ t : ℝ)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hΘ : 1 < Θ) (hΘtwo : Θ ≤ 2)
    (ht : 0 ≤ t) (htten : t ≤ 10) :
    let g : ℕ →₀ ℂ := ∑ ν ∈ minorantHBBoxes j A B Θ,
      (∏ i, minorantHBLocalizedSlot j U Θ t ν i).coeff
    let e : ℕ →₀ ℂ := g - g.filter (fun n : ℕ => A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B)
    (∀ n ∈ e.support,
      (A / Θ ^ (4 * j) ≤ (n : ℝ) ∧ (n : ℝ) < A) ∨
        (B < (n : ℝ) ∧ (n : ℝ) ≤ B * Θ ^ (4 * j))) ∧
    ∀ n : ℕ, ‖e n‖ ≤ (n.divisors.card : ℝ) ^ (2 * j - 1) * Real.log (n : ℝ) := by
  have h := heathBrown_finite_smooth_box_boundary
    j hj A B U Θ t hA hAB hΘ hΘtwo ht htten
  dsimp only at h
  have he := h.2.2.2
  rw [h.2.1] at he
  exact he

open Classical in
theorem minorantHB_five_boundary
    (A B U Θ t : ℝ) (hA : 1 ≤ A) (hAB : A ≤ B) (hU : 0 ≤ U)
    (hBU : B ≤ U ^ 5) (hΘ : 1 < Θ) (hΘtwo : Θ ≤ 2)
    (ht : 0 ≤ t) (htten : t ≤ 10) :
    let E : ℕ →₀ ℂ := minorantHBUnmaskedFive A B U Θ t - minorantHBClosedMangoldt A B t
    (∀ n ∈ E.support,
      (A / Θ ^ 20 ≤ (n : ℝ) ∧ (n : ℝ) < A) ∨
        (B < (n : ℝ) ∧ (n : ℝ) ≤ B * Θ ^ 20)) ∧
    ∀ n : ℕ, ‖E n‖ ≤ 31 * (n.divisors.card : ℝ) ^ 9 * Real.log (n : ℝ) := by
  intro E
  let a : Fin 5 → ℂ := fun r =>
    (((-1 : ℝ) ^ r.val * ((5 : ℕ).choose (r.val + 1) : ℝ) : ℝ) : ℂ)
  let g : Fin 5 → ℕ →₀ ℂ := fun r =>
    ∑ ν ∈ minorantHBBoxes (r.val + 1) A B Θ,
      (∏ i, minorantHBLocalizedSlot (r.val + 1) U Θ t ν i).coeff
  let e : Fin 5 → ℕ →₀ ℂ := fun r =>
    g r - (g r).filter (fun n : ℕ => A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B)
  have hB : 0 ≤ B := zero_le_one.trans (hA.trans hAB)
  have hΘpos : 0 < Θ := zero_lt_one.trans hΘ
  have hF : minorantHBClosedMangoldt A B t =
      ∑ r : Fin 5, a r • (g r).filter (fun n : ℕ => A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B) := by
    ext n
    rw [minorantHBClosedMangoldt_apply A B t hB n]
    simpa only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.filter_apply, a, g] using
      minorantHB_five_closed_expansion A B U Θ t hA hAB hU hBU hΘ hΘtwo ht htten n
  have hE : E = ∑ r : Fin 5, a r • e r := by
    dsimp only [E, minorantHBUnmaskedFive]
    rw [hF]
    simp only [e, smul_sub, Finset.sum_sub_distrib, a, g]
  have hEn (n : ℕ) : E n = ∑ r : Fin 5, a r * e r n := by
    rw [hE]
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  have he (r : Fin 5) := minorantHB_box_remainder (r.val + 1) (by omega)
    A B U Θ t hA hAB hΘ hΘtwo ht htten
  change ∀ r : Fin 5,
    (∀ n ∈ (e r).support,
      (A / Θ ^ (4 * (r.val + 1)) ≤ (n : ℝ) ∧ (n : ℝ) < A) ∨
        (B < (n : ℝ) ∧ (n : ℝ) ≤ B * Θ ^ (4 * (r.val + 1)))) ∧
    ∀ n, ‖e r n‖ ≤ (n.divisors.card : ℝ) ^ (2 * (r.val + 1) - 1) *
      Real.log (n : ℝ) at he
  have hpow (r : Fin 5) : Θ ^ (4 * (r.val + 1)) ≤ Θ ^ (20 : ℕ) :=
    pow_le_pow_right₀ hΘ.le (by have := r.isLt; omega)
  constructor
  · intro n hn
    by_contra hout
    have hz (r : Fin 5) : e r n = 0 := by
      by_contra hr
      rcases (he r).1 n (Finsupp.mem_support_iff.mpr hr) with hl | hu
      · apply hout
        exact Or.inl ⟨(div_le_div_of_nonneg_left (zero_le_one.trans hA)
          (pow_pos hΘpos _) (hpow r)).trans hl.1, hl.2⟩
      · apply hout
        exact Or.inr ⟨hu.1, hu.2.trans (mul_le_mul_of_nonneg_left (hpow r) hB)⟩
    have hne := Finsupp.mem_support_iff.mp hn
    rw [hEn] at hne
    simp only [hz, mul_zero, Finset.sum_const_zero, ne_eq, not_true_eq_false] at hne
  · intro n
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hlocal (r : Fin 5) : ‖e r n‖ ≤ (n.divisors.card : ℝ) ^ 9 * Real.log (n : ℝ) := by
      by_cases hn : n = 0
      · simpa only [hn, Nat.cast_zero, Real.log_zero, mul_zero] using (he r).2 n
      · have hd : 1 ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
        exact ((he r).2 n).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hd (by have := r.isLt; omega)) hlog)
    have ha (r : Fin 5) : ‖a r‖ = ((5 : ℕ).choose (r.val + 1) : ℝ) := by
      simp [a]
    have hsum : (∑ r : Fin 5, ((5 : ℕ).choose (r.val + 1) : ℝ)) = 31 := by
      norm_num [Fin.sum_univ_succ, Nat.choose]
    rw [hEn]
    calc
      ‖∑ r : Fin 5, a r * e r n‖ ≤ ∑ r : Fin 5, ‖a r * e r n‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin 5, ((5 : ℕ).choose (r.val + 1) : ℝ) *
          ((n.divisors.card : ℝ) ^ 9 * Real.log (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro r _
        rw [norm_mul, ha]
        exact mul_le_mul_of_nonneg_left (hlocal r) (Nat.cast_nonneg _)
      _ = 31 * (n.divisors.card : ℝ) ^ 9 * Real.log (n : ℝ) := by
        rw [← Finset.sum_mul, hsum]
        ring

open Classical in
theorem minorantHB_three_boundary_telescope
    (A B t : Fin 3 → ℝ) (U Θ : ℝ) (p : Fin 3 → ℕ) :
    let G : Fin 3 → ℂ := fun c => minorantHBUnmaskedFive (A c) (B c) U Θ (t c) (p c)
    let F : Fin 3 → ℂ := fun c => minorantHBClosedMangoldt (A c) (B c) (t c) (p c)
    let E : Fin 3 → ℂ := fun c => G c - F c
    ((∏ c, G c) - ∏ c, F c =
      E 0 * G 1 * G 2 + F 0 * E 1 * G 2 + F 0 * F 1 * E 2) ∧
    ‖(∏ c, G c) - ∏ c, F c‖ ≤
      ‖E 0‖ * ‖G 1‖ * ‖G 2‖ + ‖F 0‖ * ‖E 1‖ * ‖G 2‖ +
        ‖F 0‖ * ‖F 1‖ * ‖E 2‖ := by
  intro G F E
  have hid : (∏ c, G c) - ∏ c, F c =
      E 0 * G 1 * G 2 + F 0 * E 1 * G 2 + F 0 * F 1 * E 2 := by
    norm_num [Fin.prod_univ_succ, E]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  simpa only [norm_mul] using
    (norm_add₃_le (a := E 0 * G 1 * G 2) (b := F 0 * E 1 * G 2)
      (c := F 0 * F 1 * E 2))

theorem minorantHBClosedMangoldt_norm_le (A B t : ℝ)
    (hA : 1 ≤ A) (hAB : A ≤ B) (ht : 0 ≤ t) (n : ℕ) :
    ‖minorantHBClosedMangoldt A B t n‖ ≤ Real.log (n : ℝ) := by
  rw [minorantHBClosedMangoldt_apply A B t (zero_le_one.trans (hA.trans hAB)) n]
  split_ifs with hn
  · have hnn : 1 ≤ (n : ℝ) := hA.trans hn.1
    have hw : 0 ≤ Real.rpow (n : ℝ) (-t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hwone : Real.rpow (n : ℝ) (-t) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnn (neg_nonpos.mpr ht)
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hw ArithmeticFunction.vonMangoldt_nonneg)]
    exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hwone).trans
      ArithmeticFunction.vonMangoldt_le_log
  · exact (norm_zero : ‖(0 : ℂ)‖ = 0).le.trans (Real.log_natCast_nonneg n)

theorem minorantHBUnmaskedFive_norm_le
    (A B U Θ t : ℝ) (hA : 1 ≤ A) (hAB : A ≤ B) (hU : 0 ≤ U)
    (hBU : B ≤ U ^ 5) (hΘ : 1 < Θ) (hΘtwo : Θ ≤ 2)
    (ht : 0 ≤ t) (htten : t ≤ 10) (n : ℕ) :
    ‖minorantHBUnmaskedFive A B U Θ t n‖ ≤
      32 * (n.divisors.card : ℝ) ^ 9 * Real.log (n : ℝ) := by
  have hF := minorantHBClosedMangoldt_norm_le A B t hA hAB ht n
  have hE := (minorantHB_five_boundary A B U Θ t hA hAB hU hBU hΘ hΘtwo ht htten).2 n
  simp only [Finsupp.sub_apply] at hE
  have hnorm := norm_add_le
    (minorantHBUnmaskedFive A B U Θ t n - minorantHBClosedMangoldt A B t n)
    (minorantHBClosedMangoldt A B t n)
  rw [sub_add_cancel] at hnorm
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, Real.log_zero, mul_zero] at hF hE ⊢
    exact hnorm.trans (by linarith)
  · have hd : 1 ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
    have hl : Real.log (n : ℝ) ≤ (n.divisors.card : ℝ) ^ 9 * Real.log (n : ℝ) :=
      (one_mul _).symm.le.trans
        (mul_le_mul_of_nonneg_right (one_le_pow₀ hd) (Real.log_natCast_nonneg n))
    nlinarith only [hnorm, hE, hF, hl]

open Classical in
theorem minorantHB_three_unmasked_convolution
    (A B t : Fin 3 → ℝ) (U Θ : ℝ) :
    (∏ c : Fin 3,
      (MonoidAlgebra.ofCoeff (minorantHBUnmaskedFive (A c) (B c) U Θ (t c)) :
        MonoidAlgebra ℂ ℕ)) =
    ∑ r : Fin 3 → Fin 5,
      (∏ c : Fin 3,
        (((-1 : ℝ) ^ (r c).val * ((5 : ℕ).choose ((r c).val + 1) : ℝ) : ℝ) : ℂ)) •
      ∑ ν ∈ Fintype.piFinset (fun c : Fin 3 =>
        minorantHBBoxes ((r c).val + 1) (A c) (B c) Θ),
        ∏ s : Σ c : Fin 3, Fin (2 * ((r c).val + 1)),
          minorantHBLocalizedSlot ((r s.1).val + 1) U Θ (t s.1) (ν s.1) s.2 := by
  simp only [minorantHBUnmaskedFive, MonoidAlgebra.ofCoeff_sum,
    MonoidAlgebra.ofCoeff_smul, MonoidAlgebra.ofCoeff_coeff]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.prod_smul]
  congr 1
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  exact (Fintype.prod_sigma' (fun (c : Fin 3) (i : Fin (2 * ((r c).val + 1))) =>
    minorantHBLocalizedSlot ((r c).val + 1) U Θ (t c) (ν c) i)).symm

open Classical in
theorem minorantHB_three_unmasked_convolution_coefficient
    (A B t : Fin 3 → ℝ) (U Θ : ℝ) (n : ℕ) :
    (∏ c : Fin 3,
      (MonoidAlgebra.ofCoeff (minorantHBUnmaskedFive (A c) (B c) U Θ (t c)) :
        MonoidAlgebra ℂ ℕ)).coeff n =
    ∑ r : Fin 3 → Fin 5,
      (∏ c : Fin 3,
        (((-1 : ℝ) ^ (r c).val * ((5 : ℕ).choose ((r c).val + 1) : ℝ) : ℝ) : ℂ)) *
      ∑ ν ∈ Fintype.piFinset (fun c : Fin 3 =>
        minorantHBBoxes ((r c).val + 1) (A c) (B c) Θ),
        (∏ s : Σ c : Fin 3, Fin (2 * ((r c).val + 1)),
          minorantHBLocalizedSlot ((r s.1).val + 1) U Θ (t s.1) (ν s.1) s.2).coeff n := by
  rw [minorantHB_three_unmasked_convolution]
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

end

open Classical in
theorem minorantHB_three_radial_selection
    (A B t : Fin 3 → ℝ) (U Θ x : ℝ)
    (hA : ∀ c, 1 ≤ A c) (hAB : ∀ c, A c ≤ B c)
    (hΘ : 1 < Θ) (hΘtwo : Θ ≤ 2)
    (ht : ∀ c, 0 ≤ t c) (htten : ∀ c, t c ≤ 10) :
    let boxes (r : Fin 3 → Fin 5) :=
      Fintype.piFinset (fun c : Fin 3 =>
        minorantHBBoxes ((r c).val + 1) (A c) (B c) Θ)
    let β (r : Fin 3 → Fin 5)
        (ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ) : ℕ →₀ ℂ :=
      (∏ s : Σ c : Fin 3, Fin (2 * ((r c).val + 1)),
        minorantHBLocalizedSlot ((r s.1).val + 1) U Θ (t s.1) (ν s.1) s.2).coeff
    let P (r : Fin 3 → Fin 5)
        (ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ) : ℝ :=
      ∏ s : Σ c : Fin 3, Fin (2 * ((r c).val + 1)), Θ ^ ν s.1 s.2
    let selected (r : Fin 3 → Fin 5) :=
      (boxes r).filter (fun ν => x * Θ ^ 30 ≤ P r ν ∧ P r ν * Θ ^ 30 ≤ 2 * x)
    let a (r : Fin 3 → Fin 5) : ℂ :=
      ∏ c : Fin 3,
        (((-1 : ℝ) ^ (r c).val * ((5 : ℕ).choose ((r c).val + 1) : ℝ) : ℝ) : ℂ)
    let F : ℕ →₀ ℂ :=
      (∏ c : Fin 3,
        (MonoidAlgebra.ofCoeff (minorantHBUnmaskedFive (A c) (B c) U Θ (t c)) :
          MonoidAlgebra ℂ ℕ)).coeff
    let S : ℕ →₀ ℂ := ∑ r : Fin 3 → Fin 5, a r • ∑ ν ∈ selected r, β r ν
    let R : ℕ →₀ ℂ := F.filter (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) - S
    (∀ n ∈ R.support,
      (x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x * Θ ^ 60) ∨
        (2 * x / Θ ^ 60 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)) ∧
      ∀ n : ℕ, ‖R n‖ ≤
        (31 : ℝ) ^ 3 * (n.divisors.card : ℝ) ^ 29 *
          (1 + Real.log (n : ℝ)) ^ 40 := by
  intro boxes β P selected a F S R
  let rejected (r : Fin 3 → Fin 5) :=
    (boxes r).filter (fun ν => ¬(x * Θ ^ 30 ≤ P r ν ∧ P r ν * Θ ^ 30 ≤ 2 * x))
  have hselected (r : Fin 3 → Fin 5)
      (ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ)
      (hν : ν ∈ selected r) (n : ℕ) (hn : n ∈ (β r ν).support) :
      x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x := by
    have hmem := Finset.mem_filter.mp hν
    exact minorantHB_three_radial_selected_support
      A B t U Θ x hA hAB hΘ hΘtwo ht htten r ν hmem.1
        hmem.2.1 hmem.2.2 n hn
  have hselected_zero (r : Fin 3 → Fin 5)
      (ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ)
      (hν : ν ∈ selected r) (n : ℕ)
      (hn : ¬(x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)) : β r ν n = 0 := by
    apply Finsupp.notMem_support_iff.mp
    exact fun hm => hn (hselected r ν hν n hm)
  have hF (n : ℕ) :
      F n = ∑ r : Fin 3 → Fin 5, a r * ∑ ν ∈ boxes r, β r ν n :=
    minorantHB_three_unmasked_convolution_coefficient A B t U Θ n
  have hS (n : ℕ) :
      S n = ∑ r : Fin 3 → Fin 5, a r * ∑ ν ∈ selected r, β r ν n := by
    simp only [S, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  have hR (n : ℕ) :
      R n = if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x then
        ∑ r : Fin 3 → Fin 5, a r * ∑ ν ∈ rejected r, β r ν n else 0 := by
    change (F.filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * x)) n - S n = _
    rw [Finsupp.filter_apply, hF, hS]
    by_cases hn : x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x
    · rw [ite_eq_left hn, ite_eq_left hn, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [← mul_sub]
      congr 1
      apply sub_eq_iff_eq_add.mpr
      have hpartition := Finset.sum_filter_add_sum_filter_not (boxes r)
        (fun ν => x * Θ ^ 30 ≤ P r ν ∧ P r ν * Θ ^ 30 ≤ 2 * x)
        (fun ν => β r ν n)
      simpa only [selected, rejected, add_comm] using hpartition.symm
    · rw [ite_eq_right hn, ite_eq_right hn]
      have hzero :
          (∑ r : Fin 3 → Fin 5, a r * ∑ ν ∈ selected r, β r ν n) = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        rw [Finset.sum_eq_zero (fun ν hν => hselected_zero r ν hν n hn), mul_zero]
      rw [hzero, sub_zero]
  have hbinomial :
      (∑ r : Fin 3 → Fin 5, ‖a r‖) = (31 : ℝ) ^ 3 := by
    have ha (r : Fin 3 → Fin 5) :
        ‖a r‖ = ∏ c : Fin 3, ((5 : ℕ).choose ((r c).val + 1) : ℝ) := by
      simp [a]
    simp_rw [ha]
    rw [← Fintype.prod_sum (fun (_c : Fin 3) (v : Fin 5) =>
      ((5 : ℕ).choose (v.val + 1) : ℝ))]
    have hsum : (∑ r : Fin 5, ((5 : ℕ).choose (r.val + 1) : ℝ)) = 31 := by
      norm_num [Fin.sum_univ_succ, Nat.choose]
    simp only [hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  constructor
  · intro n hn
    have hne := Finsupp.mem_support_iff.mp hn
    rw [hR] at hne
    have hclosed : x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x := by
      by_contra hout
      exact hne (ite_eq_right hout)
    rw [ite_eq_left hclosed] at hne
    by_contra hout
    have hzero (r : Fin 3 → Fin 5)
        (ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ)
        (hν : ν ∈ rejected r) : β r ν n = 0 := by
      by_contra hcoef
      have hmem := Finset.mem_filter.mp hν
      exact hout (minorantHB_three_rejected_box_radial_support
        A B t U Θ x hA hAB hΘ hΘtwo ht htten r ν hmem.1 hmem.2
          n (Finsupp.mem_support_iff.mpr hcoef) hclosed.1 hclosed.2)
    apply hne
    apply Finset.sum_eq_zero
    intro r _
    rw [Finset.sum_eq_zero (fun ν hν => hzero r ν hν), mul_zero]
  · intro n
    let H : ℝ := (n.divisors.card : ℝ) ^ 29 * (1 + Real.log (n : ℝ)) ^ 40
    have hH : 0 ≤ H :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
        (pow_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg n)) _)
    have hsum (r : Fin 3 → Fin 5) :
        ‖∑ ν ∈ rejected r, β r ν n‖ ≤ H :=
      (norm_sum_le _ _).trans
        (minorantHB_three_box_family_coefficient_norm_sum_le
          A B t U Θ hA hAB hΘ hΘtwo ht htten r (rejected r)
          (Finset.filter_subset _ _) n)
    rw [hR]
    by_cases hn : x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x
    · rw [ite_eq_left hn]
      calc
        _ ≤ ∑ r : Fin 3 → Fin 5, ‖a r * ∑ ν ∈ rejected r, β r ν n‖ :=
          norm_sum_le _ _
        _ ≤ ∑ r : Fin 3 → Fin 5, ‖a r‖ * H := by
          apply Finset.sum_le_sum
          intro r _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hsum r) (norm_nonneg _)
        _ = (31 : ℝ) ^ 3 * H := by rw [← Finset.sum_mul, hbinomial]
        _ = _ := by dsimp only [H]; ring
    · rw [ite_eq_right hn, norm_zero]
      exact (mul_nonneg (by positivity : 0 ≤ (31 : ℝ) ^ 3) hH).trans_eq
        (by dsimp only [H]; ring)

theorem minorantHB_two_original_cofactor_norm_le
    (A B t : Fin 3 → ℝ) (U Θ : ℝ)
    (hA : ∀ c, 1 ≤ A c) (hAB : ∀ c, A c ≤ B c)
    (hU : 0 ≤ U) (hBU : ∀ c, B c ≤ U ^ 5)
    (hΘ : 1 < Θ) (hΘtwo : Θ ≤ 2)
    (ht : ∀ c, 0 ≤ t c) (htten : ∀ c, t c ≤ 10)
    (c d : Fin 3) (e f : Bool) :
    let H : Fin 3 → Bool → ℕ →₀ ℂ := fun i b =>
      if b then minorantHBUnmaskedFive (A i) (B i) U Θ (t i)
      else minorantHBClosedMangoldt (A i) (B i) (t i)
    (∀ m : ℕ,
      ‖((MonoidAlgebra.ofCoeff (H c e) : MonoidAlgebra ℂ ℕ) *
        MonoidAlgebra.ofCoeff (H d f)).coeff m‖ ≤
          1024 * (m.divisors.card : ℝ) ^ 19 * (Real.log (m : ℝ)) ^ 2) ∧
      ((MonoidAlgebra.ofCoeff (H c e) : MonoidAlgebra ℂ ℕ) *
        MonoidAlgebra.ofCoeff (H d f)).coeff 0 = 0 := by
  classical
  intro H
  have hH (i : Fin 3) (b : Bool) (m : ℕ) :
      ‖H i b m‖ ≤ 32 * (m.divisors.card : ℝ) ^ 9 * Real.log (m : ℝ) := by
    cases b
    · simp only [H, Bool.false_eq_true, ite_false]
      have hmF := minorantHBClosedMangoldt_norm_le
        (A i) (B i) (t i) (hA i) (hAB i) (ht i) m
      by_cases hm : m = 0
      · simpa only [hm, Nat.cast_zero, Real.log_zero, mul_zero] using hmF
      · have hτ : 1 ≤ (m.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
        have hscale : 1 ≤ 32 * (m.divisors.card : ℝ) ^ 9 :=
          (by norm_num : (1 : ℝ) ≤ 32).trans
            (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hτ))
        exact hmF.trans (le_mul_of_one_le_left (Real.log_natCast_nonneg m) hscale)
    · simpa only [H, ite_true] using minorantHBUnmaskedFive_norm_le
        (A i) (B i) U Θ (t i) (hA i) (hAB i) hU (hBU i)
        hΘ hΘtwo (ht i) (htten i) m
  have hzero (i : Fin 3) (b : Bool) : H i b 0 = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm ?_ (norm_nonneg _)
    simpa only [Nat.cast_zero, Real.log_zero, mul_zero] using hH i b 0
  let v : MonoidAlgebra ℂ ℕ := MonoidAlgebra.ofCoeff (H c e)
  let w : MonoidAlgebra ℂ ℕ := MonoidAlgebra.ofCoeff (H d f)
  change (∀ m : ℕ, ‖(v * w).coeff m‖ ≤
    1024 * (m.divisors.card : ℝ) ^ 19 * (Real.log (m : ℝ)) ^ 2) ∧
      (v * w).coeff 0 = 0
  have hvwzero : (v * w).coeff 0 = 0 := by
    simp only [MonoidAlgebra.coeff_mul, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with hab
    · rcases Nat.mul_eq_zero.mp hab with ha | hb
      · subst a
        change H c e 0 * H d f b = 0
        rw [hzero, zero_mul]
      · subst b
        change H c e a * H d f 0 = 0
        rw [hzero, mul_zero]
    · rfl
  refine ⟨?_, hvwzero⟩
  intro m
  by_cases hm : m = 0
  · simp only [hm, hvwzero, norm_zero, Nat.cast_zero, Real.log_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
  · have hfactor (i : Fin 3) (b : Bool) (a : ℕ) (ha : a ∈ m.divisors) :
        ‖H i b a‖ ≤ 32 * (m.divisors.card : ℝ) ^ 9 * Real.log (m : ℝ) := by
      have hτ : (a.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          (Nat.divisors_subset_of_dvd hm (Nat.dvd_of_mem_divisors ha))
      have hlog : Real.log (a : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by exact_mod_cast Nat.pos_of_mem_divisors ha)
          (by exact_mod_cast Nat.divisor_le ha)
      exact (hH i b a).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 9) (by norm_num))
          hlog (Real.log_natCast_nonneg a) (by positivity))
    rw [MonoidAlgebra.coeff_mul_antidiag v w m m.divisorsAntidiagonal
      (by simp [Nat.mem_divisorsAntidiagonal, hm])]
    change ‖∑ z ∈ m.divisorsAntidiagonal, H c e z.1 * H d f z.2‖ ≤ _
    calc
      _ ≤ ∑ z ∈ m.divisorsAntidiagonal, ‖H c e z.1 * H d f z.2‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _z ∈ m.divisorsAntidiagonal,
          1024 * (m.divisors.card : ℝ) ^ 18 * (Real.log (m : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro z hz
        rw [norm_mul]
        have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
        calc
          _ ≤ (32 * (m.divisors.card : ℝ) ^ 9 * Real.log (m : ℝ)) *
              (32 * (m.divisors.card : ℝ) ^ 9 * Real.log (m : ℝ)) :=
            mul_le_mul
              (hfactor c e z.1 (Nat.fst_mem_divisors_of_mem_antidiagonal hz))
              (hfactor d f z.2 (Nat.snd_mem_divisors_of_mem_antidiagonal hz))
              (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors,
          Finset.card_map]
        ring

open Classical in
theorem sourceT4U1_eventually_compact_tuple_geometry :
    ∃ X : ℝ, 3 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∀ p : Fin 4 → ℕ,
      (∀ i, (p i).Prime) →
      (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ →
      let α : Fin 4 → ℝ := fun i => Real.logb x (p i : ℝ)
      ((if sourceT4ExponentMask α then (1 : ℝ) else 0) -
        (if sourceU1ExponentMask α then 1 else 0)) ≠ 0 →
      (∀ i, p i ∈ (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
        ⌊x ^ ((11 : ℝ) / 25)⌋₊).filter Nat.Prime) ∧
      ∃ S : Finset (Fin 4), S.Nonempty ∧ S ≠ Finset.univ ∧
        x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
        ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000) := by
  obtain ⟨X₀, hX₀, hsource⟩ := sourceT4_sub_sourceU1_eventually_central_tuple_sum
  refine ⟨max X₀ (Real.exp (100 * Real.log 2)), hX₀.trans (le_max_left _ _), ?_⟩
  intro x hx p hp hprod α hw
  have hxX : X₀ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 3).trans_le (hX₀.trans hxX)
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hp0 (i : Fin 4) : 0 < (p i : ℝ) := Nat.cast_pos.mpr (hp i).pos
  have hpn : 0 < ∏ i, p i := Finset.prod_pos (fun i _ => (hp i).pos)
  have hpN : p ∈ Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE (∏ i, p i)) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd hpn
      (Finset.dvd_prod_of_mem p (Finset.mem_univ i)), hp i⟩
  have hnlo : x ≤ ((∏ i, p i : ℕ) : ℝ) :=
    Nat.le_of_ceil_le (Finset.mem_Icc.mp hprod).1
  have hnhi : ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hprod).2).trans (Nat.floor_le (by positivity))
  obtain ⟨hlow, S, hS, hSproper, hSlo, hShi⟩ :=
    (hsource x hxX (∏ i, p i) hnlo hnhi).2.2 p hpN rfl hw
  have hsum : (∑ i, α i) = Real.logb x ((∏ i, p i : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    exact (Real.logb_prod Finset.univ _ (fun i _ => (hp0 i).ne')).symm
  have hlogLarge : 100 * Real.log 2 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr ((le_max_right _ _).trans hx)
  have hsmall : Real.logb x 2 ≤ (1 / 100 : ℝ) := by
    apply (div_le_iff₀ hlogx).mpr
    nlinarith only [hlogLarge]
  have htotal : (∑ i, α i) ≤ 1 + (1 / 100 : ℝ) := by
    rw [hsum]
    have h := Real.logb_le_logb_of_le hx1 (by exact_mod_cast hpn) hnhi
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne',
      Real.logb_self_eq_one hx1] at h
    linarith only [h, hsmall]
  have hupper (i : Fin 4) : α i ≤ (11 : ℝ) / 25 := by
    have h0 := hlow 0
    have h1 := hlow 1
    have h2 := hlow 2
    have h3 := hlow 3
    change (9519 : ℝ) / 50000 ≤ α 0 at h0
    change (9519 : ℝ) / 50000 ≤ α 1 at h1
    change (9519 : ℝ) / 50000 ≤ α 2 at h2
    change (9519 : ℝ) / 50000 ≤ α 3 at h3
    rw [Fin.sum_univ_four] at htotal
    fin_cases i
    · change α 0 ≤ (11 : ℝ) / 25
      linarith
    · change α 1 ≤ (11 : ℝ) / 25
      linarith
    · change α 2 ≤ (11 : ℝ) / 25
      linarith
    · change α 3 ≤ (11 : ℝ) / 25
      linarith
  have hSpos : 0 < ((∏ i ∈ S, p i : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => (hp i).pos)
  refine ⟨?_, S, hS, hSproper, ?_, ?_⟩
  · intro i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hp i⟩
    · apply Nat.ceil_le.mpr
      exact (Real.le_logb_iff_rpow_le hx1 (hp0 i)).mp (hlow i)
    · apply Nat.le_floor
      exact (Real.logb_le_iff_le_rpow hx1 (hp0 i)).mp (hupper i)
  · have hlogprod : Real.logb x ((∏ i ∈ S, p i : ℕ) : ℝ) = ∑ i ∈ S, α i := by
      rw [Nat.cast_prod]
      exact Real.logb_prod S _ (fun i _ => (hp0 i).ne')
    apply (Real.le_logb_iff_rpow_le hx1 hSpos).mp
    rw [hlogprod]
    exact hSlo
  · have hlogprod : Real.logb x ((∏ i ∈ S, p i : ℕ) : ℝ) = ∑ i ∈ S, α i := by
      rw [Nat.cast_prod]
      exact Real.logb_prod S _ (fun i _ => (hp0 i).ne')
    apply (Real.logb_le_iff_le_rpow hx1 hSpos).mp
    rw [hlogprod]
    exact hShi

open Classical in
theorem sourceT4_sub_sourceU1_eventually_four_prime_finsupp :
    ∃ X : ℝ, 3 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      let P := (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
        ⌊x ^ ((11 : ℝ) / 25)⌋₊).filter Nat.Prime
      let T := Fintype.piFinset (fun _ : Fin 4 => P)
      let α : (Fin 4 → ℕ) → Fin 4 → ℝ := fun p i => Real.logb x (p i : ℝ)
      let w : (Fin 4 → ℕ) → ℝ := fun p =>
        (if sourceT4ExponentMask (α p) then 1 else 0) -
          (if sourceU1ExponentMask (α p) then 1 else 0)
      (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        Finsupp.single n ((sourceT4 x n - sourceU1 x n : ℝ) : ℂ)) =
      ∑ p ∈ T, Finsupp.single (∏ i, p i)
        (if (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ then (w p : ℂ) else 0) := by
  obtain ⟨X₁, hX₁, hsource⟩ := sourceT4_sub_sourceU1_eventually_central_tuple_sum
  obtain ⟨X₂, _hX₂, hcompact⟩ := sourceT4U1_eventually_compact_tuple_geometry
  refine ⟨max X₁ X₂, hX₁.trans (le_max_left _ _), ?_⟩
  intro x hx P T α w
  have hx₁ : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx₂ : X₂ ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 3).trans_le (hX₁.trans hx₁)
  let N := Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
  have hprime (p : Fin 4 → ℕ) (hp : p ∈ T) (i : Fin 4) : (p i).Prime :=
    (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2
  ext n
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases hn : n ∈ N
  · have hnlo : x ≤ (n : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.mp hn).1
    have hnhi : (n : ℝ) ≤ 2 * x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
    have hs := (hsource x hx₁ n hnlo hnhi).1
    have hcast : ((sourceT4 x n - sourceU1 x n : ℝ) : ℂ) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n),
          if (∏ i, p i) = n then (w p : ℂ) else 0 := by
      rw [hs, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro p _hp
      by_cases hpn : (∏ i, p i) = n
      · simp only [ite_eq_left hpn]
        rfl
      · simp only [ite_eq_right hpn, Complex.ofReal_zero]
    rw [ite_eq_left hn, hcast]
    have heq :
        (∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n),
          if (∏ i, p i) = n then (w p : ℂ) else 0) =
        ∑ p ∈ T, if (∏ i, p i) = n then (w p : ℂ) else 0 := by
      apply Finset.sum_congr_of_eq_on_inter
      · intro p hp hpT
        by_cases hpn : (∏ i, p i) = n
        · by_cases hw : w p = 0
          · simp only [ite_eq_left hpn, hw, Complex.ofReal_zero]
          · exfalso
            apply hpT
            apply Fintype.mem_piFinset.mpr
            exact (hcompact x hx₂ p
              (fun i => Nat.prime_of_mem_primesLE (Fintype.mem_piFinset.mp hp i))
              (by simpa only [hpn] using hn) hw).1
        · exact ite_eq_right hpn
      · intro p hp hpN
        by_cases hpn : (∏ i, p i) = n
        · exfalso
          apply hpN
          apply Fintype.mem_piFinset.mpr
          intro i
          apply Nat.mem_primesLE.mpr
          refine ⟨Nat.le_of_dvd (by
            rw [← hpn]
            exact Finset.prod_pos (fun i _ => (hprime p hp i).pos)) ?_, hprime p hp i⟩
          rw [← hpn]
          exact Finset.dvd_prod_of_mem p (Finset.mem_univ i)
        · exact ite_eq_right hpn
      · intro _ _ _
        rfl
    rw [heq]
    apply Finset.sum_congr rfl
    intro p _hp
    by_cases hpn : (∏ i, p i) = n
    · have hm : (∏ i, p i) ∈ N := by simpa only [hpn] using hn
      dsimp only [N] at hm
      simp only [ite_eq_left hpn, ite_eq_left hm]
    · simp only [ite_eq_right hpn]
  · rw [ite_eq_right hn]
    symm
    apply Finset.sum_eq_zero
    intro p _hp
    by_cases hpn : (∏ i, p i) = n
    · have hm : (∏ i, p i) ∉ N := by simpa only [hpn] using hn
      dsimp only [N] at hm
      simp only [ite_eq_left hpn, ite_eq_right hm]
    · simp only [ite_eq_right hpn]

open Classical in

noncomputable def sourceT4U1MonomialCuts (x : ℝ) : Finset MinorantFourMonomialCut :=
  {⟨Finset.univ, ∅, x, true, false⟩,
    ⟨Finset.univ, ∅, 2 * x, false, false⟩,
    ⟨{2}, ∅, x ^ ((9519 : ℝ) / 50000), true, false⟩,
    ⟨{2}, {1}, 1, false, true⟩,
    ⟨{1}, {0}, 1, false, true⟩,
    ⟨{0}, ∅, x ^ ((40481 : ℝ) / 100000), false, true⟩} ∪
  {⟨{0, 1}, ∅, x ^ ((59519 : ℝ) / 100000), true, true⟩,
    ⟨{1}, ∅, x ^ (1 - (1058 : ℝ) / 3125 - (40481 : ℝ) / 100000), false, true⟩,
    ⟨{2}, {3}, 1, false, false⟩,
    ⟨{1}, ∅, x ^ ((40481 : ℝ) / 100000), false, true⟩,
    ⟨{2, 3}, ∅, x ^ ((40481 : ℝ) / 100000), false, true⟩}

theorem sourceT4U1MonomialCuts_card_le (x : ℝ) :
    (sourceT4U1MonomialCuts x).card ≤ 32 := by
  classical
  unfold sourceT4U1MonomialCuts
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_le_six Finset.card_le_five).trans (by decide))

theorem sourceT4U1MonomialCuts_data (x : ℝ) (hx : 0 < x)
    (d : MinorantFourMonomialCut) (hd : d ∈ sourceT4U1MonomialCuts x) :
    d.numerator.Nonempty ∧ Disjoint d.numerator d.denominator ∧
      d.numerator.card + d.denominator.card ≤ 4 ∧ 0 < d.threshold := by
  classical
  simp only [sourceT4U1MonomialCuts, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with (rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl) <;>
      norm_num [Finset.card_fin, Finset.disjoint_left] <;>
        positivity

open Classical in
theorem sourceT4U1MonomialCuts_boolean (x : ℝ) (hx : 1 < x)
    (p q : Fin 4 → ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (htests : ∀ d ∈ sourceT4U1MonomialCuts x,
      (if d.lower then
        if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
      else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
      (if d.lower then
        if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
      else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) :
    (((∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
        sourceT4ExponentMask (fun i => Real.logb x (p i : ℝ)) = true ∧
        sourceU1ExponentMask (fun i => Real.logb x (p i : ℝ)) = false) ↔
      ((∏ i, q i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
        sourceT4ExponentMask (fun i => Real.logb x (q i : ℝ)) = true ∧
        sourceU1ExponentMask (fun i => Real.logb x (q i : ℝ)) = false)) ∧
    (((∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
        sourceU1ExponentMask (fun i => Real.logb x (p i : ℝ)) = true ∧
        sourceT4ExponentMask (fun i => Real.logb x (p i : ℝ)) = false) ↔
      ((∏ i, q i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
        sourceU1ExponentMask (fun i => Real.logb x (q i : ℝ)) = true ∧
        sourceT4ExponentMask (fun i => Real.logb x (q i : ℝ)) = false)) := by
  have hmask (r : Fin 4 → ℕ) (hr : ∀ i, 0 < r i) :
      (sourceT4ExponentMask (fun i => Real.logb x (r i : ℝ)) = true ↔
        x ^ ((9519 : ℝ) / 50000) ≤ (r 2 : ℝ) ∧
          (r 2 : ℝ) / r 1 < 1 ∧ (r 1 : ℝ) / r 0 < 1 ∧
          (r 0 : ℝ) < x ^ ((40481 : ℝ) / 100000) ∧
          x ^ ((59519 : ℝ) / 100000) < (r 0 : ℝ) * r 1 ∧
          (r 1 : ℝ) < x ^ (1 - (1058 : ℝ) / 3125 - (40481 : ℝ) / 100000) ∧
          (r 2 : ℝ) / r 3 ≤ 1) ∧
      (sourceU1ExponentMask (fun i => Real.logb x (r i : ℝ)) = true ↔
        x ^ ((9519 : ℝ) / 50000) ≤ (r 2 : ℝ) ∧
          (r 2 : ℝ) / r 1 < 1 ∧ (r 1 : ℝ) < x ^ ((40481 : ℝ) / 100000) ∧
          (r 2 : ℝ) * r 3 < x ^ ((40481 : ℝ) / 100000) ∧
          (r 1 : ℝ) < x ^ (1 - (1058 : ℝ) / 3125 - (40481 : ℝ) / 100000) ∧
          (r 2 : ℝ) / r 3 ≤ 1) := by
    have hpos (i : Fin 4) : 0 < (r i : ℝ) := by exact_mod_cast hr i
    have horder (i k : Fin 4) :
        (Real.logb x (r i : ℝ) < Real.logb x (r k : ℝ) ↔ (r i : ℝ) / r k < 1) ∧
        (Real.logb x (r i : ℝ) ≤ Real.logb x (r k : ℝ) ↔ (r i : ℝ) / r k ≤ 1) := by
      rw [Real.logb_lt_logb_iff hx (hpos i) (hpos k),
        Real.logb_le_logb hx (hpos i) (hpos k),
        div_lt_one (hpos k), div_le_one (hpos k)]
      exact ⟨Iff.rfl, Iff.rfl⟩
    have hlow (i : Fin 4) (t : ℝ) :
        t ≤ Real.logb x (r i : ℝ) ↔ x ^ t ≤ (r i : ℝ) :=
      Real.le_logb_iff_rpow_le hx (hpos i)
    have hlt (i : Fin 4) (t : ℝ) :
        Real.logb x (r i : ℝ) < t ↔ (r i : ℝ) < x ^ t :=
      Real.logb_lt_iff_lt_rpow hx (hpos i)
    have hpairlt (i k : Fin 4) (t : ℝ) :
        Real.logb x (r i : ℝ) + Real.logb x (r k : ℝ) < t ↔
          (r i : ℝ) * r k < x ^ t := by
      rw [← Real.logb_mul (hpos i).ne' (hpos k).ne',
        Real.logb_lt_iff_lt_rpow hx (mul_pos (hpos i) (hpos k))]
    have hpairgt (i k : Fin 4) (t : ℝ) :
        t < Real.logb x (r i : ℝ) + Real.logb x (r k : ℝ) ↔
          x ^ t < (r i : ℝ) * r k := by
      rw [← Real.logb_mul (hpos i).ne' (hpos k).ne',
        Real.lt_logb_iff_rpow_lt hx (mul_pos (hpos i) (hpos k))]
    constructor
    · simp only [sourceT4ExponentMask, decide_eq_true_eq]
      rw [(horder 2 1).1, (horder 1 0).1, (horder 2 3).2]
      simp only [hlow, hlt, hpairgt]
    · simp only [sourceU1ExponentMask, decide_eq_true_eq]
      rw [(horder 2 1).1, (horder 2 3).2]
      simp only [hlow, hlt, hpairlt]
  have hcarrier (r : Fin 4 → ℕ) :
      (∏ i, r i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ↔
        x ≤ ∏ i, (r i : ℝ) ∧ (∏ i, (r i : ℝ)) ≤ 2 * x := by
    rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity)]
    push_cast
    rfl
  simp only [sourceT4U1MonomialCuts, Finset.forall_mem_union,
    Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at htests
  obtain ⟨⟨hlo, hhi, hxi, h21, h10, h0a⟩, h01, h1z, h23, h1a, h23a⟩ := htests
  simp only [MinorantFourMonomialCut.value, Bool.false_eq_true, ite_true, ite_false,
    Finset.prod_empty, Finset.prod_singleton, div_one,
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
    Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)] at hlo hhi hxi h21 h10 h0a h01 h1z h23 h1a h23a
  have hc : ((∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) ↔
      ((∏ i, q i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) := by
    rw [hcarrier p, hcarrier q]
    exact and_congr hlo hhi
  have hT : sourceT4ExponentMask (fun i => Real.logb x (p i : ℝ)) =
      sourceT4ExponentMask (fun i => Real.logb x (q i : ℝ)) := by
    apply Bool.eq_iff_iff.mpr
    rw [(hmask p hp).1, (hmask q hq).1]
    exact and_congr hxi (and_congr h21 (and_congr h10
      (and_congr h0a (and_congr h01 (and_congr h1z h23)))))
  have hU : sourceU1ExponentMask (fun i => Real.logb x (p i : ℝ)) =
      sourceU1ExponentMask (fun i => Real.logb x (q i : ℝ)) := by
    apply Bool.eq_iff_iff.mpr
    rw [(hmask p hp).2, (hmask q hq).2]
    exact and_congr hxi (and_congr h21 (and_congr h1a
      (and_congr h23a (and_congr h1z h23))))
  constructor <;> rw [hT, hU] <;> exact and_congr hc Iff.rfl

open Classical in
theorem sourceT4U1_tuple_discrepancy_split
    (x : ℝ) (T : Finset (Fin 4 → ℕ)) (N : Finset ℕ) (q a : ℕ) :
    fullDiscrepancy (∑ p ∈ T, Finsupp.single (∏ i, p i)
      (if (∏ i, p i) ∈ N then
        (((if sourceT4ExponentMask (fun i => Real.logb x (p i : ℝ)) then (1 : ℝ) else 0) -
          (if sourceU1ExponentMask (fun i => Real.logb x (p i : ℝ)) then 1 else 0) : ℝ) : ℂ)
      else 0)) q a =
    fullDiscrepancy (∑ p ∈ T, Finsupp.single (∏ i, p i)
      (@ite ℂ ((∏ i, p i) ∈ N ∧
        sourceT4ExponentMask (fun i => Real.logb x (p i : ℝ)) = true ∧
        sourceU1ExponentMask (fun i => Real.logb x (p i : ℝ)) = false)
        (Classical.propDecidable _) 1 0)) q a -
    fullDiscrepancy (∑ p ∈ T, Finsupp.single (∏ i, p i)
      (@ite ℂ ((∏ i, p i) ∈ N ∧
        sourceU1ExponentMask (fun i => Real.logb x (p i : ℝ)) = true ∧
        sourceT4ExponentMask (fun i => Real.logb x (p i : ℝ)) = false)
        (Classical.propDecidable _) 1 0)) q a := by
  simp only [fullDiscrepancy_indexed_sample, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _hp
  by_cases hn : (∏ i, p i) ∈ N
  · simp only [hn, ite_true, true_and]
    cases sourceT4ExponentMask (fun i => Real.logb x (p i : ℝ)) <;>
      cases sourceU1ExponentMask (fun i => Real.logb x (p i : ℝ)) <;> norm_num
  · simp [hn]

section

variable {arity : ℕ}
open Classical in
theorem finite_small_prime_box_cut_decomposition
    (P : Finset ℕ) (bin : ℕ → ℕ) (C : (Fin (arity + 1) → ℕ) → Prop) :
    let T := Fintype.piFinset (fun _ : Fin (arity + 1) => P)
    let label (p : Fin (arity + 1) → ℕ) : Fin (arity + 1) → ℕ := fun i => bin (p i)
    let B := T.image label
    let U (b : Fin (arity + 1) → ℕ) := T.filter (fun p => label p = b)
    let I := B.filter (fun b => ∀ p ∈ U b, C p)
    let D := B.filter (fun b => (∃ p ∈ U b, C p) ∧ ¬∀ p ∈ U b, C p)
    (∀ b, U b = Fintype.piFinset (fun i : Fin (arity + 1) =>
      P.filter (fun p => bin p = b i))) ∧
    (∀ b ∈ B, (U b).Nonempty) ∧
    (∀ K : ℕ, (∀ p ∈ P, bin p < K) → B.card ≤ K ^ (arity + 1)) ∧
    (∀ b ∈ D, (∃ p ∈ U b, C p) ∧ ∃ p ∈ U b, ¬C p) ∧
    (∀ w : ℕ → ℂ,
      (∑ p ∈ T, if C p then w (∏ i, p i) else 0) =
        (∑ b ∈ I, ∑ p ∈ U b, w (∏ i, p i)) +
          ∑ b ∈ D, ∑ p ∈ U b, if C p then w (∏ i, p i) else 0) ∧
    (∀ n : ℕ,
      0 ≤ (∑ b ∈ D, ∑ p ∈ U b,
        if (∏ i, p i) = n ∧ C p then (1 : ℝ) else 0) ∧
      (∑ b ∈ D, ∑ p ∈ U b,
        if (∏ i, p i) = n ∧ C p then (1 : ℝ) else 0) ≤
        ∑ b ∈ D, ∑ p ∈ U b,
          if (∏ i, p i) = n then (1 : ℝ) else 0) := by
  intro T label B U I D
  have hbox (b : Fin (arity + 1) → ℕ) :
      U b = Fintype.piFinset (fun i : Fin (arity + 1) => P.filter (fun p => bin p = b i)) := by
    ext p
    simp only [U, T, label, Finset.mem_filter, Fintype.mem_piFinset, funext_iff,
      forall_and]
  refine ⟨hbox, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  · intro K hK
    have hsub : B ⊆ Fintype.piFinset (fun _ : Fin (arity + 1) => Finset.range K) := by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      exact Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_range.mpr (hK (p i) (Fintype.mem_piFinset.mp hp i))
    simpa only [Fintype.card_piFinset_const, Finset.card_range, Fintype.card_fin]
      using Finset.card_le_card hsub
  · intro b hb
    have h := (Finset.mem_filter.mp hb).2
    exact ⟨h.1, by simpa only [not_forall, exists_prop] using h.2⟩
  · intro w
    let F (b : Fin (arity + 1) → ℕ) : ℂ :=
      ∑ p ∈ U b, if C p then w (∏ i, p i) else 0
    let G (b : Fin (arity + 1) → ℕ) : ℂ := ∑ p ∈ U b, w (∏ i, p i)
    have hfiber :
        (∑ b ∈ B, F b) = ∑ p ∈ T, if C p then w (∏ i, p i) else 0 :=
      Finset.sum_fiberwise_of_maps_to
        (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        (fun p => if C p then w (∏ i, p i) else 0)
    have hsplit (b : Fin (arity + 1) → ℕ) :
        F b = (if ∀ p ∈ U b, C p then G b else 0) +
          if (∃ p ∈ U b, C p) ∧ ¬∀ p ∈ U b, C p then F b else 0 := by
      by_cases hg : ∀ p ∈ U b, C p
      · have hFG : F b = G b := by
          apply Finset.sum_congr rfl
          intro p hp
          exact ite_eq_left (hg p hp)
        rw [ite_eq_left hg, ite_eq_right (fun h => h.2 hg), add_zero]
        exact hFG
      · by_cases ha : ∃ p ∈ U b, C p
        · rw [ite_eq_right hg, ite_eq_left ⟨ha, hg⟩, zero_add]
        · have hzero : F b = 0 := by
            apply Finset.sum_eq_zero
            intro p hp
            exact ite_eq_right (fun hCp => ha ⟨p, hp, hCp⟩)
          rw [ite_eq_right hg, ite_eq_right (fun h => ha h.1), zero_add]
          exact hzero
    rw [← hfiber]
    calc
      (∑ b ∈ B, F b) = ∑ b ∈ B,
          ((if ∀ p ∈ U b, C p then G b else 0) +
            if (∃ p ∈ U b, C p) ∧ ¬∀ p ∈ U b, C p then F b else 0) :=
        Finset.sum_congr rfl (fun b _ => hsplit b)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [I, D, Finset.sum_filter]
        rfl
  · intro n
    constructor
    · apply Finset.sum_nonneg
      intro b hb
      exact Finset.sum_nonneg fun p hp => by split_ifs <;> norm_num
    · apply Finset.sum_le_sum
      intro b hb
      apply Finset.sum_le_sum
      intro p hp
      by_cases hn : (∏ i, p i) = n <;> by_cases hc : C p <;> simp [hn, hc]

theorem small_prime_geometric_bin_eq_closed_interval
    (x h : ℝ) (hx : 0 < x) (hh : 0 < h) (k : ℕ) :
    let P : Finset ℕ :=
      (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
        ⌊x ^ ((9 : ℝ) / 10)⌋₊).filter Nat.Prime
    let L : ℝ := max (x ^ ((9519 : ℝ) / 50000)) ((1 + h) ^ k)
    let U : ℝ := min (x ^ ((9 : ℝ) / 10))
      ((⌈(1 + h) ^ (k + 1)⌉₊ - 1 : ℕ) : ℝ)
    P.filter (fun n : ℕ => ⌊Real.logb (1 + h) (n : ℝ)⌋₊ = k) =
      (Finset.Icc ⌈L⌉₊ ⌊U⌋₊).filter Nat.Prime := by
  classical
  intro P L U
  have hpow : 0 ≤ x ^ ((9 : ℝ) / 10) := (Real.rpow_pos_of_pos hx _).le
  have hU : 0 ≤ U := le_min hpow (Nat.cast_nonneg _)
  ext n
  by_cases hp : n.Prime
  · simp only [P, Finset.mem_filter, Finset.mem_Icc, hp, and_true,
      geometric_bin_integer_interval h hh n k hp.one_lt.le,
      Nat.ceil_le, Nat.le_floor_iff hpow, Nat.le_floor_iff hU]
    dsimp [L, U]
    rw [max_le_iff, le_min_iff, Nat.cast_le]
    tauto
  · simp [P, hp]

theorem small_prime_geometric_active_scales (hArity : arity ≤ 3)
    (x h : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (hh1 : h ≤ 1)
    (b p : Fin (arity + 1) → ℕ) :
    let P : Finset ℕ :=
      (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
        ⌊x ^ ((9 : ℝ) / 10)⌋₊).filter Nat.Prime
    let L (i : Fin (arity + 1)) : ℝ := max (x ^ ((9519 : ℝ) / 50000)) ((1 + h) ^ b i)
    let U (i : Fin (arity + 1)) : ℝ := min (x ^ ((9 : ℝ) / 10))
      ((⌈(1 + h) ^ (b i + 1)⌉₊ - 1 : ℕ) : ℝ)
    (∀ i, p i ∈ P) →
    (∀ i, ⌊Real.logb (1 + h) (p i : ℝ)⌋₊ = b i) →
    (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ →
    (∀ i, x ^ ((1 : ℝ) / 10) ≤ L i ∧ L i ≤ U i ∧ U i ≤ 2 * L i) ∧
      x / 32 ≤ ∏ i, L i ∧ (∏ i, L i) ≤ 2 * x := by
  classical
  intro P L U hp hlabel hprod
  have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hbase : 0 < 1 + h := by linarith
  have hL (i : Fin (arity + 1)) : 0 ≤ L i :=
    (Real.rpow_pos_of_pos hx0 _).le.trans (le_max_left _ _)
  have hpLU (i : Fin (arity + 1)) : L i ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ U i := by
    have hm : p i ∈ P.filter (fun n : ℕ => ⌊Real.logb (1 + h) (n : ℝ)⌋₊ = b i) :=
      Finset.mem_filter.mpr ⟨hp i, hlabel i⟩
    rw [small_prime_geometric_bin_eq_closed_interval x h hx0 hh (b i)] at hm
    have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    exact ⟨Nat.le_of_ceil_le hm'.1,
      (Nat.cast_le.mpr hm'.2).trans (Nat.floor_le (by positivity))⟩
  have hU (i : Fin (arity + 1)) : U i ≤ 2 * L i := by
    have hceil : 0 < ⌈(1 + h) ^ (b i + 1)⌉₊ :=
      Nat.ceil_pos.mpr (pow_pos hbase _)
    have htop : ((⌈(1 + h) ^ (b i + 1)⌉₊ - 1 : ℕ) : ℝ) <
        (1 + h) ^ (b i + 1) := Nat.lt_ceil.mp (by omega)
    calc
      U i ≤ ((⌈(1 + h) ^ (b i + 1)⌉₊ - 1 : ℕ) : ℝ) := min_le_right _ _
      _ ≤ (1 + h) ^ (b i + 1) := htop.le
      _ = (1 + h) * (1 + h) ^ b i := by rw [pow_succ]; ring
      _ ≤ 2 * L i := mul_le_mul (by linarith) (le_max_right _ _)
        (pow_nonneg hbase.le _) (by norm_num)
  have hproduct : x ≤ ∏ i, (p i : ℝ) ∧ (∏ i, (p i : ℝ)) ≤ 2 * x := by
    have hmem := Finset.mem_Icc.mp hprod
    constructor
    · exact_mod_cast Nat.le_of_ceil_le hmem.1
    · exact_mod_cast (Nat.cast_le.mpr hmem.2).trans (Nat.floor_le (by positivity))
  have hupper : (∏ i, L i) ≤ 2 * x :=
    (Finset.prod_le_prod₀ (fun i _ => hL i) (fun i _ => (hpLU i).1)).trans hproduct.2
  have hcompare : (∏ i, (p i : ℝ)) ≤ 32 * ∏ i, L i := by
    calc
      _ ≤ ∏ i, 2 * L i := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun i _ => (hpLU i).2.trans (hU i))
      _ = (2 : ℝ) ^ (arity + 1) * ∏ i, L i := by
        rw [Finset.prod_mul_distrib]
        simp
      _ ≤ 32 * ∏ i, L i := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (by omega : arity + 1 ≤ 5)).trans_eq (by norm_num))
        (Finset.prod_nonneg fun i _ => hL i)
  refine ⟨?_, ?_, hupper⟩
  · intro i
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num :
      (1 : ℝ) / 10 ≤ (9519 : ℝ) / 50000)).trans (le_max_left _ _),
      (hpLU i).1.trans (hpLU i).2, hU i⟩
  · linarith [hproduct.1, hcompare]

open Classical in
theorem small_prime_geometric_box_card_polylog (hArity : arity ≤ 3)
    (D x : ℝ) (hD : 0 ≤ D) (hx : Real.exp 1 ≤ x) :
    let h := (Real.log x) ^ (-D)
    let P : Finset ℕ :=
      (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
        ⌊x ^ ((9 : ℝ) / 10)⌋₊).filter Nat.Prime
    let T := Fintype.piFinset (fun _ : Fin (arity + 1) => P)
    let label (p : Fin (arity + 1) → ℕ) : Fin (arity + 1) → ℕ :=
      fun i => ⌊Real.logb (1 + h) (p i : ℝ)⌋₊
    ((T.image label).card : ℝ) ≤
      (6 : ℝ) ^ 4 * (Real.log x) ^ (4 * (D + 1)) := by
  intro h P T label
  have hmesh := four_geometric_log_mesh_spec D x hD hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  let K : ℕ := ⌈Real.logb (1 + h) (2 * x)⌉₊ + 1
  have hK (n : ℕ) (hn : n ∈ P) : ⌊Real.logb (1 + h) (n : ℝ)⌋₊ < K := by
    obtain ⟨hnI, hnprime⟩ := Finset.mem_filter.mp hn
    have hupper : (n : ℝ) ≤ 2 * x := by
      calc
        _ ≤ x ^ ((9 : ℝ) / 10) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).2).trans
            (Nat.floor_le (Real.rpow_pos_of_pos hx0 _).le)
        _ ≤ x := Real.rpow_le_self_of_one_le hx1 (by norm_num)
        _ ≤ 2 * x := by linarith
    exact geometric_bin_label_bound h x hmesh.1 n hnprime.one_lt.le hupper
  have hcard : (T.image label).card ≤ K ^ (arity + 1) :=
    (finite_small_prime_box_cut_decomposition P
      (fun n : ℕ => ⌊Real.logb (1 + h) (n : ℝ)⌋₊) (fun _ => True)).2.2.1 K hK
  have hKone : (1 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  exact (show ((T.image label).card : ℝ) ≤ (K : ℝ) ^ (arity + 1)
    by exact_mod_cast hcard).trans
      ((pow_le_pow_right₀ hKone (by omega : arity + 1 ≤ 4)).trans hmesh.2.2)

end

section
open scoped ContDiff

open Classical in
theorem finite_five_prime_box_cut_decomposition
    (P : Finset ℕ) (bin : ℕ → ℕ) (C : (Fin 5 → ℕ) → Prop) :
    let T := Fintype.piFinset (fun _ : Fin 5 => P)
    let label (p : Fin 5 → ℕ) : Fin 5 → ℕ := fun i => bin (p i)
    let B := T.image label
    let U (b : Fin 5 → ℕ) := T.filter (fun p => label p = b)
    let I := B.filter (fun b => ∀ p ∈ U b, C p)
    let D := B.filter (fun b => (∃ p ∈ U b, C p) ∧ ¬∀ p ∈ U b, C p)
    (∀ b, U b = Fintype.piFinset (fun i : Fin 5 =>
      P.filter (fun p => bin p = b i))) ∧
    (∀ b ∈ B, (U b).Nonempty) ∧
    (∀ K : ℕ, (∀ p ∈ P, bin p < K) → B.card ≤ K ^ 5) ∧
    (∀ b ∈ D, (∃ p ∈ U b, C p) ∧ ∃ p ∈ U b, ¬C p) ∧
    (∀ w : ℕ → ℂ,
      (∑ p ∈ T, if C p then w (∏ i, p i) else 0) =
        (∑ b ∈ I, ∑ p ∈ U b, w (∏ i, p i)) +
          ∑ b ∈ D, ∑ p ∈ U b, if C p then w (∏ i, p i) else 0) ∧
    (∀ n : ℕ,
      0 ≤ (∑ b ∈ D, ∑ p ∈ U b,
        if (∏ i, p i) = n ∧ C p then (1 : ℝ) else 0) ∧
      (∑ b ∈ D, ∑ p ∈ U b,
        if (∏ i, p i) = n ∧ C p then (1 : ℝ) else 0) ≤
        ∑ b ∈ D, ∑ p ∈ U b,
          if (∏ i, p i) = n then (1 : ℝ) else 0) :=
  finite_small_prime_box_cut_decomposition (arity := 4) P bin C

open Classical in
theorem compact_prime_geometric_box_card_polylog
    (D x : ℝ) (hD : 0 ≤ D) (hx : Real.exp 1 ≤ x) :
    let h := (Real.log x) ^ (-D)
    let P : Finset ℕ :=
      (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
        ⌊x ^ ((6 : ℝ) / 25)⌋₊).filter Nat.Prime
    let T := Fintype.piFinset (fun _ : Fin 5 => P)
    let label (p : Fin 5 → ℕ) : Fin 5 → ℕ :=
      fun i => ⌊Real.logb (1 + h) (p i : ℝ)⌋₊
    ((T.image label).card : ℝ) ≤
      (6 : ℝ) ^ 5 * (Real.log x) ^ (5 * (D + 1)) := by
  intro h P T label
  have hmesh := geometric_log_mesh_spec D x hD hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  let K : ℕ := ⌈Real.logb (1 + h) (2 * x)⌉₊ + 1
  have hK (n : ℕ) (hn : n ∈ P) : ⌊Real.logb (1 + h) (n : ℝ)⌋₊ < K := by
    obtain ⟨hnI, hnprime⟩ := Finset.mem_filter.mp hn
    have hupper : (n : ℝ) ≤ 2 * x := by
      calc
        _ ≤ x ^ ((6 : ℝ) / 25) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).2).trans
            (Nat.floor_le (Real.rpow_pos_of_pos hx0 _).le)
        _ ≤ x := Real.rpow_le_self_of_one_le hx1 (by norm_num)
        _ ≤ 2 * x := by linarith
    exact geometric_bin_label_bound h x hmesh.1 n hnprime.one_lt.le hupper
  have hcard : (T.image label).card ≤ K ^ 5 :=
    (finite_five_prime_box_cut_decomposition P
      (fun n : ℕ => ⌊Real.logb (1 + h) (n : ℝ)⌋₊) (fun _ => True)).2.2.1 K hK
  exact (show ((T.image label).card : ℝ) ≤ (K : ℝ) ^ 5 by exact_mod_cast hcard).trans
    hmesh.2.2

end

open Classical in
theorem finite_four_prime_box_cut_decomposition
    (P : Finset ℕ) (bin : ℕ → ℕ) (C : (Fin 4 → ℕ) → Prop) :
    let T := Fintype.piFinset (fun _ : Fin 4 => P)
    let label (p : Fin 4 → ℕ) : Fin 4 → ℕ := fun i => bin (p i)
    let B := T.image label
    let U (b : Fin 4 → ℕ) := T.filter (fun p => label p = b)
    let I := B.filter (fun b => ∀ p ∈ U b, C p)
    let D := B.filter (fun b => (∃ p ∈ U b, C p) ∧ ¬∀ p ∈ U b, C p)
    (∀ b, U b = Fintype.piFinset (fun i : Fin 4 =>
      P.filter (fun p => bin p = b i))) ∧
    (∀ b ∈ B, (U b).Nonempty) ∧
    (∀ K : ℕ, (∀ p ∈ P, bin p < K) → B.card ≤ K ^ 4) ∧
    (∀ b ∈ D, (∃ p ∈ U b, C p) ∧ ∃ p ∈ U b, ¬C p) ∧
    (∀ w : ℕ → ℂ,
      (∑ p ∈ T, if C p then w (∏ i, p i) else 0) =
        (∑ b ∈ I, ∑ p ∈ U b, w (∏ i, p i)) +
          ∑ b ∈ D, ∑ p ∈ U b, if C p then w (∏ i, p i) else 0) ∧
    (∀ n : ℕ,
      0 ≤ (∑ b ∈ D, ∑ p ∈ U b,
        if (∏ i, p i) = n ∧ C p then (1 : ℝ) else 0) ∧
      (∑ b ∈ D, ∑ p ∈ U b,
        if (∏ i, p i) = n ∧ C p then (1 : ℝ) else 0) ≤
        ∑ b ∈ D, ∑ p ∈ U b,
          if (∏ i, p i) = n then (1 : ℝ) else 0) :=
  finite_small_prime_box_cut_decomposition (arity := 3) P bin C

open Classical in
theorem four_prime_geometric_box_card_polylog
    (D x : ℝ) (hD : 0 ≤ D) (hx : Real.exp 1 ≤ x) :
    let h := (Real.log x) ^ (-D)
    let P : Finset ℕ :=
      (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
        ⌊x ^ ((11 : ℝ) / 25)⌋₊).filter Nat.Prime
    let T := Fintype.piFinset (fun _ : Fin 4 => P)
    let label (p : Fin 4 → ℕ) : Fin 4 → ℕ :=
      fun i => ⌊Real.logb (1 + h) (p i : ℝ)⌋₊
    ((T.image label).card : ℝ) ≤
      (6 : ℝ) ^ 4 * (Real.log x) ^ (4 * (D + 1)) := by
  intro h P T label
  have hmesh := four_geometric_log_mesh_spec D x hD hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  let K : ℕ := ⌈Real.logb (1 + h) (2 * x)⌉₊ + 1
  have hK (n : ℕ) (hn : n ∈ P) : ⌊Real.logb (1 + h) (n : ℝ)⌋₊ < K := by
    obtain ⟨hnI, hnprime⟩ := Finset.mem_filter.mp hn
    have hupper : (n : ℝ) ≤ 2 * x := by
      calc
        _ ≤ x ^ ((11 : ℝ) / 25) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).2).trans
            (Nat.floor_le (Real.rpow_pos_of_pos hx0 _).le)
        _ ≤ x := Real.rpow_le_self_of_one_le hx1 (by norm_num)
        _ ≤ 2 * x := by linarith
    exact geometric_bin_label_bound h x hmesh.1 n hnprime.one_lt.le hupper
  have hcard : (T.image label).card ≤ K ^ 4 :=
    (finite_four_prime_box_cut_decomposition P
      (fun n : ℕ => ⌊Real.logb (1 + h) (n : ℝ)⌋₊) (fun _ => True)).2.2.1 K hK
  exact (show ((T.image label).card : ℝ) ≤ (K : ℝ) ^ 4 by exact_mod_cast hcard).trans
    hmesh.2.2

section

variable {arity : ℕ}

open Classical in
theorem finite_small_prime_box_discrepancy_cover
    (P : Finset ℕ) (bin : ℕ → ℕ) (C : (Fin (arity + 1) → ℕ) → Prop)
    (Q : Finset ℕ) (a : ℕ → ℕ) :
    let T := Fintype.piFinset (fun _ : Fin (arity + 1) => P)
    let label (p : Fin (arity + 1) → ℕ) : Fin (arity + 1) → ℕ := fun i => bin (p i)
    let B := T.image label
    let U (b : Fin (arity + 1) → ℕ) := T.filter (fun p => label p = b)
    let A := B.filter (fun b => ∃ p ∈ U b, C p)
    let D := A.filter (fun b => ¬∀ p ∈ U b, C p)
    let Fcut : ℕ →₀ ℂ :=
      ∑ p ∈ T, Finsupp.single (∏ i, p i) (if C p then 1 else 0)
    let Fbox (b : Fin (arity + 1) → ℕ) : ℕ →₀ ℂ :=
      ∑ p ∈ U b, Finsupp.single (∏ i, p i) 1
    (∑ q ∈ Q, ‖fullDiscrepancy Fcut q (a q)‖) ≤
      (∑ b ∈ A, ∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
        2 * (∑ b ∈ D, ((U b).card : ℝ)) * ∑ q ∈ Q, 1 / (q.totient : ℝ) := by
  intro T label B U A D Fcut Fbox
  let I := B.filter (fun b => ∀ p ∈ U b, C p)
  let E (b : Fin (arity + 1) → ℕ) : ℕ →₀ ℂ :=
    ∑ p ∈ U b, Finsupp.single (∏ i, p i) (if C p then 1 else 0)
  obtain ⟨_, hnonempty, _, _, hsplit, _⟩ :=
    finite_small_prime_box_cut_decomposition P bin C
  have hsplit' (w : ℕ → ℂ) :
      (∑ p ∈ T, if C p then w (∏ i, p i) else 0) =
        (∑ b ∈ I, ∑ p ∈ U b, w (∏ i, p i)) +
          ∑ b ∈ D, ∑ p ∈ U b, if C p then w (∏ i, p i) else 0 := by
    simpa only [D, A, Finset.filter_filter] using hsplit w
  have hIA : I ⊆ A := by
    intro b hb
    obtain ⟨hbB, hbC⟩ := Finset.mem_filter.mp hb
    obtain ⟨p, hp⟩ := hnonempty b hbB
    exact Finset.mem_filter.mpr ⟨hbB, p, hp, hbC p hp⟩
  have hdisjoint : Disjoint I D := by
    apply Finset.disjoint_left.mpr
    intro b hbI hbD
    exact (Finset.mem_filter.mp hbD).2 (Finset.mem_filter.mp hbI).2
  have hunion : I ∪ D = A := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset hIA (Finset.filter_subset _ _)
    · intro b hbA
      by_cases hall : ∀ p ∈ U b, C p
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbA).1, hall⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hbA, hall⟩))
  have hpush (V : Finset (Fin (arity + 1) → ℕ)) (f : (Fin (arity + 1) → ℕ) → ℂ) :
      (∑ p ∈ V, Finsupp.single (∏ i, p i) (f p)) =
        ∑ n ∈ V.image (fun p => ∏ i, p i),
          Finsupp.single n (∑ p ∈ V, if (∏ i, p i) = n then f p else 0) := by
    ext n
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hn : n ∈ V.image (fun p => ∏ i, p i)
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn]
      apply Finset.sum_eq_zero
      intro p hp
      exact ite_eq_right (fun heq => hn (Finset.mem_image.mpr ⟨p, hp, heq⟩))
  have hboundary (b : Fin (arity + 1) → ℕ) (q r : ℕ) :
      ‖fullDiscrepancy (E b) q r‖ ≤
        ‖fullDiscrepancy (Fbox b) q r‖ + 2 * ((U b).card : ℝ) / (q.totient : ℝ) := by
    let V := (U b).image (fun p => ∏ i, p i)
    let e : ℕ → ℂ := fun n =>
      ∑ p ∈ U b, if (∏ i, p i) = n then (if C p then 1 else 0) else 0
    let g : ℕ → ℝ := fun n =>
      ∑ p ∈ U b, if (∏ i, p i) = n then 1 else 0
    have hE : E b = ∑ n ∈ V, Finsupp.single n (e n) :=
      hpush (U b) (fun p => if C p then 1 else 0)
    have hcast (n : ℕ) : (g n : ℂ) =
        ∑ p ∈ U b, if (∏ i, p i) = n then (1 : ℂ) else 0 := by
      simp only [g, Complex.ofReal_sum, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero]
    have hFbox : Fbox b = ∑ n ∈ V, Finsupp.single n (g n : ℂ) := by
      change (∑ p ∈ U b, Finsupp.single (∏ i, p i) (1 : ℂ)) = _
      rw [hpush]
      apply Finset.sum_congr rfl
      intro n _hn
      rw [hcast]
    have hg : ∀ n ∈ V, 0 ≤ g n := by
      intro n _hn
      exact Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
    have heg : ∀ n ∈ V, ‖e n‖ ≤ g n := by
      intro n _hn
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro p _hp
      by_cases hp : (∏ i, p i) = n <;> by_cases hc : C p <;> simp [hp, hc]
    have hmass : (∑ n ∈ V, g n) = ((U b).card : ℝ) := by
      dsimp only [g]
      rw [Finset.sum_comm]
      calc
        _ = ∑ _p ∈ U b, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact Finset.sum_ite_eq_of_mem V (∏ i, p i) (fun _ => (1 : ℝ))
            (Finset.mem_image_of_mem _ hp)
        _ = _ := by simp
    have hbound := fullDiscrepancy_sample_le_positive_majorant V e g hg heg q r
    rw [← hE, ← hFbox, hmass] at hbound
    exact hbound
  have hdelta (q : ℕ) :
      fullDiscrepancy Fcut q (a q) =
        (∑ b ∈ I, fullDiscrepancy (Fbox b) q (a q)) +
          ∑ b ∈ D, fullDiscrepancy (E b) q (a q) := by
    let w : ℕ → ℂ := fun n =>
      (if n % q = a q % q then 1 else 0) -
        (if Nat.Coprime n q then 1 else 0) / (q.totient : ℂ)
    simpa only [Fcut, Fbox, E, fullDiscrepancy_indexed_sample, ite_mul, one_mul, zero_mul]
      using hsplit' w
  have hpoint (q : ℕ) :
      ‖fullDiscrepancy Fcut q (a q)‖ ≤
        (∑ b ∈ A, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
          2 * (∑ b ∈ D, ((U b).card : ℝ)) / (q.totient : ℝ) := by
    calc
      _ = ‖(∑ b ∈ I, fullDiscrepancy (Fbox b) q (a q)) +
          ∑ b ∈ D, fullDiscrepancy (E b) q (a q)‖ := by rw [hdelta]
      _ ≤ (∑ b ∈ I, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
          ∑ b ∈ D, ‖fullDiscrepancy (E b) q (a q)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
      _ ≤ (∑ b ∈ I, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
          ∑ b ∈ D, (‖fullDiscrepancy (Fbox b) q (a q)‖ +
            2 * ((U b).card : ℝ) / (q.totient : ℝ)) :=
        (add_le_add) (le_refl _) (Finset.sum_le_sum fun b _hb => hboundary b q (a q))
      _ = _ := by
        rw [Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_union hdisjoint, hunion]
        congr 1
        rw [← Finset.sum_div, ← Finset.mul_sum]
  calc
    _ ≤ ∑ q ∈ Q,
        ((∑ b ∈ A, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
          2 * (∑ b ∈ D, ((U b).card : ℝ)) / (q.totient : ℝ)) :=
      Finset.sum_le_sum fun q _hq => hpoint q
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      simp only [div_eq_mul_inv, one_mul, Finset.mul_sum]

open Classical in
theorem finite_small_prime_box_relative_discrepancy_cover
    (P : Finset ℕ) (bin : ℕ → ℕ) (C : (Fin (arity + 1) → ℕ) → Prop)
    (R : ℕ → Prop)
    (hCR : ∀ p ∈ Fintype.piFinset (fun _ : Fin (arity + 1) => P),
      C p → R (∏ i, p i))
    (Q : Finset ℕ) (a : ℕ → ℕ) :
    let T := Fintype.piFinset (fun _ : Fin (arity + 1) => P)
    let label (p : Fin (arity + 1) → ℕ) : Fin (arity + 1) → ℕ := fun i => bin (p i)
    let B := T.image label
    let U (b : Fin (arity + 1) → ℕ) := T.filter (fun p => label p = b)
    let A := B.filter (fun b => ∃ p ∈ U b, C p)
    let D := A.filter (fun b => ¬∀ p ∈ U b, C p)
    let Fcut : ℕ →₀ ℂ :=
      ∑ p ∈ T, Finsupp.single (∏ i, p i) (if C p then 1 else 0)
    let Fbox (b : Fin (arity + 1) → ℕ) : ℕ →₀ ℂ :=
      ∑ p ∈ U b, Finsupp.single (∏ i, p i) (if R (∏ i, p i) then 1 else 0)
    (∑ q ∈ Q, ‖fullDiscrepancy Fcut q (a q)‖) ≤
      (∑ b ∈ A, ∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
        2 * (∑ b ∈ D, ((U b).card : ℝ)) * ∑ q ∈ Q, 1 / (q.totient : ℝ) := by
  intro T label B U A D Fcut Fbox
  let I := B.filter (fun b => ∀ p ∈ U b, C p)
  let E (b : Fin (arity + 1) → ℕ) : ℕ →₀ ℂ :=
    ∑ p ∈ U b, Finsupp.single (∏ i, p i) (if C p then 1 else 0)
  obtain ⟨_, hnonempty, _, _, hsplit, _⟩ :=
    finite_small_prime_box_cut_decomposition P bin C
  have hsplit' (w : ℕ → ℂ) :
      (∑ p ∈ T, if C p then w (∏ i, p i) else 0) =
        (∑ b ∈ I, ∑ p ∈ U b, if R (∏ i, p i) then w (∏ i, p i) else 0) +
          ∑ b ∈ D, ∑ p ∈ U b, if C p then w (∏ i, p i) else 0 := by
    have hold :
        (∑ p ∈ T, if C p then w (∏ i, p i) else 0) =
          (∑ b ∈ I, ∑ p ∈ U b, w (∏ i, p i)) +
            ∑ b ∈ D, ∑ p ∈ U b, if C p then w (∏ i, p i) else 0 := by
      simpa only [D, A, Finset.filter_filter] using hsplit w
    rw [hold]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro p hp
    exact (ite_eq_left (hCR p (Finset.mem_filter.mp hp).1
      ((Finset.mem_filter.mp hb).2 p hp))).symm
  have hIA : I ⊆ A := by
    intro b hb
    obtain ⟨hbB, hbC⟩ := Finset.mem_filter.mp hb
    obtain ⟨p, hp⟩ := hnonempty b hbB
    exact Finset.mem_filter.mpr ⟨hbB, p, hp, hbC p hp⟩
  have hdisjoint : Disjoint I D := by
    apply Finset.disjoint_left.mpr
    intro b hbI hbD
    exact (Finset.mem_filter.mp hbD).2 (Finset.mem_filter.mp hbI).2
  have hunion : I ∪ D = A := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset hIA (Finset.filter_subset _ _)
    · intro b hbA
      by_cases hall : ∀ p ∈ U b, C p
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbA).1, hall⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hbA, hall⟩))
  have hpush (V : Finset (Fin (arity + 1) → ℕ)) (f : (Fin (arity + 1) → ℕ) → ℂ) :
      (∑ p ∈ V, Finsupp.single (∏ i, p i) (f p)) =
        ∑ n ∈ V.image (fun p => ∏ i, p i),
          Finsupp.single n (∑ p ∈ V, if (∏ i, p i) = n then f p else 0) := by
    ext n
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hn : n ∈ V.image (fun p => ∏ i, p i)
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn]
      apply Finset.sum_eq_zero
      intro p hp
      exact ite_eq_right (fun heq => hn (Finset.mem_image.mpr ⟨p, hp, heq⟩))
  have hboundary (b : Fin (arity + 1) → ℕ) (q r : ℕ) :
      ‖fullDiscrepancy (E b) q r‖ ≤
        ‖fullDiscrepancy (Fbox b) q r‖ + 2 * ((U b).card : ℝ) / (q.totient : ℝ) := by
    let V := (U b).image (fun p => ∏ i, p i)
    let e : ℕ → ℂ := fun n =>
      ∑ p ∈ U b, if (∏ i, p i) = n then (if C p then 1 else 0) else 0
    let g : ℕ → ℝ := fun n =>
      ∑ p ∈ U b, if (∏ i, p i) = n then
        (if R (∏ i, p i) then 1 else 0) else 0
    have hE : E b = ∑ n ∈ V, Finsupp.single n (e n) :=
      hpush (U b) (fun p => if C p then 1 else 0)
    have hcast (n : ℕ) : (g n : ℂ) =
        ∑ p ∈ U b, if (∏ i, p i) = n then
          (if R (∏ i, p i) then (1 : ℂ) else 0) else 0 := by
      simp only [g, Complex.ofReal_sum, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero]
    have hFbox : Fbox b = ∑ n ∈ V, Finsupp.single n (g n : ℂ) := by
      change (∑ p ∈ U b, Finsupp.single (∏ i, p i)
        (if R (∏ i, p i) then (1 : ℂ) else 0)) = _
      rw [hpush]
      apply Finset.sum_congr rfl
      intro n _hn
      rw [hcast]
    have hg : ∀ n ∈ V, 0 ≤ g n := by
      intro n _hn
      exact Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
    have heg : ∀ n ∈ V, ‖e n‖ ≤ g n := by
      intro n _hn
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro p hpU
      by_cases hp : (∏ i, p i) = n
      · by_cases hc : C p
        · have hr := hCR p (Finset.mem_filter.mp hpU).1 hc
          simp only [ite_eq_left hp, ite_eq_left hc, ite_eq_left hr, norm_one, le_refl]
        · simp only [ite_eq_left hp, ite_eq_right hc, norm_zero]
          split_ifs <;> norm_num
      · simp only [ite_eq_right hp, norm_zero, le_refl]
    have hmass : (∑ n ∈ V, g n) ≤ ((U b).card : ℝ) := by
      dsimp only [g]
      calc
        _ ≤ ∑ n ∈ V, ∑ p ∈ U b, if (∏ i, p i) = n then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro n hn
          apply Finset.sum_le_sum
          intro p hp
          split_ifs <;> norm_num
        _ = ((U b).card : ℝ) := by
          rw [Finset.sum_comm]
          calc
            _ = ∑ _p ∈ U b, (1 : ℝ) := by
              apply Finset.sum_congr rfl
              intro p hp
              exact Finset.sum_ite_eq_of_mem V (∏ i, p i) (fun _ => (1 : ℝ))
                (Finset.mem_image_of_mem _ hp)
            _ = _ := by simp
    have hbound := fullDiscrepancy_sample_le_positive_majorant V e g hg heg q r
    rw [← hE, ← hFbox] at hbound
    exact hbound.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmass zero_le_two) (Nat.cast_nonneg _)))
  have hdelta (q : ℕ) :
      fullDiscrepancy Fcut q (a q) =
        (∑ b ∈ I, fullDiscrepancy (Fbox b) q (a q)) +
          ∑ b ∈ D, fullDiscrepancy (E b) q (a q) := by
    let w : ℕ → ℂ := fun n =>
      (if n % q = a q % q then 1 else 0) -
        (if Nat.Coprime n q then 1 else 0) / (q.totient : ℂ)
    simpa only [Fcut, Fbox, E, fullDiscrepancy_indexed_sample, ite_mul, one_mul, zero_mul]
      using hsplit' w
  have hpoint (q : ℕ) :
      ‖fullDiscrepancy Fcut q (a q)‖ ≤
        (∑ b ∈ A, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
          2 * (∑ b ∈ D, ((U b).card : ℝ)) / (q.totient : ℝ) := by
    calc
      _ = ‖(∑ b ∈ I, fullDiscrepancy (Fbox b) q (a q)) +
          ∑ b ∈ D, fullDiscrepancy (E b) q (a q)‖ := by rw [hdelta]
      _ ≤ (∑ b ∈ I, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
          ∑ b ∈ D, ‖fullDiscrepancy (E b) q (a q)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
      _ ≤ (∑ b ∈ I, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
          ∑ b ∈ D, (‖fullDiscrepancy (Fbox b) q (a q)‖ +
            2 * ((U b).card : ℝ) / (q.totient : ℝ)) :=
        (add_le_add) (le_refl _) (Finset.sum_le_sum fun b _hb => hboundary b q (a q))
      _ = _ := by
        rw [Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_union hdisjoint, hunion]
        congr 1
        rw [← Finset.sum_div, ← Finset.mul_sum]
  calc
    _ ≤ ∑ q ∈ Q,
        ((∑ b ∈ A, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
          2 * (∑ b ∈ D, ((U b).card : ℝ)) / (q.totient : ℝ)) :=
      Finset.sum_le_sum fun q _hq => hpoint q
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      simp only [div_eq_mul_inv, one_mul, Finset.mul_sum]

end

section
open scoped ContDiff

open Classical in
theorem finite_five_prime_box_discrepancy_cover
    (P : Finset ℕ) (bin : ℕ → ℕ) (C : (Fin 5 → ℕ) → Prop)
    (Q : Finset ℕ) (a : ℕ → ℕ) :
    let T := Fintype.piFinset (fun _ : Fin 5 => P)
    let label (p : Fin 5 → ℕ) : Fin 5 → ℕ := fun i => bin (p i)
    let B := T.image label
    let U (b : Fin 5 → ℕ) := T.filter (fun p => label p = b)
    let A := B.filter (fun b => ∃ p ∈ U b, C p)
    let D := A.filter (fun b => ¬∀ p ∈ U b, C p)
    let Fcut : ℕ →₀ ℂ :=
      ∑ p ∈ T, Finsupp.single (∏ i, p i) (if C p then 1 else 0)
    let Fbox (b : Fin 5 → ℕ) : ℕ →₀ ℂ :=
      ∑ p ∈ U b, Finsupp.single (∏ i, p i) 1
    (∑ q ∈ Q, ‖fullDiscrepancy Fcut q (a q)‖) ≤
      (∑ b ∈ A, ∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
        2 * (∑ b ∈ D, ((U b).card : ℝ)) * ∑ q ∈ Q, 1 / (q.totient : ℝ) :=
  finite_small_prime_box_discrepancy_cover (arity := 4) P bin C Q a

end

open Classical in
theorem exceptionalPrimeDefect_ordinary_bv_log_saving
    (θ : ℝ) (hθ0 : 0 < θ) (hθ : θ < 1 / 2) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ j : Fin 2,
      ∀ a : ℕ → ℕ,
      (∀ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, Nat.Coprime (a q) q) →
        (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
          ‖fullDiscrepancy
            (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
              Finsupp.single n (exceptionalPrimeDefect x j n : ℂ)) q (a q)‖) ≤
            K * x / (Real.log x) ^ A := by
  intro A hA
  let D : ℝ := A + 20
  let E : ℝ := 5 * (D + 1)
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨Kb, Xb, hKb, hXb, hbox⟩ :=
    five_prime_closed_box_bv_power_cutoff θ hθ (A + E) (by linarith)
  obtain ⟨Xt, hXt⟩ := Filter.eventually_atTop.mp
    exceptionalPrimeDefect_closed_finsupp_eq_monomial_tuples
  have hsmall :=
    (isLittleO_log_rpow_rpow_atTop (A + 18)
      (by norm_num : (0 : ℝ) < 9519 / 50000)).eventuallyLE
  obtain ⟨Xs, hXs⟩ := Filter.eventually_atTop.mp hsmall
  let C0 : ℝ := 2 + Real.log 64
  let K : ℝ := (6 : ℝ) ^ 5 * Kb + 8 * (17 * 64) * (1023 + 1) * C0 ^ 16
  have hC0 : 0 < C0 := by
    have hlog64 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 64)
    dsimp [C0]
    linarith
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, max Xb (max Xt Xs), hK, ?_, ?_⟩
  · have h1 : 1 < Real.exp 100 := Real.one_lt_exp_iff.mpr (by norm_num)
    exact h1.trans_le (hXb.trans (le_max_left _ _))
  intro x hx j a ha
  have hxb : Xb ≤ x := (le_max_left _ _).trans hx
  have hxt : Xt ≤ x := (le_max_left Xt Xs).trans ((le_max_right _ _).trans hx)
  have hxs : Xs ≤ x := (le_max_right Xt Xs).trans ((le_max_right _ _).trans hx)
  have hx100 : Real.exp 100 ≤ x := hXb.trans hxb
  have hx0 : 0 < x := (Real.exp_pos 100).trans_le hx100
  have hx2 : 2 ≤ x := by
    have := Real.add_one_le_exp (100 : ℝ)
    linarith
  have hx1 : 1 ≤ x := by linarith
  have hxexp : Real.exp 1 ≤ x :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 100)).trans hx100
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxexp
  have hlog0 : 0 < Real.log x := zero_lt_one.trans_le hlog1
  let l : ℝ := Real.log x
  let h : ℝ := l ^ (-D)
  let P : Finset ℕ :=
    (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
      ⌊x ^ ((6 : ℝ) / 25)⌋₊).filter Nat.Prime
  let T := Fintype.piFinset (fun _ : Fin 5 => P)
  let bin (p : ℕ) := ⌊Real.logb (1 + h) (p : ℝ)⌋₊
  let label (p : Fin 5 → ℕ) : Fin 5 → ℕ := fun i => bin (p i)
  let B := T.image label
  let U (b : Fin 5 → ℕ) := T.filter (fun p => label p = b)
  let C (p : Fin 5 → ℕ) : Prop := ∀ d ∈ minorantMonomialCuts x j,
    if d.lower then
      if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
    else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold
  have hCdef : C = fun p : Fin 5 → ℕ => ∀ d ∈ minorantMonomialCuts x j,
      if d.lower then
        if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
      else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold := rfl
  clear_value C
  let V := B.filter (fun b => ∃ p ∈ U b, C p)
  let W := V.filter (fun b => ¬∀ p ∈ U b, C p)
  let Q := Finset.Icc 1 ⌊x ^ θ⌋₊
  let Fbox (b : Fin 5 → ℕ) : ℕ →₀ ℂ :=
    ∑ p ∈ U b, Finsupp.single (∏ i, p i) 1
  have hmesh := geometric_log_mesh_spec D x hD hxexp
  have hh : 0 < h := hmesh.1
  have hh1 : h ≤ 1 := hmesh.2.1
  have hcardB : (B.card : ℝ) ≤ (6 : ℝ) ^ 5 * l ^ E :=
    compact_prime_geometric_box_card_polylog D x hD hxexp
  have hcardV : (V.card : ℝ) ≤ (6 : ℝ) ^ 5 * l ^ E :=
    (Nat.cast_le.mpr (Finset.card_filter_le B _)).trans hcardB
  have hBbound (b : Fin 5 → ℕ) (hb : b ∈ V) :
      (∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q (a q)‖) ≤ Kb * x / l ^ (A + E) := by
    obtain ⟨p, hp, hCp⟩ := (Finset.mem_filter.mp hb).2
    have hpT := (Finset.mem_filter.mp hp).1
    have hlabel := (Finset.mem_filter.mp hp).2
    have hp0 (i : Fin 5) : 0 < p i :=
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hpT i)).2.pos
    rw [hCdef] at hCp
    have hprod := ((literal_minorant_monomial_cuts_iff x
      (lt_of_lt_of_le (by norm_num) hx2) j p hp0).mpr hCp).1
    let Lb (i : Fin 5) : ℝ := max (x ^ ((9519 : ℝ) / 50000)) ((1 + h) ^ b i)
    let Rb (i : Fin 5) : ℝ := min (x ^ ((6 : ℝ) / 25))
      ((⌈(1 + h) ^ (b i + 1)⌉₊ - 1 : ℕ) : ℝ)
    have hscales := compact_prime_geometric_active_scales x h hx2 hh hh1 b p
      (Fintype.mem_piFinset.mp hpT) (fun i => congrFun hlabel i) hprod
    have hU : U b = Fintype.piFinset (fun i : Fin 5 =>
        (Finset.Icc ⌈Lb i⌉₊ ⌊Rb i⌋₊).filter Nat.Prime) := by
      have hboxes := (finite_five_prime_box_cut_decomposition P bin C).1 b
      change U b = Fintype.piFinset (fun i : Fin 5 => P.filter (fun p => bin p = b i)) at hboxes
      rw [hboxes]
      congr 1
      funext i
      exact compact_prime_geometric_bin_eq_closed_interval x h hx0 hh (b i)
    have hb' := hbox x hxb Lb Rb hscales.1 hscales.2.1 hscales.2.2 Q
      (by intro q hq; exact hq) a ha
    simpa only [Fbox, hU, l] using hb'
  have hinterior :
      (∑ b ∈ V, ∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q (a q)‖) ≤
        (6 : ℝ) ^ 5 * Kb * x / l ^ A := by
    calc
      _ ≤ ∑ b ∈ V, Kb * x / l ^ (A + E) := Finset.sum_le_sum hBbound
      _ = (V.card : ℝ) * (Kb * x / l ^ (A + E)) := by simp
      _ ≤ ((6 : ℝ) ^ 5 * l ^ E) * (Kb * x / l ^ (A + E)) :=
        mul_le_mul_of_nonneg_right hcardV (by positivity)
      _ = _ := by
        dsimp only [l]
        rw [Real.rpow_add hlog0]
        field_simp [(Real.rpow_pos_of_pos hlog0 A).ne',
          (Real.rpow_pos_of_pos hlog0 E).ne']
  have hW : W = B.filter
      (fun b => (∃ p ∈ U b, C p) ∧ ¬∀ p ∈ U b, C p) := by
    ext b
    simp only [W, V, Finset.mem_filter, and_assoc]
  have hmass : (∑ b ∈ W, ((U b).card : ℝ)) ≤
      17 * 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by
    rw [hW]
    simpa only [hCdef] using
      literal_minorant_mixed_geometric_box_card x h hx2 hh hh1 j
  have hφsum : (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤ 4 * l ^ 2 := by
    have hq1 : 1 ≤ ⌊x ^ θ⌋₊ :=
      Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hx1 hθ0.le)
    have hqx : (⌊x ^ θ⌋₊ : ℝ) ≤ x :=
      (Nat.floor_le (Real.rpow_nonneg hx0.le θ)).trans
        (Real.rpow_le_self_of_one_le hx1 (by linarith))
    have hlogQ : Real.log (⌊x ^ θ⌋₊ : ℝ) ≤ l :=
      Real.log_le_log (by exact_mod_cast zero_lt_one.trans_le hq1) hqx
    have hharm := harmonic_le_one_add_log ⌊x ^ θ⌋₊
    have hmoment : (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤
        (harmonic ⌊x ^ θ⌋₊ : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ q ∈ Q, (q.divisors.card : ℝ) / (q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
          have hh := div_totient_le_card_divisors q
          calc
            1 / (q.totient : ℝ) = ((q : ℝ) / (q.totient : ℝ)) / q := by
              field_simp [hq0.ne']
            _ ≤ _ := div_le_div_of_nonneg_right hh hq0.le
        _ ≤ ∑ q ∈ Q,
            (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) q : ℝ) / (q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
          have hh := card_divisors_pow_le_zeta_pow 1 q
            (Finset.mem_Icc.mp hq).1
          norm_num only [pow_one, pow_one] at hh
          exact_mod_cast hh
        _ ≤ _ := sum_zeta_pow_div_le_harmonic_pow 2 _
    have hH : (harmonic ⌊x ^ θ⌋₊ : ℝ) ≤ 2 * l := by
      have := hharm.trans (add_le_add (le_refl 1) hlogQ)
      dsimp only [l] at *
      linarith
    exact hmoment.trans ((pow_le_pow_left₀ (by unfold harmonic; positivity) hH 2).trans_eq
      (by ring))
  have hsmallx : l ^ (A + 18) ≤ x ^ ((9519 : ℝ) / 50000) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), l] using hXs x hxs
  have hboundary :
      2 * (∑ b ∈ W, ((U b).card : ℝ)) * (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤
        (8 * (17 * 64) * (1023 + 1) * C0 ^ 16) * x / l ^ A := by
    exact minorant_boundary_log_arithmetic A x
      (∑ b ∈ W, ((U b).card : ℝ)) (∑ q ∈ Q, 1 / (q.totient : ℝ))
      hA hxexp (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => by positivity) hmass hφsum hsmallx
  have heq :
      (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        Finsupp.single n (exceptionalPrimeDefect x j n : ℂ)) =
        ∑ p ∈ T, Finsupp.single (∏ i, p i) (if C p then (1 : ℂ) else 0) :=
    by simpa only [hCdef] using hXt x hxt j
  have harith : (6 : ℝ) ^ 5 * Kb * x / l ^ A +
      (8 * (17 * 64) * (1023 + 1) * C0 ^ 16) * x / l ^ A = K * x / l ^ A := by
    dsimp only [K]
    ring
  clear_value P bin
  have hcover := finite_five_prime_box_discrepancy_cover P bin C Q a
  rw [heq]
  exact hcover.trans ((add_le_add hinterior hboundary).trans_eq harith)

open Classical in
theorem literal_minorant_closed_ordinary_bv_divisor_weight_log_saving
    (η : ℝ) (hη : 0 < η) (J : ℕ) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ a : ℕ → ℕ,
        (∀ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 - η)⌋₊, Nat.Coprime (a q) q) →
        let ρx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n
              (((if n.Prime then (1 : ℝ) else 0) -
                exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n : ℝ) : ℂ)
        (∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 - η)⌋₊,
          (q.divisors.card : ℝ) ^ J *
            ‖fullDiscrepancy ρx q (a q)‖) ≤
          K * x / (Real.log x) ^ A := by
  let θ : ℝ := 1 / 2 - η
  have hθ : θ < 1 / 2 := by dsimp [θ]; linarith
  by_cases hθ0 : 0 < θ
  · let Q (x : ℝ) (_a : ℕ → ℕ) := Finset.Icc 1 ⌊x ^ θ⌋₊
    let a' (_x : ℝ) (a : ℕ → ℕ) (q : ℕ) := if Nat.Coprime (a q) q then a q else 1
    have hprimitive (x : ℝ) (a : ℕ → ℕ) (q : ℕ) : Nat.Coprime (a' x a q) q := by
      dsimp only [a']
      split_ifs with h
      · exact h
      · simp
    let ρ : ℝ → ℕ →₀ ℂ := fun x =>
      ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        Finsupp.single n
          (((if n.Prime then (1 : ℝ) else 0) -
            exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n : ℝ) : ℂ)
    have hunweighted : ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
        ∀ x : ℝ, X ≤ x → ∀ a : ℕ → ℕ,
          (∑ q ∈ Q x a, ‖fullDiscrepancy (ρ x) q (a' x a q)‖) ≤
            K * x / (Real.log x) ^ A := by
      intro A hA
      obtain ⟨Kp, Xp, hKp, hXp, hp⟩ :=
        primeIndicator_dyadic_allModuli_bombieriVinogradov θ hθ0 hθ A hA
      obtain ⟨Kd, Xd, hKd, hXd, hd⟩ :=
        exceptionalPrimeDefect_ordinary_bv_log_saving θ hθ0 hθ A hA
      refine ⟨Kp + Kd + Kd, max Xp Xd, by positivity,
        hXd.trans_le (le_max_right _ _), ?_⟩
      intro x hx a
      let S := Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
      let P : ℕ →₀ ℂ := ∑ n ∈ S,
        Finsupp.single n (if n.Prime then 1 else 0)
      let D (j : Fin 2) : ℕ →₀ ℂ := ∑ n ∈ S,
        Finsupp.single n (exceptionalPrimeDefect x j n : ℂ)
      have hΔ (q b : ℕ) : fullDiscrepancy (ρ x) q b =
          fullDiscrepancy P q b - fullDiscrepancy (D 0) q b -
            fullDiscrepancy (D 1) q b := by
        simp only [ρ, P, D, fullDiscrepancy_sample, ← Finset.sum_sub_distrib, S]
        apply Finset.sum_congr rfl
        intro n _hn
        simp only [Complex.ofReal_sub, apply_ite Complex.ofReal,
          Complex.ofReal_zero, Complex.ofReal_one]
        split_ifs <;> ring
      have hnorm (q : ℕ) : ‖fullDiscrepancy (ρ x) q (a' x a q)‖ ≤
          ‖fullDiscrepancy P q (a' x a q)‖ +
            ‖fullDiscrepancy (D 0) q (a' x a q)‖ +
              ‖fullDiscrepancy (D 1) q (a' x a q)‖ := by
        rw [hΔ]
        exact (norm_sub_le _ _).trans
          (add_le_add (norm_sub_le _ _) (le_refl _))
      have hprime := hp x ((le_max_left _ _).trans hx) (Q x a)
        (by intro q hq; exact hq) (a' x a) (fun q _ => hprimitive x a q)
      have hzero := hd x ((le_max_right _ _).trans hx) 0 (a' x a)
        (fun q _ => hprimitive x a q)
      have hone := hd x ((le_max_right _ _).trans hx) 1 (a' x a)
        (fun q _ => hprimitive x a q)
      calc
        _ ≤ ∑ q ∈ Q x a,
            (‖fullDiscrepancy P q (a' x a q)‖ +
              ‖fullDiscrepancy (D 0) q (a' x a q)‖ +
                ‖fullDiscrepancy (D 1) q (a' x a q)‖) :=
          Finset.sum_le_sum fun q _ => hnorm q
        _ ≤ Kp * x / (Real.log x) ^ A + Kd * x / (Real.log x) ^ A +
              Kd * x / (Real.log x) ^ A := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          exact add_le_add (add_le_add hprime hzero) hone
        _ = _ := by ring
    have hweighted := literal_minorant_divisor_weight_log_saving_of_unweighted
      θ hθ0 (by linarith) Q a'
      (Filter.Eventually.of_forall fun x a q hq => hq)
      (Filter.Eventually.of_forall fun x a q _ => hprimitive x a q) J
      (by simpa only [ρ, Complex.ofReal_sub] using hunweighted)
    intro A hA
    obtain ⟨K, X, hK, hX, hw⟩ := hweighted A hA
    refine ⟨K, X, hK, hX, ?_⟩
    intro x hx a ha ρx
    have hh := hw x hx a
    change (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
      (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy ρx q (a q)‖) ≤ _
    refine (Finset.sum_congr rfl (fun q hq => ?_)).trans_le hh
    rw [show a' x a q = a q from ite_eq_left (ha q hq)]
    simp only [ρx, Complex.ofReal_sub]
  · intro A hA
    refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
    intro x hx a _ha ρx
    have hx1 : 1 ≤ x := by linarith
    have hpow : x ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (le_of_not_gt hθ0)
    have hfloor : ⌊x ^ θ⌋₊ ≤ 1 := by
      simpa only [Nat.floor_one] using Nat.floor_mono hpow
    have hzero : ∀ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
        (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy ρx q (a q)‖ = 0 := by
      intro q hq
      have hq1 : q = 1 := by have hmem := Finset.mem_Icc.mp hq; omega
      subst q
      simp [fullDiscrepancy, progressionMass, reducedMass, Nat.mod_one]
    change (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
      (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy ρx q (a q)‖) ≤ _
    rw [Finset.sum_eq_zero hzero]
    have hx0 : 0 ≤ x := by linarith
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    positivity

theorem minorantHB_original_boundary_pair_moduli_log_saving
    (J : ℕ) (saving : ℝ) (hsaving : 0 < saving) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ D : ℕ, D₀ ≤ D →
      ∀ N A B t : Fin 3 → ℝ,
        (∀ i, x ^ ((1 : ℝ) / 4) ≤ N i ∧ N i ≤ x ^ ((41 : ℝ) / 100)) →
        (∀ i, N i ≤ A i ∧ A i ≤ B i ∧ B i ≤ 2 * N i) →
        (∀ i, 0 ≤ t i ∧ t i ≤ 10) →
      ∀ c d k : Fin 3, ∀ e f : Bool,
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 ⌊x ^ ((53 : ℝ) / 100)⌋₊ →
      ∀ a : ℕ → ℕ, (∀ q ∈ S, Nat.Coprime (a q) q) →
      let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
      let U : ℝ := x ^ ((9 : ℝ) / 100)
      let H : Fin 3 → Bool → ℕ →₀ ℂ := fun i b =>
        if b then minorantHBUnmaskedFive (A i) (B i) U Θ (t i)
        else minorantHBClosedMangoldt (A i) (B i) (t i)
      let E : ℕ →₀ ℂ := H c true - H c false
      let P : ℕ →₀ ℂ :=
        ((MonoidAlgebra.ofCoeff (H d e) : MonoidAlgebra ℂ ℕ) *
          MonoidAlgebra.ofCoeff (H k f)).coeff
      let R : ℕ →₀ ℂ :=
        ((MonoidAlgebra.ofCoeff E : MonoidAlgebra ℂ ℕ) *
          MonoidAlgebra.ofCoeff P).coeff.filter
            (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
      (∑ q ∈ S, (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy R q (a q)‖) ≤
        K * x / (Real.log x) ^ saving := by
  classical
  obtain ⟨D₁, hD₁, K₀, X₀, hK₀, hX₀, hAP⟩ :=
    original_factor_short_interval_moduli_log_saving
      ((1 : ℝ) / 4) ((41 : ℝ) / 100) ((53 : ℝ) / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      9 19 3 J 8 saving (by norm_num) hsaving
  obtain ⟨X₁, hX₁, hmesh⟩ := minorantHB_original_mesh_carrier_widths D₁
  let L : ℝ := 31 * 1024 * 8
  have hL : 0 < L := by norm_num [L]
  refine ⟨D₁ + 2, by omega, 2 * K₀ * L, max X₀ X₁, by positivity,
    hX₀.trans (le_max_left _ _), ?_⟩
  intro x hx D hD N A B t hN hAB ht c d k e f S hS a ha Θ U H E P R
  have hx₀ : X₀ ≤ x := (le_max_left _ _).trans hx
  have hx₁ : X₁ ≤ x := (le_max_right _ _).trans hx
  have hxExp : Real.exp 1 ≤ x := hX₀.trans hx₀
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxExp
  have hxone : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hxExp
  have hlogone : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxExp
  have hN1 (i : Fin 3) : 1 ≤ N i :=
    (Real.one_le_rpow hxone (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans (hN i).1
  have hNpos (i : Fin 3) : 0 < N i := zero_lt_one.trans_le (hN1 i)
  have hA1 (i : Fin 3) : 1 ≤ A i := (hN1 i).trans (hAB i).1
  have hBpos (i : Fin 3) : 0 < B i :=
    zero_lt_one.trans_le ((hA1 i).trans (hAB i).2.1)
  have hm (i : Fin 3) := hmesh x hx₁ D hD (N i) (hN i).1 (hN i).2
    (A i) (B i) (hAB i).1 (hAB i).2.1 (hAB i).2.2
  change ∀ i : Fin 3,
    1 < Θ ∧ Θ ≤ 2 ∧ Θ ^ 60 ≤ 2 ∧ B i ≤ U ^ 5 ∧
      (1 ≤ ⌈A i / Θ ^ 60⌉₊ ∧ ⌈A i / Θ ^ 60⌉₊ ≤ ⌊A i⌋₊ + 1 ∧
        ⌊A i⌋₊ + 1 ≤ ⌈8 * N i⌉₊ + 1 ∧
        ((⌊A i⌋₊ + 1 - ⌈A i / Θ ^ 60⌉₊ : ℕ) : ℝ) ≤
          N i / (Real.log x) ^ D₁) ∧
      (1 ≤ ⌈B i⌉₊ ∧ ⌈B i⌉₊ ≤ ⌊B i * Θ ^ 60⌋₊ + 1 ∧
        ⌊B i * Θ ^ 60⌋₊ + 1 ≤ ⌈8 * N i⌉₊ + 1 ∧
        ((⌊B i * Θ ^ 60⌋₊ + 1 - ⌈B i⌉₊ : ℕ) : ℝ) ≤
          N i / (Real.log x) ^ D₁) at hm
  have hΘ : 1 < Θ := (hm c).1
  have hΘpos : 0 < Θ := zero_lt_one.trans hΘ
  have hΘtwo : Θ ≤ 2 := (hm c).2.1
  have hpow : Θ ^ 20 ≤ Θ ^ 60 := pow_le_pow_right₀ hΘ.le (by decide)
  have h60pos : 0 < Θ ^ 60 := by positivity
  have hApos : 0 < A c := zero_lt_one.trans_le (hA1 c)
  have hAlow : A c / Θ ^ 60 ≤ A c / Θ ^ 20 :=
    div_le_div_of_nonneg_left hApos.le (pow_pos hΘpos _) hpow
  have hQuarter : N c / 4 ≤ A c / Θ ^ 60 := by
    have hmul : N c / 4 * Θ ^ 60 ≤ A c := by
      have hh := mul_le_mul_of_nonneg_left (hm c).2.2.1
        (div_nonneg (hNpos c).le (by norm_num : (0 : ℝ) ≤ 4))
      have h2 : N c / 4 * 2 ≤ A c := by
        linarith only [(hAB c).1, hA1 c]
      exact hh.trans h2
    calc
      N c / 4 = N c / 4 * Θ ^ 60 / Θ ^ 60 := by
        rw [mul_div_cancel_right₀ _ h60pos.ne']
      _ ≤ A c / Θ ^ 60 := div_le_div_of_nonneg_right hmul h60pos.le
  have hboundary := minorantHB_five_boundary (A c) (B c) U Θ (t c)
    (hA1 c) (hAB c).2.1 (Real.rpow_nonneg hxpos.le _) (hm c).2.2.2.1
    hΘ hΘtwo (ht c).1 (ht c).2
  change (∀ n ∈ E.support,
    (A c / Θ ^ 20 ≤ (n : ℝ) ∧ (n : ℝ) < A c) ∨
      (B c < (n : ℝ) ∧ (n : ℝ) ≤ B c * Θ ^ 20)) ∧
    ∀ n : ℕ, ‖E n‖ ≤ 31 * (n.divisors.card : ℝ) ^ 9 * Real.log (n : ℝ)
    at hboundary
  have hcofactor := minorantHB_two_original_cofactor_norm_le A B t U Θ hA1
    (fun i => (hAB i).2.1) (Real.rpow_nonneg hxpos.le _)
    (fun i => (hm i).2.2.2.1) hΘ hΘtwo (fun i => (ht i).1)
    (fun i => (ht i).2) d k e f
  change (∀ m : ℕ, ‖P m‖ ≤
    1024 * (m.divisors.card : ℝ) ^ 19 * (Real.log (m : ℝ)) ^ 2) ∧ P 0 = 0
    at hcofactor
  let E₀ : ℕ →₀ ℂ := E.filter (fun n : ℕ => (n : ℝ) < A c)
  let E₁ : ℕ →₀ ℂ := E.filter (fun n : ℕ => B c < (n : ℝ))
  have hsplit : E = E₀ + E₁ := by
    ext n
    by_cases hlo : (n : ℝ) < A c
    · have hhi : ¬B c < (n : ℝ) := by linarith [(hAB c).2.1]
      simp only [E₀, E₁, Finsupp.add_apply, Finsupp.filter_apply,
        ite_eq_left hlo, ite_eq_right hhi, add_zero]
    · by_cases hhi : B c < (n : ℝ)
      · simp only [E₀, E₁, Finsupp.add_apply, Finsupp.filter_apply,
          ite_eq_right hlo, ite_eq_left hhi, zero_add]
      · have hn : E n = 0 := by
          by_contra hn
          rcases hboundary.1 n (Finsupp.mem_support_iff.mpr hn) with hn | hn
          · exact hlo hn.2
          · exact hhi hn.1
        simp only [E₀, E₁, Finsupp.add_apply, Finsupp.filter_apply,
          ite_eq_right hlo, ite_eq_right hhi, hn, add_zero]
  have hsupp₀ (n : ℕ) (hn : n ∈ E₀.support) :
      n ∈ Finset.Ico ⌈A c / Θ ^ 60⌉₊ (⌊A c⌋₊ + 1) ∧ N c / 4 ≤ (n : ℝ) := by
    change n ∈ E.support.filter (fun n : ℕ => (n : ℝ) < A c) at hn
    obtain ⟨hnE, hnA⟩ := Finset.mem_filter.mp hn
    have hnlo : A c / Θ ^ 20 ≤ (n : ℝ) := by
      rcases hboundary.1 n hnE with h | h
      · exact h.1
      · linarith [(hAB c).2.1]
    have hn60 := hAlow.trans hnlo
    refine ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hn60, ?_⟩, hQuarter.trans hn60⟩
    exact Nat.lt_succ_of_le ((Nat.le_floor_iff hApos.le).mpr hnA.le)
  have hsupp₁ (n : ℕ) (hn : n ∈ E₁.support) :
      n ∈ Finset.Ico ⌈B c⌉₊ (⌊B c * Θ ^ 60⌋₊ + 1) ∧ N c / 4 ≤ (n : ℝ) := by
    change n ∈ E.support.filter (fun n : ℕ => B c < (n : ℝ)) at hn
    obtain ⟨hnE, hnB⟩ := Finset.mem_filter.mp hn
    have hnhi : (n : ℝ) ≤ B c * Θ ^ 20 := by
      rcases hboundary.1 n hnE with h | h
      · linarith [(hAB c).2.1]
      · exact h.2
    have hn60 := hnhi.trans (mul_le_mul_of_nonneg_left hpow (hBpos c).le)
    refine ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hnB.le, ?_⟩, ?_⟩
    · exact Nat.lt_succ_of_le ((Nat.le_floor_iff
        (mul_nonneg (hBpos c).le h60pos.le)).mpr hn60)
    · linarith [(hAB c).1, (hAB c).2.1, (hNpos c)]
  have hpart (T : ℕ → Prop) (lo hi : ℕ) (hlo : 1 ≤ lo) (hlohi : lo ≤ hi)
      (hhi : hi ≤ ⌈8 * N c⌉₊ + 1)
      (hwidth : ((hi - lo : ℕ) : ℝ) ≤ N c / (Real.log x) ^ D₁)
      (hsupp : ∀ n ∈ (E.filter T).support,
        n ∈ Finset.Ico lo hi ∧ N c / 4 ≤ (n : ℝ)) :
      (∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
        ‖fullDiscrepancy
          (((MonoidAlgebra.ofCoeff (E.filter T) : MonoidAlgebra ℂ ℕ) *
            MonoidAlgebra.ofCoeff P).coeff.filter
              (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)) q (a q)‖) ≤
        K₀ * L * x / (Real.log x) ^ saving := by
    rw [minorantHB_boundary_filtered_pair_rectangle (E.filter T) P x (N c)
      hxpos (hNpos c) (Finset.Ico lo hi) hsupp]
    apply hAP x hx₀ L hL.le (N c) (hN c).1 (hN c).2
      lo hi hlo hlohi hhi hwidth S hS a ha
    intro n hn m hm'
    exact hbBoundary_masked_pair_norm E P x hxpos hlogone hboundary.2 hcofactor.1
      T n m (hlo.trans (Finset.mem_Ico.mp hn).1) (Finset.mem_Icc.mp hm').1
  let R₀ : ℕ →₀ ℂ :=
    ((MonoidAlgebra.ofCoeff E₀ : MonoidAlgebra ℂ ℕ) *
      MonoidAlgebra.ofCoeff P).coeff.filter
        (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
  let R₁ : ℕ →₀ ℂ :=
    ((MonoidAlgebra.ofCoeff E₁ : MonoidAlgebra ℂ ℕ) *
      MonoidAlgebra.ofCoeff P).coeff.filter
        (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
  have hR : R = R₀ + R₁ := by
    change ((MonoidAlgebra.ofCoeff E : MonoidAlgebra ℂ ℕ) *
      MonoidAlgebra.ofCoeff P).coeff.filter _ = _
    rw [hsplit, MonoidAlgebra.ofCoeff_add, add_mul, MonoidAlgebra.coeff_add,
      Finsupp.filter_add]
  have hlo := (hm c).2.2.2.2.1
  have hhi := (hm c).2.2.2.2.2
  have hR₀ := hpart (fun n : ℕ => (n : ℝ) < A c)
    ⌈A c / Θ ^ 60⌉₊ (⌊A c⌋₊ + 1) hlo.1 hlo.2.1 hlo.2.2.1 hlo.2.2.2 hsupp₀
  have hR₁ := hpart (fun n : ℕ => B c < (n : ℝ))
    ⌈B c⌉₊ (⌊B c * Θ ^ 60⌋₊ + 1) hhi.1 hhi.2.1 hhi.2.2.1 hhi.2.2.2 hsupp₁
  rw [hR]
  calc
    _ ≤ (∑ q ∈ S, (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy R₀ q (a q)‖) +
        ∑ q ∈ S, (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy R₁ q (a q)‖ :=
      hbBoundary_weighted_discrepancy_add_le R₀ R₁ S a J
    _ ≤ K₀ * L * x / (Real.log x) ^ saving +
        K₀ * L * x / (Real.log x) ^ saving := add_le_add hR₀ hR₁
    _ = _ := by ring

open Classical in
theorem minorantHB_three_original_boundary_telescope
    (A B t : Fin 3 → ℝ) (U Θ : ℝ) (R : ℕ → Prop) [DecidablePred R] :
    (((∏ c : Fin 3, (MonoidAlgebra.ofCoeff
        (minorantHBUnmaskedFive (A c) (B c) U Θ (t c)) : MonoidAlgebra ℂ ℕ)).coeff -
      (∏ c : Fin 3, (MonoidAlgebra.ofCoeff
        (minorantHBClosedMangoldt (A c) (B c) (t c)) : MonoidAlgebra ℂ ℕ)).coeff).filter R) =
    ((MonoidAlgebra.ofCoeff (minorantHBUnmaskedFive (A 0) (B 0) U Θ (t 0) -
        minorantHBClosedMangoldt (A 0) (B 0) (t 0)) *
      (MonoidAlgebra.ofCoeff (minorantHBUnmaskedFive (A 1) (B 1) U Θ (t 1)) *
        MonoidAlgebra.ofCoeff (minorantHBUnmaskedFive (A 2) (B 2) U Θ (t 2))) :
        MonoidAlgebra ℂ ℕ).coeff.filter R) +
    ((MonoidAlgebra.ofCoeff (minorantHBUnmaskedFive (A 1) (B 1) U Θ (t 1) -
        minorantHBClosedMangoldt (A 1) (B 1) (t 1)) *
      (MonoidAlgebra.ofCoeff (minorantHBClosedMangoldt (A 0) (B 0) (t 0)) *
        MonoidAlgebra.ofCoeff (minorantHBUnmaskedFive (A 2) (B 2) U Θ (t 2))) :
        MonoidAlgebra ℂ ℕ).coeff.filter R) +
    ((MonoidAlgebra.ofCoeff (minorantHBUnmaskedFive (A 2) (B 2) U Θ (t 2) -
        minorantHBClosedMangoldt (A 2) (B 2) (t 2)) *
      (MonoidAlgebra.ofCoeff (minorantHBClosedMangoldt (A 0) (B 0) (t 0)) *
        MonoidAlgebra.ofCoeff (minorantHBClosedMangoldt (A 1) (B 1) (t 1))) :
        MonoidAlgebra ℂ ℕ).coeff.filter R) := by
  rw [← Finsupp.filter_add, ← Finsupp.filter_add,
    ← MonoidAlgebra.coeff_add, ← MonoidAlgebra.coeff_add, ← MonoidAlgebra.coeff_sub]
  apply congrArg (fun p : MonoidAlgebra ℂ ℕ => p.coeff.filter R)
  simp only [Fin.prod_univ_three, MonoidAlgebra.ofCoeff_sub, MonoidAlgebra.ofCoeff_coeff]
  ring

open Classical in
theorem minorantHB_three_original_boundary_moduli_log_saving
    (J : ℕ) (saving : ℝ) (hSaving : 0 < saving) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ D : ℕ, D₀ ≤ D →
      ∀ N A B t : Fin 3 → ℝ,
        (∀ c, x ^ ((1 : ℝ) / 4) ≤ N c ∧ N c ≤ x ^ ((41 : ℝ) / 100)) →
        (∀ c, N c ≤ A c ∧ A c ≤ B c ∧ B c ≤ 2 * N c) →
        (∀ c, 0 ≤ t c ∧ t c ≤ 10) →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 ⌊x ^ ((53 : ℝ) / 100)⌋₊ →
      ∀ a : ℕ → ℕ, (∀ q ∈ S, Nat.Coprime (a q) q) →
        let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
        let U : ℝ := x ^ ((9 : ℝ) / 100)
        let R : ℕ →₀ ℂ :=
          ((∏ c : Fin 3, (MonoidAlgebra.ofCoeff
              (minorantHBUnmaskedFive (A c) (B c) U Θ (t c)) : MonoidAlgebra ℂ ℕ)).coeff -
            (∏ c : Fin 3, (MonoidAlgebra.ofCoeff
              (minorantHBClosedMangoldt (A c) (B c) (t c)) : MonoidAlgebra ℂ ℕ)).coeff).filter
                (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
        (∑ q ∈ S, (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy R q (a q)‖) ≤
          K * x / (Real.log x) ^ saving := by
  obtain ⟨D₀, hD₀, K, X, hK, hX, hpair⟩ :=
    minorantHB_original_boundary_pair_moduli_log_saving J saving hSaving
  refine ⟨D₀, hD₀, 3 * K, X, by positivity, hX, ?_⟩
  intro x hx D hD N A B t hN hAB ht S hS a ha Θ U R
  let H (c : Fin 3) (b : Bool) : ℕ →₀ ℂ :=
    if b then minorantHBUnmaskedFive (A c) (B c) U Θ (t c)
    else minorantHBClosedMangoldt (A c) (B c) (t c)
  let T (c d k : Fin 3) (e f : Bool) : ℕ →₀ ℂ :=
    ((MonoidAlgebra.ofCoeff (minorantHBUnmaskedFive (A c) (B c) U Θ (t c) -
        minorantHBClosedMangoldt (A c) (B c) (t c)) *
      MonoidAlgebra.ofCoeff ((MonoidAlgebra.ofCoeff (H d e) *
        MonoidAlgebra.ofCoeff (H k f) : MonoidAlgebra ℂ ℕ).coeff) :
          MonoidAlgebra ℂ ℕ).coeff).filter
            (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
  have hb (c d k : Fin 3) (e f : Bool) :
      (∑ q ∈ S, (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy (T c d k e f) q (a q)‖) ≤
        K * x / (Real.log x) ^ saving :=
    hpair x hx D hD N A B t hN hAB ht c d k e f S hS a ha
  have hR : R = T 0 1 2 true true + T 1 0 2 false true + T 2 0 1 false false := by
    simpa only [R, T, H, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false,
      MonoidAlgebra.ofCoeff_coeff] using
      minorantHB_three_original_boundary_telescope A B t U Θ
        (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
  rw [hR]
  calc
    _ ≤ (∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
          ‖fullDiscrepancy (T 0 1 2 true true + T 1 0 2 false true) q (a q)‖) +
        ∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
          ‖fullDiscrepancy (T 2 0 1 false false) q (a q)‖ :=
      hbBoundary_weighted_discrepancy_add_le _ _ S a J
    _ ≤ ((∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
          ‖fullDiscrepancy (T 0 1 2 true true) q (a q)‖) +
        ∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
          ‖fullDiscrepancy (T 1 0 2 false true) q (a q)‖) +
        ∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
          ‖fullDiscrepancy (T 2 0 1 false false) q (a q)‖ :=
      (add_le_add) (hbBoundary_weighted_discrepancy_add_le _ _ S a J) le_rfl
    _ ≤ (K * x / (Real.log x) ^ saving + K * x / (Real.log x) ^ saving) +
        K * x / (Real.log x) ^ saving :=
      (add_le_add) (add_le_add (hb 0 1 2 true true) (hb 1 0 2 false true)) (hb 2 0 1 false false)
    _ = _ := by ring

theorem minorantHB_three_radial_error_moduli_log_saving (A₀ : ℝ) (hA₀ : 0 < A₀)
    (J : ℕ) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ D : ℕ, D₀ ≤ D →
      ∀ (A B t : Fin 3 → ℝ) (U : ℝ),
        (∀ c, 1 ≤ A c) → (∀ c, A c ≤ B c) →
        (∀ c, 0 ≤ t c) → (∀ c, t c ≤ 10) →
        let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
        let boxes (r : Fin 3 → Fin 5) :=
          Fintype.piFinset (fun c : Fin 3 =>
            minorantHBBoxes ((r c).val + 1) (A c) (B c) Θ)
        let β (r : Fin 3 → Fin 5)
            (ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ) : ℕ →₀ ℂ :=
          (∏ s : Σ c : Fin 3, Fin (2 * ((r c).val + 1)),
            minorantHBLocalizedSlot ((r s.1).val + 1) U Θ (t s.1) (ν s.1) s.2).coeff
        let P (r : Fin 3 → Fin 5)
            (ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ) : ℝ :=
          ∏ s : Σ c : Fin 3, Fin (2 * ((r c).val + 1)), Θ ^ ν s.1 s.2
        let selected (r : Fin 3 → Fin 5) :=
          (boxes r).filter (fun ν => x * Θ ^ 30 ≤ P r ν ∧ P r ν * Θ ^ 30 ≤ 2 * x)
        let c (r : Fin 3 → Fin 5) : ℂ :=
          ∏ j : Fin 3,
            (((-1 : ℝ) ^ (r j).val * ((5 : ℕ).choose ((r j).val + 1) : ℝ) : ℝ) : ℂ)
        let F : ℕ →₀ ℂ :=
          (∏ j : Fin 3,
            (MonoidAlgebra.ofCoeff (minorantHBUnmaskedFive (A j) (B j) U Θ (t j)) :
              MonoidAlgebra ℂ ℕ)).coeff
        let S : ℕ →₀ ℂ := ∑ r : Fin 3 → Fin 5, c r • ∑ ν ∈ selected r, β r ν
        let R : ℕ →₀ ℂ := F.filter (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) - S
        ∀ Q : Finset ℕ, Q ⊆ Finset.Icc 1 ⌊x ^ (53 / 100 : ℝ)⌋₊ →
        ∀ a : ℕ → ℕ, (∀ q ∈ Q, Nat.Coprime (a q) q) →
          (∑ q ∈ Q, (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy R q (a q)‖) ≤
            K * x / (Real.log x) ^ A₀ := by
  classical
  obtain ⟨D₁, hD₁, Kraw, X₁, hKraw, hX₁, hAP⟩ :=
    radial_short_interval_moduli_log_saving (53 / 100) (by norm_num) (by norm_num)
      29 40 J 2 A₀ (by norm_num) hA₀
  obtain ⟨X₂, hX₂, hwidth⟩ := minorantHB_radial_mesh_carrier_widths D₁
  let L : ℝ := (31 : ℝ) ^ 3 * (3 : ℝ) ^ 40
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨D₁ + 2, by omega, 2 * Kraw * L, max X₁ X₂,
    by positivity, hX₁.trans (le_max_left _ _), ?_⟩
  intro x hx D hD A B t U hA hAB ht htten Θ boxes β P selected c F S R Q hQ a ha
  have hx₁ : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx₂ : X₂ ≤ x := (le_max_right _ _).trans hx
  have hxExp : Real.exp 1 ≤ x := hX₁.trans hx₁
  have hxPos : 0 < x := (Real.exp_pos 1).trans_le hxExp
  have hlogOne : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxPos).mpr hxExp
  have hlogPos : 0 < Real.log x := zero_lt_one.trans_le hlogOne
  obtain ⟨hΘ, hΘtwo, hΘsixty, hlo, hhi⟩ := hwidth x hx₂ D hD
  have hΘpos : 0 < Θ := zero_lt_one.trans hΘ
  have hfinite := minorantHB_three_radial_selection A B t U Θ x hA hAB hΘ hΘtwo ht htten
  extract_lets c' F' S' R' at hfinite
  have hR : R' = R := by
    dsimp only [R']
  rw [hR] at hfinite
  let I₀ : Finset ℕ := Finset.Ico ⌈x⌉₊ (⌊x * Θ ^ 60⌋₊ + 1)
  let I₁ : Finset ℕ := Finset.Ico ⌈2 * x / Θ ^ 60⌉₊ (⌊2 * x⌋₊ + 1)
  have hsupport (n : ℕ) (hn : n ∈ R.support) : n ∈ I₀ ∨ n ∈ I₁ := by
    rcases hfinite.1 n hn with h | h
    · exact Or.inl (Finset.mem_Ico.mpr
        ⟨Nat.ceil_le.mpr h.1, Nat.lt_succ_iff.mpr (Nat.le_floor h.2)⟩)
    · exact Or.inr (Finset.mem_Ico.mpr
        ⟨Nat.ceil_le.mpr h.1, Nat.lt_succ_iff.mpr (Nat.le_floor h.2)⟩)
  have hcarrier (n : ℕ) (hn : n ∈ I₀ ∨ n ∈ I₁) :
      1 ≤ n ∧ (n : ℝ) ≤ 2 * x := by
    rcases hn with hn | hn
    · have hm := Finset.mem_Ico.mp hn
      refine ⟨hlo.1.trans hm.1, ?_⟩
      calc
        (n : ℝ) ≤ ⌊x * Θ ^ 60⌋₊ := by exact_mod_cast Nat.le_of_lt_succ hm.2
        _ ≤ x * Θ ^ 60 := Nat.floor_le (by positivity)
        _ ≤ 2 * x := by nlinarith only [hΘsixty, hxPos]
    · have hm := Finset.mem_Ico.mp hn
      refine ⟨hhi.1.trans hm.1, ?_⟩
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hm.2)).trans (Nat.floor_le (by positivity))
  have hcoeff (n : ℕ) (hn : n ∈ I₀ ∨ n ∈ I₁) :
      ‖R n‖ ≤ L * (n.divisors.card : ℝ) ^ 29 * (Real.log x) ^ 40 := by
    have hc := hcarrier n hn
    have hnPos : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hc.1)
    have hlogN := Real.log_le_log hnPos hc.2
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxPos.ne'] at hlogN
    have hlogTwo : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    have hlogBound : 1 + Real.log (n : ℝ) ≤ 3 * Real.log x := by
      linarith only [hlogN, hlogTwo, hlogOne]
    calc
      _ ≤ (31 : ℝ) ^ 3 * (n.divisors.card : ℝ) ^ 29 *
          (1 + Real.log (n : ℝ)) ^ 40 := hfinite.2 n
      _ ≤ (31 : ℝ) ^ 3 * (n.divisors.card : ℝ) ^ 29 *
          (3 * Real.log x) ^ 40 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀
            (add_nonneg zero_le_one (Real.log_natCast_nonneg n)) hlogBound 40) (by positivity)
      _ = _ := by dsimp only [L]; rw [mul_pow]; ring
  let R₀ : ℕ →₀ ℂ := ∑ n ∈ I₀, Finsupp.single n (R n)
  let R₁ : ℕ →₀ ℂ :=
    ∑ n ∈ I₁, Finsupp.single n (if n ∈ I₀ then (0 : ℂ) else R n)
  have hsplit : R = R₀ + R₁ := by
    ext n
    simp only [R₀, R₁, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hn₀ : n ∈ I₀
    · simp only [ite_eq_left hn₀, ite_self, add_zero]
    · by_cases hn₁ : n ∈ I₁
      · simp only [ite_eq_right hn₀, ite_eq_left hn₁, zero_add]
      · have hz : R n = 0 := Finsupp.notMem_support_iff.mp (fun hn =>
          (hsupport n hn).elim hn₀ hn₁)
        simp only [ite_eq_right hn₀, ite_eq_right hn₁, hz, add_zero]
  have h₀ :
      (∑ q ∈ Q, (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy R₀ q (a q)‖) ≤
        Kraw * L * x / (Real.log x) ^ A₀ :=
    hAP x hx₁ L hL.le ⌈x⌉₊ (⌊x * Θ ^ 60⌋₊ + 1)
      hlo.1 hlo.2.1 hlo.2.2.1 hlo.2.2.2 Q hQ a ha R
        (fun n hn => hcoeff n (Or.inl hn))
  have h₁ :
      (∑ q ∈ Q, (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy R₁ q (a q)‖) ≤
        Kraw * L * x / (Real.log x) ^ A₀ := by
    apply hAP x hx₁ L hL.le ⌈2 * x / Θ ^ 60⌉₊ (⌊2 * x⌋₊ + 1)
      hhi.1 hhi.2.1 hhi.2.2.1 hhi.2.2.2 Q hQ a ha
        (fun n => if n ∈ I₀ then 0 else R n)
    intro n hn
    by_cases hn₀ : n ∈ I₀
    · simp only [ite_eq_left hn₀, norm_zero]
      exact mul_nonneg (mul_nonneg hL.le (pow_nonneg (Nat.cast_nonneg _) 29))
        (pow_nonneg hlogPos.le 40)
    · simpa only [ite_eq_right hn₀] using hcoeff n (Or.inr hn)
  let kernel : ℕ → ℕ → ℂ := fun q n =>
    (if n % q = a q % q then 1 else 0) -
      (if Nat.Coprime n q then 1 else 0) / (q.totient : ℂ)
  have hfull (u : ℕ →₀ ℂ) (q : ℕ) :
      fullDiscrepancy u q (a q) = u.sum (fun n z => z * kernel q n) := by
    change fullDiscrepancy u q (a q) = ∑ n ∈ u.support, u n * kernel q n
    simp only [fullDiscrepancy, progressionMass, reducedMass, kernel,
      div_eq_mul_inv, mul_sub, mul_ite, ite_mul, one_mul, mul_one,
      zero_mul, mul_zero, Finset.sum_sub_distrib, Finset.sum_mul]
  have hdelta (q : ℕ) :
      fullDiscrepancy R q (a q) = fullDiscrepancy R₀ q (a q) + fullDiscrepancy R₁ q (a q) := by
    rw [hsplit]
    simp only [hfull]
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  calc
    _ ≤ ∑ q ∈ Q, ((q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy R₀ q (a q)‖ +
        (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy R₁ q (a q)‖) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [hdelta, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
        (pow_nonneg (Nat.cast_nonneg _) J)
    _ ≤ Kraw * L * x / (Real.log x) ^ A₀ + Kraw * L * x / (Real.log x) ^ A₀ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add h₀ h₁
    _ = (2 * Kraw * L) * x / (Real.log x) ^ A₀ := by ring

open Classical in
theorem central_five_prime_boolean_cut_coherent_log_saving
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M : Finset MinorantMonomialCut, ∀ C : (Fin 5 → ℕ) → Prop,
      M.card ≤ 32 →
      (∀ d ∈ M, d.numerator.Nonempty ∧ Disjoint d.numerator d.denominator ∧
        d.numerator.card + d.denominator.card ≤ 5 ∧ 0 < d.threshold) →
      let P : Finset ℕ :=
        (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
          ⌊x ^ ((6 : ℝ) / 25)⌋₊).filter Nat.Prime
      let T := Fintype.piFinset (fun _ : Fin 5 => P)
      (∀ p ∈ T, ∀ q ∈ T,
        (∀ d ∈ M,
          (if d.lower then
            if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
          else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
          (if d.lower then
            if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
          else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
        (C p ↔ C q)) →
      (∀ p ∈ T, C p →
        (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
        ∃ S : Finset (Fin 5), (S.card = 2 ∨ S.card = 3) ∧
          x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
          ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000)) →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let F : ℕ →₀ ℂ :=
          ∑ p ∈ T, Finsupp.single (∏ i, p i) (if C p then 1 else 0)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness
              ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ j q))
        (∑ q ∈ Q, ‖fullDiscrepancy F q a‖) ≤ K * x / (Real.log x) ^ A := by
  intro A hA
  let τ : ℝ := σ - (1 / 2 - 40481 / 100000)
  have hτ : 0 < τ := sub_pos.mpr hσgap
  have hσ : 0 < σ := by linarith
  let θ : ℝ := 1 / 2 + 2 * sieveOmega
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by
    rcases hsource with ⟨_, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, hi, _, _⟩ <;>
      dsimp [θ] <;> nlinarith
  let D : ℝ := A + 20
  let E : ℝ := 5 * (D + 1)
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨Kb, Xb, hKb, hXb, hbox⟩ :=
    central_prime_box_typeII_coherent_log_saving hDeligne j 5 sieveOmega δ σ
      (9519 / 100000) 64 hω hδ hσ (by norm_num) (by norm_num) hsource
      (A + E) (by linarith)
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp
    (compact_prime_geometric_central_scales τ hτ)
  obtain ⟨Xs, hXs⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + 18)
      (by norm_num : (0 : ℝ) < 9519 / 50000)).eventuallyLE)
  let C0 : ℝ := 2 + Real.log 64
  let Cb : ℝ := 8 * (17 * 64) * (1023 + 1) * C0 ^ 16
  let K : ℝ := (6 : ℝ) ^ 5 * Kb + 32 * Cb
  have hC0 : 0 < C0 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 64)
    dsimp only [C0]
    linarith
  have hK : 0 < K := by dsimp only [K, Cb]; positivity
  refine ⟨K, max Xb (max Xc Xs), hK, hXb.trans (le_max_left _ _), ?_⟩
  intro x hx M C hMcard hM P T hboolean hsupport I hI a ha F Q
  have hxb : Xb ≤ x := (le_max_left _ _).trans hx
  have hxc : Xc ≤ x := (le_max_left Xc Xs).trans ((le_max_right _ _).trans hx)
  have hxs : Xs ≤ x := (le_max_right Xc Xs).trans ((le_max_right _ _).trans hx)
  have hx100 : Real.exp 100 ≤ x := hXb.trans hxb
  have hx0 : 0 < x := (Real.exp_pos 100).trans_le hx100
  have hx2 : 2 ≤ x := by
    have := Real.add_one_le_exp (100 : ℝ)
    linarith
  have hx1 : 1 ≤ x := by linarith
  have hxexp : Real.exp 1 ≤ x :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 100)).trans hx100
  have hlog100 : 100 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx100
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  let l : ℝ := Real.log x
  let h : ℝ := l ^ (-D)
  let bin (p : ℕ) := ⌊Real.logb (1 + h) (p : ℝ)⌋₊
  let label (p : Fin 5 → ℕ) : Fin 5 → ℕ := fun i => bin (p i)
  let B := T.image label
  let U (b : Fin 5 → ℕ) := T.filter (fun p => label p = b)
  let V := B.filter (fun b => ∃ p ∈ U b, C p)
  let W := V.filter (fun b => ¬∀ p ∈ U b, C p)
  let Fbox (b : Fin 5 → ℕ) : ℕ →₀ ℂ :=
    ∑ p ∈ U b, Finsupp.single (∏ i, p i) 1
  have hmesh := geometric_log_mesh_spec D x hD hxexp
  have hh : 0 < h := hmesh.1
  have hh1 : h ≤ 1 := hmesh.2.1
  have hhquarter : h ≤ 1 / 4 := by
    calc
      h ≤ l ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by dsimp only [D]; linarith)
      _ = 1 / l := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by dsimp only [l]; linarith)
  have hcardB : (B.card : ℝ) ≤ (6 : ℝ) ^ 5 * l ^ E :=
    compact_prime_geometric_box_card_polylog D x hD hxexp
  have hcardV : (V.card : ℝ) ≤ (6 : ℝ) ^ 5 * l ^ E :=
    (Nat.cast_le.mpr (Finset.card_filter_le B _)).trans hcardB
  have hBbound (b : Fin 5 → ℕ) (hb : b ∈ V) :
      (∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q a‖) ≤ Kb * x / l ^ (A + E) := by
    obtain ⟨p, hp, hCp⟩ := (Finset.mem_filter.mp hb).2
    have hpT := (Finset.mem_filter.mp hp).1
    have hlabel := (Finset.mem_filter.mp hp).2
    obtain ⟨hprod, S, hS, hSlo, hShi⟩ := hsupport p hpT hCp
    let Lb (i : Fin 5) : ℝ := max (x ^ ((9519 : ℝ) / 50000)) ((1 + h) ^ b i)
    let Rb (i : Fin 5) : ℝ := min (x ^ ((6 : ℝ) / 25))
      ((⌈(1 + h) ^ (b i + 1)⌉₊ - 1 : ℕ) : ℝ)
    obtain ⟨R, Y, _hRS, hRne, hRproper, hY, hcuts, hYlo, hYhi, hNlo, hNhi⟩ :=
      hXc x hxc h hh hhquarter b p (Fintype.mem_piFinset.mp hpT)
        (fun i => congrFun hlabel i) hprod S hS
        (by simpa only [Nat.cast_prod] using hSlo)
        (by simpa only [Nat.cast_prod] using hShi)
    have hexponent : (40481 : ℝ) / 100000 - τ = 1 / 2 - σ := by
      dsimp only [τ]
      ring
    rw [hexponent] at hNlo
    have hU : U b = Fintype.piFinset (fun i : Fin 5 =>
        (Finset.Icc ⌈Lb i⌉₊ ⌊Rb i⌋₊).filter Nat.Prime) := by
      have hboxes := (finite_five_prime_box_cut_decomposition P bin C).1 b
      change U b = Fintype.piFinset (fun i : Fin 5 => P.filter (fun p => bin p = b i)) at hboxes
      rw [hboxes]
      congr 1
      funext i
      exact compact_prime_geometric_bin_eq_closed_interval x h hx0 hh (b i)
    have hcoeff : (primeIntervalBoxAlgebra Lb Rb Finset.univ).coeff = Fbox b := by
      simpa only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Fbox, hU] using
        congrArg (fun f : MonoidAlgebra ℂ ℕ => f.coeff)
          (primeIntervalBoxAlgebra_univ_eq_tuple_sum Lb Rb)
    have hb' := hbox x hxb Y Lb Rb R hRne hRproper hY hcuts hYlo hYhi
      hNlo hNhi I hI a ha
    rw [hcoeff] at hb'
    exact hb'
  have hinterior :
      (∑ b ∈ V, ∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q a‖) ≤
        (6 : ℝ) ^ 5 * Kb * x / l ^ A := by
    calc
      _ ≤ ∑ b ∈ V, Kb * x / l ^ (A + E) := Finset.sum_le_sum hBbound
      _ = (V.card : ℝ) * (Kb * x / l ^ (A + E)) := by simp
      _ ≤ ((6 : ℝ) ^ 5 * l ^ E) * (Kb * x / l ^ (A + E)) :=
        mul_le_mul_of_nonneg_right hcardV (by positivity)
      _ = _ := by
        dsimp only [l]
        rw [Real.rpow_add hlog0]
        field_simp [(Real.rpow_pos_of_pos hlog0 A).ne',
          (Real.rpow_pos_of_pos hlog0 E).ne']
  have hW : W = B.filter
      (fun b => (∃ p ∈ U b, C p) ∧ ¬∀ p ∈ U b, C p) := by
    ext b
    simp only [W, V, Finset.mem_filter, and_assoc]
  have hmass : (∑ b ∈ W, ((U b).card : ℝ)) ≤
      (M.card : ℝ) * 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by
    rw [hW]
    apply boolean_monomial_mixed_geometric_box_card x h hx2 hh hh1 M C hM hboolean
    intro p hp hCp
    exact (Nat.cast_le.mpr (Finset.mem_Icc.mp (hsupport p hp hCp).1).2).trans
      (Nat.floor_le (by positivity))
  have hQsub : Q ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ := Finset.filter_subset _ _
  clear_value P bin Q
  have hφsum : (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤ 4 * l ^ 2 := by
    let Q₀ := Finset.Icc 1 ⌊x ^ θ⌋₊
    have hq1 : 1 ≤ ⌊x ^ θ⌋₊ :=
      Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hx1 hθ0.le)
    have hqx : (⌊x ^ θ⌋₊ : ℝ) ≤ x :=
      (Nat.floor_le (Real.rpow_nonneg hx0.le θ)).trans
        (Real.rpow_le_self_of_one_le hx1 hθ1.le)
    have hlogQ : Real.log (⌊x ^ θ⌋₊ : ℝ) ≤ l :=
      Real.log_le_log (by exact_mod_cast zero_lt_one.trans_le hq1) hqx
    have hmoment : (∑ q ∈ Q₀, 1 / (q.totient : ℝ)) ≤
        (harmonic ⌊x ^ θ⌋₊ : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ q ∈ Q₀, (q.divisors.card : ℝ) / (q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
          have ht := div_totient_le_card_divisors q
          calc
            1 / (q.totient : ℝ) = ((q : ℝ) / (q.totient : ℝ)) / q := by
              field_simp [hq0.ne']
            _ ≤ _ := div_le_div_of_nonneg_right ht hq0.le
        _ ≤ ∑ q ∈ Q₀,
            (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) q : ℝ) / (q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
          have ht := card_divisors_pow_le_zeta_pow 1 q
            (Finset.mem_Icc.mp hq).1
          norm_num only [pow_one, pow_one] at ht
          exact_mod_cast ht
        _ ≤ _ := sum_zeta_pow_div_le_harmonic_pow 2 _
    have hH : (harmonic ⌊x ^ θ⌋₊ : ℝ) ≤ 2 * l := by
      have ht := (harmonic_le_one_add_log ⌊x ^ θ⌋₊).trans (add_le_add (le_refl 1) hlogQ)
      dsimp only [l] at *
      linarith
    have hsub : Q ⊆ Q₀ := hQsub
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)).trans
      (hmoment.trans ((pow_le_pow_left₀ (by unfold harmonic; positivity) hH 2).trans_eq
        (by ring)))
  have hsmallx : l ^ (A + 18) ≤ x ^ ((9519 : ℝ) / 50000) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), l] using hXs x hxs
  have hmassScaled : (∑ b ∈ W, ((U b).card : ℝ)) / 32 ≤
      17 * 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
    have hcount : (M.card : ℝ) ≤ 32 := by exact_mod_cast hMcard
    have hz : 0 ≤ 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by positivity
    nlinarith only [hmass, mul_le_mul_of_nonneg_right hcount hz, hz]
  have hboundary :
      2 * (∑ b ∈ W, ((U b).card : ℝ)) * (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤
        (32 * Cb) * x / l ^ A := by
    have hmassNonneg : 0 ≤ ∑ b ∈ W, ((U b).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hφNonneg : 0 ≤ ∑ q ∈ Q, 1 / (q.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
    have hb := minorant_boundary_log_arithmetic A x
      ((∑ b ∈ W, ((U b).card : ℝ)) / 32) (∑ q ∈ Q, 1 / (q.totient : ℝ))
      hA hxexp (div_nonneg hmassNonneg (by norm_num)) hφNonneg hmassScaled hφsum hsmallx
    calc
      _ = 32 * (2 * ((∑ b ∈ W, ((U b).card : ℝ)) / 32) *
          (∑ q ∈ Q, 1 / (q.totient : ℝ))) := by ring
      _ ≤ 32 * (Cb * x / l ^ A) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = _ := by ring
  have harith : (6 : ℝ) ^ 5 * Kb * x / l ^ A +
      (32 * Cb) * x / l ^ A = K * x / l ^ A := by
    dsimp only [K]
    ring
  have hcover := finite_five_prime_box_discrepancy_cover P bin C Q (fun _ => a)
  exact hcover.trans ((add_le_add hinterior hboundary).trans_eq harith)

open Classical in
theorem central_five_prime_boolean_cut_subpower_coherent_log_saving
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ M : Finset MinorantMonomialCut, ∀ C : (Fin 5 → ℕ) → Prop,
      M.card ≤ 32 →
      (∀ d ∈ M, d.numerator.Nonempty ∧ Disjoint d.numerator d.denominator ∧
        d.numerator.card + d.denominator.card ≤ 5 ∧ 0 < d.threshold) →
      let P : Finset ℕ :=
        (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
          ⌊x ^ ((6 : ℝ) / 25)⌋₊).filter Nat.Prime
      let T := Fintype.piFinset (fun _ : Fin 5 => P)
      (∀ p ∈ T, ∀ q ∈ T,
        (∀ d ∈ M,
          (if d.lower then
            if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
          else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
          (if d.lower then
            if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
          else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
        (C p ↔ C q)) →
      (∀ p ∈ T, C p →
        (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
        ∃ S : Finset (Fin 5), (S.card = 2 ∨ S.card = 3) ∧
          x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
          ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000)) →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let F : ℕ →₀ ℂ :=
          ∑ p ∈ T, Finsupp.single (∏ i, p i) (if C p then 1 else 0)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖fullDiscrepancy F q a‖) ≤ K * x / (Real.log x) ^ A := by
  obtain ⟨r, hr, hretreat⟩ := central_typeII_parameter_retreat j sieveOmega δ σ hsource
  obtain ⟨Xr, hXr⟩ := eventually_atTop.mp
    (central_subpower_modulus_family_subset j sieveOmega δ r hr L0 hL0 hL0sub)
  intro A hA
  obtain ⟨K, Xp, hK, hXp, hp⟩ :=
    central_five_prime_boolean_cut_coherent_log_saving hDeligne j (sieveOmega + r) (δ + r) σ
      (by linarith) (by linarith) hσgap hretreat A hA
  refine ⟨K, max Xp Xr, hK, hXp.trans (le_max_left _ _), ?_⟩
  intro x hx Y hY M C hMcard hM P T hboolean hsupport I hI a ha F Q
  have hxp : Xp ≤ x := (le_max_left _ _).trans hx
  have hxr : Xr ≤ x := (le_max_right _ _).trans hx
  have hsubset := hXr x hxr Y hY I
  have hbound := hp x hxp M C hMcard hM hboolean hsupport I hI a ha
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun q _ _ => norm_nonneg (fullDiscrepancy F q a))).trans hbound

open Classical in
theorem sourceU3_offDiagonal_subpower_coherent_log_saving
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      let α (p : ℕ) : ℝ := Real.logb x (p : ℝ)
      let U (p : Fin 5 → ℕ) : Prop :=
        [p 0, p 1, p 2] ∈ siftedPrimeTuples x (5 : Fin 6) ∧
          x ^ ((9519 : ℝ) / 50000) ≤ (p 3 : ℝ) ∧ p 3 ≤ p 4
      let E (p : Fin 5 → ℕ) : Prop :=
        (∀ i, (9519 : ℝ) / 50000 ≤ α (p i) ∧
          α (p i) ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
        α (p 1) < α (p 0) ∧ α (p 1) < α (p 2) ∧
        α (p 0) + α (p 2) < (40481 : ℝ) / 100000 ∧
        (59519 : ℝ) / 100000 < α (p 1) + α (p 2) + α (p 3) ∧
        α (p 3) ≤ α (p 4)
      let P := (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
        ⌊x ^ ((6 : ℝ) / 25)⌋₊).filter Nat.Prime
      let T := Fintype.piFinset (fun _ : Fin 5 => P)
      let B (p : Fin 5 → ℕ) : Prop :=
        x ≤ ((∏ i, p i : ℕ) : ℝ) ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x ∧
          U p ∧ ¬ E p
      let Foff : ℕ →₀ ℂ := ∑ p ∈ T, Finsupp.single (∏ i, p i)
        (if B p ∧ p 2 ≠ p 1 then 1 else 0)
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖fullDiscrepancy Foff q a‖) ≤ K * x / (Real.log x) ^ A := by
  obtain ⟨Xc, hXc, hc⟩ :=
    sourceU3_sub_exceptionalPrimeDefect_one_eventually_positive_central
  intro A hA
  obtain ⟨K, Xg, hK, hXg, hg⟩ :=
    central_five_prime_boolean_cut_subpower_coherent_log_saving hDeligne j sieveOmega δ σ
      hω hδ hσgap hsource L0 hL0 hL0sub A hA
  refine ⟨K, max Xg Xc, hK, hXg.trans (le_max_left _ _), ?_⟩
  intro x hx Y hY α U E P T B Foff I hI a ha Q
  have hxg : Xg ≤ x := (le_max_left _ _).trans hx
  have hxc : Xc ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 3).trans_le (hXc.trans hxc)
  obtain ⟨M, hMcard, hMdata, hbits⟩ := sourceU3_offDiagonal_monomial_representation x hx1
  have hboolean : ∀ p ∈ T, ∀ q ∈ T,
      (∀ d ∈ M,
        (if d.lower then
          if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
        else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
        (if d.lower then
          if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
        else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
      ((B p ∧ p 2 ≠ p 1) ↔ (B q ∧ q 2 ≠ q 1)) := by
    intro p hp q hq htests
    simpa only [B, U, and_assoc] using hbits p hp q hq htests
  have hsupport (p : Fin 5 → ℕ) (hp : p ∈ T) (hC : B p ∧ p 2 ≠ p 1) :
      (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
      ∃ S : Finset (Fin 5), (S.card = 2 ∨ S.card = 3) ∧
        x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
        ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000) := by
    obtain ⟨⟨hlo, hhi, hu, he⟩, hne⟩ := hC
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo,
      (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * x)).mpr hhi⟩, ?_⟩
    have hcentral := (hc x hxc (∏ i, p i) hlo hhi).2.2 p
      (Finset.mem_filter.mpr ⟨hp, rfl, hu, he⟩)
    exact hcentral.resolve_right hne
  let C : (Fin 5 → ℕ) → Prop := fun p => B p ∧ p 2 ≠ p 1
  have hbooleanC : ∀ p ∈ T, ∀ q ∈ T,
      (∀ d ∈ M,
        (if d.lower then
          if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
        else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
        (if d.lower then
          if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
        else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
      (C p ↔ C q) := hboolean
  have hsupportC : ∀ p ∈ T, C p →
      (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
      ∃ S : Finset (Fin 5), (S.card = 2 ∨ S.card = 3) ∧
        x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
        ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000) := hsupport
  have hF : Foff = ∑ p ∈ T, Finsupp.single (∏ i, p i)
      (@ite ℂ (C p) (Classical.propDecidable _) 1 0) := by
    apply Finset.sum_congr rfl
    intro p _hp
    congr 1
    by_cases h : C p
    · rw [ite_eq_left (show B p ∧ p 2 ≠ p 1 from h), ite_eq_left h]
    · rw [ite_eq_right (show ¬(B p ∧ p 2 ≠ p 1) from h), ite_eq_right h]
  rw [hF]
  clear hF Foff hc hbits hboolean hsupport
  clear_value C
  exact hg x hxg Y hY M C hMcard hMdata hbooleanC hsupportC I hI a ha

open Classical in
theorem sourceU3_sub_exceptionalPrimeDefect_one_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let f : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n
              (((sourceU3 x n - exceptionalPrimeDefect x (1 : Fin 2) n) : ℝ) : ℂ)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖fullDiscrepancy f q a‖) ≤ K * x / (Real.log x) ^ A := by
  have hlevel : (1 / 2 : ℝ) + 2 * sieveOmega < 53 / 100 := by
    rcases hsource with ⟨_, _, hII⟩ | ⟨_, _, hII⟩ | ⟨_, hI, _, _⟩
    · linarith only [hII, hδ]
    · linarith only [hII, hδ]
    · linarith only [hI, hδ]
  let ε : ℝ := 53 / 100 - (1 / 2 + 2 * sieveOmega)
  have hε : 0 < ε := sub_pos.mpr hlevel
  have hmodulus : ∀ᶠ x : ℝ in atTop,
      x ^ (1 / 2 + 2 * sieveOmega) * L0 x ≤ x ^ (53 / 100 : ℝ) := by
    filter_upwards [(tendsto_order.mp hL0sub).2 ε hε,
      eventually_gt_atTop (1 : ℝ)] with x hsmall hx1
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hL : L0 x ≤ x ^ ε := by
      apply (Real.log_le_log_iff (hL0 x) (Real.rpow_pos_of_pos hx0 ε)).mp
      rw [Real.log_rpow hx0]
      exact ((div_lt_iff₀ (Real.log_pos hx1)).mp hsmall).le
    calc
      _ ≤ x ^ (1 / 2 + 2 * sieveOmega) * x ^ ε :=
        mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hx0.le _)
      _ = x ^ ((1 / 2 + 2 * sieveOmega) + ε) := (Real.rpow_add hx0 _ _).symm
      _ = x ^ (53 / 100 : ℝ) := by congr 1; dsimp only [ε]; ring
  obtain ⟨Xr, hXr⟩ := hmodulus.exists_forall_of_atTop
  obtain ⟨Xs, _hXs, hsplit⟩ :=
    sourceU3_sub_exceptionalPrimeDefect_one_eventually_split
  intro A hA
  obtain ⟨Ko, Xo, hKo, hXo, hoff⟩ :=
    sourceU3_offDiagonal_subpower_coherent_log_saving
      hDeligne j sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
  obtain ⟨Kd, Xd, hKd, _hXd, hdiag⟩ := sourceU3_diagonal_moduli_log_saving 0 A hA
  refine ⟨Ko + Kd, max (max Xo Xd) (max Xs Xr), add_pos hKo hKd,
    hXo.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro x hx Y hY I hI a ha f Q
  have hxo : Xo ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxd : Xd ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxs : Xs ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxr : Xr ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  let α (p : ℕ) : ℝ := Real.logb x (p : ℝ)
  let U (p : Fin 5 → ℕ) : Prop :=
    [p 0, p 1, p 2] ∈ siftedPrimeTuples x (5 : Fin 6) ∧
      x ^ ((9519 : ℝ) / 50000) ≤ (p 3 : ℝ) ∧ p 3 ≤ p 4
  let E (p : Fin 5 → ℕ) : Prop :=
    (∀ i, (9519 : ℝ) / 50000 ≤ α (p i) ∧
      α (p i) ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
    α (p 1) < α (p 0) ∧ α (p 1) < α (p 2) ∧
    α (p 0) + α (p 2) < (40481 : ℝ) / 100000 ∧
    (59519 : ℝ) / 100000 < α (p 1) + α (p 2) + α (p 3) ∧
    α (p 3) ≤ α (p 4)
  let P := (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
    ⌊x ^ ((6 : ℝ) / 25)⌋₊).filter Nat.Prime
  let T := Fintype.piFinset (fun _ : Fin 5 => P)
  let B (p : Fin 5 → ℕ) : Prop :=
    x ≤ ((∏ i, p i : ℕ) : ℝ) ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x ∧ U p ∧ ¬ E p
  let Foff : ℕ →₀ ℂ := ∑ p ∈ T, Finsupp.single (∏ i, p i)
    (if B p ∧ p 2 ≠ p 1 then 1 else 0)
  let Fdiag : ℕ →₀ ℂ := ∑ p ∈ T, Finsupp.single (∏ i, p i)
    (if B p ∧ p 2 = p 1 then 1 else 0)
  have hidentity : f = Foff + Fdiag := hsplit x hxs
  have hQ : Q ⊆ Finset.Icc 1 ⌊x ^ (53 / 100 : ℝ)⌋₊ := by
    intro q hq
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_Icc.mpr ⟨hqI.1,
      hqI.2.trans (Nat.floor_mono (hXr x hxr))⟩
  have hcoprime (q : ℕ) (hq : q ∈ Q) : Nat.Coprime a q :=
    Nat.Coprime.of_dvd_right (Finset.mem_filter.mp hq).2.1 ha
  have ho : (∑ q ∈ Q, ‖fullDiscrepancy Foff q a‖) ≤
      Ko * x / (Real.log x) ^ A := hoff x hxo Y hY I hI a ha
  have hd : (∑ q ∈ Q, ‖fullDiscrepancy Fdiag q a‖) ≤
      Kd * x / (Real.log x) ^ A := by
    simpa only [pow_zero, one_mul] using hdiag x hxd Q hQ (fun _ => a) hcoprime
  have hadd (q : ℕ) : fullDiscrepancy (Foff + Fdiag) q a =
      fullDiscrepancy Foff q a + fullDiscrepancy Fdiag q a := by
    simp_rw [fullDiscrepancy_eq_finsupp_sum]
    rw [Finsupp.sum_add_index' (fun n => by simp)
      (fun n z w => by split_ifs <;> ring)]
  rw [hidentity]
  calc
    _ ≤ ∑ q ∈ Q, (‖fullDiscrepancy Foff q a‖ + ‖fullDiscrepancy Fdiag q a‖) := by
      apply Finset.sum_le_sum
      intro q _hq
      rw [hadd]
      exact norm_add_le _ _
    _ = (∑ q ∈ Q, ‖fullDiscrepancy Foff q a‖) +
        ∑ q ∈ Q, ‖fullDiscrepancy Fdiag q a‖ := Finset.sum_add_distrib
    _ ≤ Ko * x / (Real.log x) ^ A + Kd * x / (Real.log x) ^ A :=
      (add_le_add) ho hd
    _ = (Ko + Kd) * x / (Real.log x) ^ A := by ring

open Classical in
theorem sourceT5_sub_exceptionalPrimeDefect_zero_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let F : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((sourceT5 x n - exceptionalPrimeDefect x 0 n : ℝ) : ℂ)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖fullDiscrepancy F q a‖) ≤ K * x / (Real.log x) ^ A := by
  intro A hA
  obtain ⟨K, Xb, hK, hXb, hbound⟩ :=
    central_five_prime_boolean_cut_subpower_coherent_log_saving
      hDeligne j sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
  obtain ⟨Xt, hXt⟩ := eventually_atTop.mp
    sourceT5_sub_exceptionalPrimeDefect_zero_complex_finsupp
  refine ⟨K, max Xb Xt, hK, hXb.trans (le_max_left _ _), ?_⟩
  intro x hx Y hY I hI a ha F Q
  have hxb : Xb ≤ x := (le_max_left _ _).trans hx
  have hxt : Xt ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 100)).trans_le
    (hXb.trans hxb)
  let P := (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
    ⌊x ^ ((6 : ℝ) / 25)⌋₊).filter Nat.Prime
  let T := Fintype.piFinset (fun _ : Fin 5 => P)
  let M := sourceT5CentralMonomialCuts x
  let C (p : Fin 5 → ℕ) : Prop :=
    (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧ p ∈ sourceT5CentralTuples x
  have hCdef : C = fun p =>
      (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧ p ∈ sourceT5CentralTuples x := rfl
  clear_value C
  have hboolean : ∀ p ∈ T, ∀ q ∈ T,
      (∀ d ∈ M,
        (if d.lower then
          if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
        else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
        (if d.lower then
          if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
        else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
      (C p ↔ C q) := by
    intro p hp q hq htruth
    rw [hCdef]
    exact sourceT5CentralTuples_monomial_truth_invariant x hx1 p q
      (Fintype.mem_piFinset.mp hp) (Fintype.mem_piFinset.mp hq) htruth
  have hsupport : ∀ p ∈ T, C p →
      (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
      ∃ S : Finset (Fin 5), (S.card = 2 ∨ S.card = 3) ∧
        x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
        ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000) := by
    intro p _ hp
    rw [hCdef] at hp
    exact ⟨hp.1, sourceT5CentralTuples_central_support x hx1 p hp.2⟩
  have hF : F = ∑ p ∈ T, Finsupp.single (∏ i, p i) (if C p then (1 : ℂ) else 0) := by
    rw [hCdef]
    have h := hXt x hxt 1 2 le_rfl (by norm_num) le_rfl
    simp only [one_mul] at h
    have h' := h.trans (sourceT5CentralTuples_pushforward_eq x (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊))
    refine h'.trans (Finset.sum_congr rfl ?_)
    intro p _
    apply congrArg (Finsupp.single (∏ i, p i))
    exact @ite_cond_congr ℂ _ _ inferInstance (Classical.propDecidable _) _ _ rfl
  have h := hbound x hxb Y hY M C (sourceT5CentralMonomialCuts_card_le x)
    (sourceT5CentralMonomialCuts_data x (zero_lt_one.trans hx1)) hboolean hsupport I hI a ha
  rw [hF]
  exact h

open Classical in
theorem finite_four_prime_box_discrepancy_cover
    (P : Finset ℕ) (bin : ℕ → ℕ) (C : (Fin 4 → ℕ) → Prop)
    (Q : Finset ℕ) (a : ℕ → ℕ) :
    let T := Fintype.piFinset (fun _ : Fin 4 => P)
    let label (p : Fin 4 → ℕ) : Fin 4 → ℕ := fun i => bin (p i)
    let B := T.image label
    let U (b : Fin 4 → ℕ) := T.filter (fun p => label p = b)
    let A := B.filter (fun b => ∃ p ∈ U b, C p)
    let D := A.filter (fun b => ¬∀ p ∈ U b, C p)
    let Fcut : ℕ →₀ ℂ :=
      ∑ p ∈ T, Finsupp.single (∏ i, p i) (if C p then 1 else 0)
    let Fbox (b : Fin 4 → ℕ) : ℕ →₀ ℂ :=
      ∑ p ∈ U b, Finsupp.single (∏ i, p i) 1
    (∑ q ∈ Q, ‖fullDiscrepancy Fcut q (a q)‖) ≤
      (∑ b ∈ A, ∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
        2 * (∑ b ∈ D, ((U b).card : ℝ)) * ∑ q ∈ Q, 1 / (q.totient : ℝ) :=
  finite_small_prime_box_discrepancy_cover (arity := 3) P bin C Q a

open Classical in
theorem central_four_prime_boolean_cut_coherent_log_saving
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M : Finset MinorantFourMonomialCut, ∀ C : (Fin 4 → ℕ) → Prop,
      M.card ≤ 32 →
      (∀ d ∈ M, d.numerator.Nonempty ∧ Disjoint d.numerator d.denominator ∧
        d.numerator.card + d.denominator.card ≤ 4 ∧ 0 < d.threshold) →
      let P : Finset ℕ :=
        (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
          ⌊x ^ ((11 : ℝ) / 25)⌋₊).filter Nat.Prime
      let T := Fintype.piFinset (fun _ : Fin 4 => P)
      (∀ p ∈ T, ∀ q ∈ T,
        (∀ d ∈ M,
          (if d.lower then
            if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
          else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
          (if d.lower then
            if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
          else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
        (C p ↔ C q)) →
      (∀ p ∈ T, C p →
        (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
        ∃ S : Finset (Fin 4), S.Nonempty ∧ S ≠ Finset.univ ∧
          x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
          ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000)) →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let F : ℕ →₀ ℂ :=
          ∑ p ∈ T, Finsupp.single (∏ i, p i) (if C p then 1 else 0)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness
              ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ j q))
        (∑ q ∈ Q, ‖fullDiscrepancy F q a‖) ≤ K * x / (Real.log x) ^ A := by
  intro A hA
  let τ : ℝ := σ - (1 / 2 - 40481 / 100000)
  have hτ : 0 < τ := sub_pos.mpr hσgap
  have hσ : 0 < σ := by linarith
  let θ : ℝ := 1 / 2 + 2 * sieveOmega
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by
    rcases hsource with ⟨_, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, hi, _, _⟩ <;>
      dsimp [θ] <;> nlinarith
  let D : ℝ := A + 20
  let E : ℝ := 4 * (D + 1)
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨Kb, Xb, hKb, hXb, hbox⟩ :=
    central_prime_box_typeII_coherent_log_saving hDeligne j 4 sieveOmega δ σ
      (9519 / 100000) 64 hω hδ hσ (by norm_num) (by norm_num) hsource
      (A + E) (by linarith)
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp
    (four_prime_geometric_central_scales τ hτ)
  obtain ⟨Xs, hXs⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + 18)
      (by norm_num : (0 : ℝ) < 9519 / 50000)).eventuallyLE)
  let C0 : ℝ := 2 + Real.log 64
  let Cb : ℝ := 8 * (17 * 64) * (1023 + 1) * C0 ^ 16
  let K : ℝ := (6 : ℝ) ^ 4 * Kb + 32 * Cb
  have hC0 : 0 < C0 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 64)
    dsimp only [C0]
    linarith
  have hK : 0 < K := by dsimp only [K, Cb]; positivity
  refine ⟨K, max Xb (max Xc Xs), hK, hXb.trans (le_max_left _ _), ?_⟩
  intro x hx M C hMcard hM P T hboolean hsupport I hI a ha F Q
  have hxb : Xb ≤ x := (le_max_left _ _).trans hx
  have hxc : Xc ≤ x := (le_max_left Xc Xs).trans ((le_max_right _ _).trans hx)
  have hxs : Xs ≤ x := (le_max_right Xc Xs).trans ((le_max_right _ _).trans hx)
  have hx100 : Real.exp 100 ≤ x := hXb.trans hxb
  have hx0 : 0 < x := (Real.exp_pos 100).trans_le hx100
  have hx2 : 2 ≤ x := by
    have := Real.add_one_le_exp (100 : ℝ)
    linarith
  have hx1 : 1 ≤ x := by linarith
  have hxexp : Real.exp 1 ≤ x :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 100)).trans hx100
  have hlog100 : 100 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx100
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  let l : ℝ := Real.log x
  let h : ℝ := l ^ (-D)
  let bin (p : ℕ) := ⌊Real.logb (1 + h) (p : ℝ)⌋₊
  let label (p : Fin 4 → ℕ) : Fin 4 → ℕ := fun i => bin (p i)
  let B := T.image label
  let U (b : Fin 4 → ℕ) := T.filter (fun p => label p = b)
  let V := B.filter (fun b => ∃ p ∈ U b, C p)
  let W := V.filter (fun b => ¬∀ p ∈ U b, C p)
  let Fbox (b : Fin 4 → ℕ) : ℕ →₀ ℂ :=
    ∑ p ∈ U b, Finsupp.single (∏ i, p i) 1
  have hmesh := four_geometric_log_mesh_spec D x hD hxexp
  have hh : 0 < h := hmesh.1
  have hh1 : h ≤ 1 := hmesh.2.1
  have hhquarter : h ≤ 1 / 4 := by
    calc
      h ≤ l ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by dsimp only [D]; linarith)
      _ = 1 / l := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by dsimp only [l]; linarith)
  have hcardB : (B.card : ℝ) ≤ (6 : ℝ) ^ 4 * l ^ E :=
    four_prime_geometric_box_card_polylog D x hD hxexp
  have hcardV : (V.card : ℝ) ≤ (6 : ℝ) ^ 4 * l ^ E :=
    (Nat.cast_le.mpr (Finset.card_filter_le B _)).trans hcardB
  have hBbound (b : Fin 4 → ℕ) (hb : b ∈ V) :
      (∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q a‖) ≤ Kb * x / l ^ (A + E) := by
    obtain ⟨p, hp, hCp⟩ := (Finset.mem_filter.mp hb).2
    have hpT := (Finset.mem_filter.mp hp).1
    have hlabel := (Finset.mem_filter.mp hp).2
    obtain ⟨hprod, S, hS, hSproper, hSlo, hShi⟩ := hsupport p hpT hCp
    let Lb (i : Fin 4) : ℝ := max (x ^ ((9519 : ℝ) / 50000)) ((1 + h) ^ b i)
    let Rb (i : Fin 4) : ℝ := min (x ^ ((11 : ℝ) / 25))
      ((⌈(1 + h) ^ (b i + 1)⌉₊ - 1 : ℕ) : ℝ)
    obtain ⟨R, Y, _hRS, hRne, hRproper, hY, hcuts, hYlo, hYhi, hNlo, hNhi⟩ :=
      hXc x hxc h hh hhquarter b p (Fintype.mem_piFinset.mp hpT)
        (fun i => congrFun hlabel i) hprod S hS hSproper
        (by simpa only [Nat.cast_prod] using hSlo)
        (by simpa only [Nat.cast_prod] using hShi)
    have hexponent : (40481 : ℝ) / 100000 - τ = 1 / 2 - σ := by
      dsimp only [τ]
      ring
    rw [hexponent] at hNlo
    have hU : U b = Fintype.piFinset (fun i : Fin 4 =>
        (Finset.Icc ⌈Lb i⌉₊ ⌊Rb i⌋₊).filter Nat.Prime) := by
      have hboxes := (finite_four_prime_box_cut_decomposition P bin C).1 b
      change U b = Fintype.piFinset (fun i : Fin 4 => P.filter (fun p => bin p = b i)) at hboxes
      rw [hboxes]
      congr 1
      funext i
      exact four_prime_geometric_bin_eq_closed_interval x h hx0 hh (b i)
    have hcoeff : (primeIntervalBoxAlgebra Lb Rb Finset.univ).coeff = Fbox b := by
      simpa only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Fbox, hU] using
        congrArg (fun f : MonoidAlgebra ℂ ℕ => f.coeff)
          (primeIntervalBoxAlgebra_univ_eq_tuple_sum Lb Rb)
    have hb' := hbox x hxb Y Lb Rb R hRne hRproper hY hcuts hYlo hYhi
      hNlo hNhi I hI a ha
    rw [hcoeff] at hb'
    exact hb'
  have hinterior :
      (∑ b ∈ V, ∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q a‖) ≤
        (6 : ℝ) ^ 4 * Kb * x / l ^ A := by
    calc
      _ ≤ ∑ b ∈ V, Kb * x / l ^ (A + E) := Finset.sum_le_sum hBbound
      _ = (V.card : ℝ) * (Kb * x / l ^ (A + E)) := by simp
      _ ≤ ((6 : ℝ) ^ 4 * l ^ E) * (Kb * x / l ^ (A + E)) :=
        mul_le_mul_of_nonneg_right hcardV (by positivity)
      _ = _ := by
        dsimp only [l]
        rw [Real.rpow_add hlog0]
        field_simp [(Real.rpow_pos_of_pos hlog0 A).ne',
          (Real.rpow_pos_of_pos hlog0 E).ne']
  have hW : W = B.filter
      (fun b => (∃ p ∈ U b, C p) ∧ ¬∀ p ∈ U b, C p) := by
    ext b
    simp only [W, V, Finset.mem_filter, and_assoc]
  have hmass : (∑ b ∈ W, ((U b).card : ℝ)) ≤
      (M.card : ℝ) * 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by
    rw [hW]
    apply boolean_four_monomial_mixed_geometric_box_card x h hx2 hh hh1 M C hM hboolean
    intro p hp hCp
    exact (Nat.cast_le.mpr (Finset.mem_Icc.mp (hsupport p hp hCp).1).2).trans
      (Nat.floor_le (by positivity))
  have hQsub : Q ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ := Finset.filter_subset _ _
  clear_value P bin Q
  have hφsum : (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤ 4 * l ^ 2 := by
    let Q₀ := Finset.Icc 1 ⌊x ^ θ⌋₊
    have hq1 : 1 ≤ ⌊x ^ θ⌋₊ :=
      Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hx1 hθ0.le)
    have hqx : (⌊x ^ θ⌋₊ : ℝ) ≤ x :=
      (Nat.floor_le (Real.rpow_nonneg hx0.le θ)).trans
        (Real.rpow_le_self_of_one_le hx1 hθ1.le)
    have hlogQ : Real.log (⌊x ^ θ⌋₊ : ℝ) ≤ l :=
      Real.log_le_log (by exact_mod_cast zero_lt_one.trans_le hq1) hqx
    have hmoment : (∑ q ∈ Q₀, 1 / (q.totient : ℝ)) ≤
        (harmonic ⌊x ^ θ⌋₊ : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ q ∈ Q₀, (q.divisors.card : ℝ) / (q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
          have ht := div_totient_le_card_divisors q
          calc
            1 / (q.totient : ℝ) = ((q : ℝ) / (q.totient : ℝ)) / q := by
              field_simp [hq0.ne']
            _ ≤ _ := div_le_div_of_nonneg_right ht hq0.le
        _ ≤ ∑ q ∈ Q₀,
            (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) q : ℝ) / (q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
          have ht := card_divisors_pow_le_zeta_pow 1 q
            (Finset.mem_Icc.mp hq).1
          norm_num only [pow_one, pow_one] at ht
          exact_mod_cast ht
        _ ≤ _ := sum_zeta_pow_div_le_harmonic_pow 2 _
    have hH : (harmonic ⌊x ^ θ⌋₊ : ℝ) ≤ 2 * l := by
      have ht := (harmonic_le_one_add_log ⌊x ^ θ⌋₊).trans (add_le_add (le_refl 1) hlogQ)
      dsimp only [l] at *
      linarith
    have hsub : Q ⊆ Q₀ := hQsub
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)).trans
      (hmoment.trans ((pow_le_pow_left₀ (by unfold harmonic; positivity) hH 2).trans_eq
        (by ring)))
  have hsmallx : l ^ (A + 18) ≤ x ^ ((9519 : ℝ) / 50000) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), l] using hXs x hxs
  have hmassScaled : (∑ b ∈ W, ((U b).card : ℝ)) / 32 ≤
      17 * 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
    have hcount : (M.card : ℝ) ≤ 32 := by exact_mod_cast hMcard
    have hz : 0 ≤ 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by positivity
    nlinarith only [hmass, mul_le_mul_of_nonneg_right hcount hz, hz]
  have hboundary :
      2 * (∑ b ∈ W, ((U b).card : ℝ)) * (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤
        (32 * Cb) * x / l ^ A := by
    have hmassNonneg : 0 ≤ ∑ b ∈ W, ((U b).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hφNonneg : 0 ≤ ∑ q ∈ Q, 1 / (q.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
    have hb := minorant_boundary_log_arithmetic A x
      ((∑ b ∈ W, ((U b).card : ℝ)) / 32) (∑ q ∈ Q, 1 / (q.totient : ℝ))
      hA hxexp (div_nonneg hmassNonneg (by norm_num)) hφNonneg hmassScaled hφsum hsmallx
    calc
      _ = 32 * (2 * ((∑ b ∈ W, ((U b).card : ℝ)) / 32) *
          (∑ q ∈ Q, 1 / (q.totient : ℝ))) := by ring
      _ ≤ 32 * (Cb * x / l ^ A) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = _ := by ring
  have harith : (6 : ℝ) ^ 4 * Kb * x / l ^ A +
      (32 * Cb) * x / l ^ A = K * x / l ^ A := by
    dsimp only [K]
    ring
  have hcover := finite_four_prime_box_discrepancy_cover P bin C Q (fun _ => a)
  exact hcover.trans ((add_le_add hinterior hboundary).trans_eq harith)

open Classical in
theorem central_four_prime_boolean_cut_subpower_coherent_log_saving
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ M : Finset MinorantFourMonomialCut, ∀ C : (Fin 4 → ℕ) → Prop,
      M.card ≤ 32 →
      (∀ d ∈ M, d.numerator.Nonempty ∧ Disjoint d.numerator d.denominator ∧
        d.numerator.card + d.denominator.card ≤ 4 ∧ 0 < d.threshold) →
      let P : Finset ℕ :=
        (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
          ⌊x ^ ((11 : ℝ) / 25)⌋₊).filter Nat.Prime
      let T := Fintype.piFinset (fun _ : Fin 4 => P)
      (∀ p ∈ T, ∀ q ∈ T,
        (∀ d ∈ M,
          (if d.lower then
            if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
          else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
          (if d.lower then
            if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
          else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
        (C p ↔ C q)) →
      (∀ p ∈ T, C p →
        (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
        ∃ S : Finset (Fin 4), S.Nonempty ∧ S ≠ Finset.univ ∧
          x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
          ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000)) →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let F : ℕ →₀ ℂ :=
          ∑ p ∈ T, Finsupp.single (∏ i, p i) (if C p then 1 else 0)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖fullDiscrepancy F q a‖) ≤ K * x / (Real.log x) ^ A := by
  obtain ⟨r, hr, hretreat⟩ := central_typeII_parameter_retreat j sieveOmega δ σ hsource
  obtain ⟨Xr, hXr⟩ := eventually_atTop.mp
    (central_subpower_modulus_family_subset j sieveOmega δ r hr L0 hL0 hL0sub)
  intro A hA
  obtain ⟨K, Xp, hK, hXp, hp⟩ :=
    central_four_prime_boolean_cut_coherent_log_saving hDeligne j (sieveOmega + r) (δ + r) σ
      (by linarith) (by linarith) hσgap hretreat A hA
  refine ⟨K, max Xp Xr, hK, hXp.trans (le_max_left _ _), ?_⟩
  intro x hx Y hY M C hMcard hM P T hboolean hsupport I hI a ha F Q
  have hxp : Xp ≤ x := (le_max_left _ _).trans hx
  have hxr : Xr ≤ x := (le_max_right _ _).trans hx
  have hsubset := hXr x hxr Y hY I
  have hbound := hp x hxp M C hMcard hM hboolean hsupport I hI a ha
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun q _ _ => norm_nonneg (fullDiscrepancy F q a))).trans hbound

open Classical in
theorem sourceT4_sub_sourceU1_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let F : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((sourceT4 x n - sourceU1 x n : ℝ) : ℂ)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖fullDiscrepancy F q a‖) ≤ K * x / (Real.log x) ^ A := by
  intro A hA
  obtain ⟨K, Xb, hK, hXb, hbound⟩ :=
    central_four_prime_boolean_cut_subpower_coherent_log_saving
      hDeligne j sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
  obtain ⟨Xt, _hXt, htransport⟩ := sourceT4_sub_sourceU1_eventually_four_prime_finsupp
  obtain ⟨Xg, _hXg, hgeometry⟩ := sourceT4U1_eventually_compact_tuple_geometry
  refine ⟨2 * K, max Xb (max Xt Xg), by positivity,
    hXb.trans (le_max_left _ _), ?_⟩
  intro x hx Y hY I hI a ha F Q
  have hxb : Xb ≤ x := (le_max_left _ _).trans hx
  have hxt : Xt ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxg : Xg ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 100)).trans_le
    (hXb.trans hxb)
  let P := (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
    ⌊x ^ ((11 : ℝ) / 25)⌋₊).filter Nat.Prime
  let T := Fintype.piFinset (fun _ : Fin 4 => P)
  let N := Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
  let α : (Fin 4 → ℕ) → Fin 4 → ℝ := fun p i => Real.logb x (p i : ℝ)
  let w : (Fin 4 → ℕ) → ℝ := fun p =>
    (if sourceT4ExponentMask (α p) then 1 else 0) -
      (if sourceU1ExponentMask (α p) then 1 else 0)
  let Cp (p : Fin 4 → ℕ) : Prop := (∏ i, p i) ∈ N ∧
    sourceT4ExponentMask (α p) = true ∧ sourceU1ExponentMask (α p) = false
  let Cm (p : Fin 4 → ℕ) : Prop := (∏ i, p i) ∈ N ∧
    sourceU1ExponentMask (α p) = true ∧ sourceT4ExponentMask (α p) = false
  have hCp : Cp = fun p => (∏ i, p i) ∈ N ∧
      sourceT4ExponentMask (α p) = true ∧ sourceU1ExponentMask (α p) = false := rfl
  have hCm : Cm = fun p => (∏ i, p i) ∈ N ∧
      sourceU1ExponentMask (α p) = true ∧ sourceT4ExponentMask (α p) = false := rfl
  clear_value Cp Cm
  let Fp : ℕ →₀ ℂ := ∑ p ∈ T, Finsupp.single (∏ i, p i) (if Cp p then 1 else 0)
  let Fm : ℕ →₀ ℂ := ∑ p ∈ T, Finsupp.single (∏ i, p i) (if Cm p then 1 else 0)
  let M := sourceT4U1MonomialCuts x
  have hFp : Fp = ∑ p ∈ T, Finsupp.single (∏ i, p i) (if Cp p then 1 else 0) := rfl
  have hFm : Fm = ∑ p ∈ T, Finsupp.single (∏ i, p i) (if Cm p then 1 else 0) := rfl
  have hM : M = sourceT4U1MonomialCuts x := rfl
  clear_value Fp Fm M
  have hMcard : M.card ≤ 32 := by
    rw [hM]
    exact sourceT4U1MonomialCuts_card_le x
  have hMdata : ∀ d ∈ M, d.numerator.Nonempty ∧ Disjoint d.numerator d.denominator ∧
      d.numerator.card + d.denominator.card ≤ 4 ∧ 0 < d.threshold := by
    rw [hM]
    exact sourceT4U1MonomialCuts_data x (zero_lt_one.trans hx1)
  have hprime (p : Fin 4 → ℕ) (hp : p ∈ T) (i : Fin 4) : (p i).Prime :=
    (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2
  have hbooleanp : ∀ p ∈ T, ∀ q ∈ T,
      (∀ d ∈ M,
        (if d.lower then
          if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
        else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
        (if d.lower then
          if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
        else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
      (Cp p ↔ Cp q) := by
    intro p hp q hq ht
    rw [hCp]
    rw [hM] at ht
    exact (sourceT4U1MonomialCuts_boolean x hx1 p q
      (fun i => (hprime p hp i).pos) (fun i => (hprime q hq i).pos) ht).1
  have hbooleanm : ∀ p ∈ T, ∀ q ∈ T,
      (∀ d ∈ M,
        (if d.lower then
          if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
        else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
        (if d.lower then
          if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
        else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
      (Cm p ↔ Cm q) := by
    intro p hp q hq ht
    rw [hCm]
    rw [hM] at ht
    exact (sourceT4U1MonomialCuts_boolean x hx1 p q
      (fun i => (hprime p hp i).pos) (fun i => (hprime q hq i).pos) ht).2
  have hsupp (p : Fin 4 → ℕ) (hp : p ∈ T)
      (hn : (∏ i, p i) ∈ N) (hw : w p ≠ 0) :
      ∃ S : Finset (Fin 4), S.Nonempty ∧ S ≠ Finset.univ ∧
        x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
        ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000) :=
    (hgeometry x hxg p (hprime p hp) hn hw).2
  have hsuppp : ∀ p ∈ T, Cp p →
      (∏ i, p i) ∈ N ∧ ∃ S : Finset (Fin 4), S.Nonempty ∧ S ≠ Finset.univ ∧
        x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
        ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000) := by
    intro p hp hC
    rw [hCp] at hC
    refine ⟨hC.1, hsupp p hp hC.1 ?_⟩
    simp [w, hC.2.1, hC.2.2]
  have hsuppm : ∀ p ∈ T, Cm p →
      (∏ i, p i) ∈ N ∧ ∃ S : Finset (Fin 4), S.Nonempty ∧ S ≠ Finset.univ ∧
        x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
        ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000) := by
    intro p hp hC
    rw [hCm] at hC
    refine ⟨hC.1, hsupp p hp hC.1 ?_⟩
    simp [w, hC.2.1, hC.2.2]
  have hbp : (∑ q ∈ Q, ‖fullDiscrepancy Fp q a‖) ≤ K * x / (Real.log x) ^ A := by
    rw [hFp]
    exact hbound x hxb Y hY M Cp hMcard hMdata hbooleanp hsuppp I hI a ha
  have hbm : (∑ q ∈ Q, ‖fullDiscrepancy Fm q a‖) ≤ K * x / (Real.log x) ^ A := by
    rw [hFm]
    exact hbound x hxb Y hY M Cm hMcard hMdata hbooleanm hsuppm I hI a ha
  have hF : F = ∑ p ∈ T, Finsupp.single (∏ i, p i)
      (if (∏ i, p i) ∈ N then (w p : ℂ) else 0) := htransport x hxt
  have hdelta (q : ℕ) : fullDiscrepancy F q a =
      fullDiscrepancy Fp q a - fullDiscrepancy Fm q a := by
    rw [hF, hFp, hFm, hCp, hCm]
    exact sourceT4U1_tuple_discrepancy_split x T N q a
  calc
    _ ≤ ∑ q ∈ Q, (‖fullDiscrepancy Fp q a‖ + ‖fullDiscrepancy Fm q a‖) := by
      apply Finset.sum_le_sum
      intro q _hq
      rw [hdelta]
      exact norm_sub_le _ _
    _ = (∑ q ∈ Q, ‖fullDiscrepancy Fp q a‖) +
        ∑ q ∈ Q, ‖fullDiscrepancy Fm q a‖ := Finset.sum_add_distrib
    _ ≤ K * x / (Real.log x) ^ A + K * x / (Real.log x) ^ A := add_le_add hbp hbm
    _ = _ := by ring

section

variable {arity : ℕ}
theorem small_central_box_one_coordinate_scales
    (x : ℝ) (hx : 0 ≤ x) (L U : Fin (arity + 1) → ℝ)
    (hL : ∀ i, 0 < L i) (hLU : ∀ i, L i ≤ U i ∧ U i ≤ (4 / 3 : ℝ) * L i)
    (hprod : (∏ i, L i) ≤ 2 * x) (S : Finset (Fin (arity + 1)))
    (hS : S.Nonempty) (hSne : S ≠ Finset.univ) :
    ∃ R : Finset (Fin (arity + 1)), ∃ Y : Fin (arity + 1) → ℝ,
      (R = S ∨ R = Sᶜ) ∧ R.Nonempty ∧ R ≠ Finset.univ ∧
      (∀ i, L i / 2 ≤ Y i ∧ Y i ≤ L i ∧ U i ≤ 2 * Y i) ∧
      (∏ i, L i) / 2 ≤ ∏ i, Y i ∧ (∏ i, Y i) ≤ ∏ i, L i ∧
      (∏ i ∈ R, L i) / 2 ≤ ∏ i ∈ R, Y i ∧
      (∏ i ∈ R, Y i) ≤ x ^ (1 / 2 : ℝ) := by
  classical
  have hSc : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hSne ((Finset.compl_eq_empty_iff S).mp h))
  obtain ⟨R, hR, hRn, hRne, hsmall⟩ :
      ∃ R : Finset (Fin (arity + 1)), (R = S ∨ R = Sᶜ) ∧ R.Nonempty ∧
        R ≠ Finset.univ ∧ (∏ i ∈ R, L i) ≤ ∏ i ∈ Rᶜ, L i := by
    by_cases hs : (∏ i ∈ S, L i) ≤ ∏ i ∈ Sᶜ, L i
    · exact ⟨S, Or.inl rfl, hS, hSne, hs⟩
    · refine ⟨Sᶜ, Or.inr rfl, hSc,
        (Finset.compl_ne_univ_iff_nonempty S).mpr hS, ?_⟩
      simpa only [compl_compl] using (le_of_not_ge hs)
  obtain ⟨i, hi⟩ := hRn
  let Y : Fin (arity + 1) → ℝ := Function.update L i (U i / 2)
  have hY (j : Fin (arity + 1)) : L j / 2 ≤ Y j ∧ Y j ≤ L j ∧ U j ≤ 2 * Y j := by
    by_cases hji : j = i
    · subst j
      simp only [Y, Function.update_self]
      constructor
      · linarith [(hLU i).1]
      · constructor <;> nlinarith [(hLU i).2, hL i]
    · simp only [Y, Function.update_of_ne hji]
      exact ⟨by linarith [hL j], le_refl _, by nlinarith [(hLU j).2, hL j]⟩
  have hYpos (j : Fin (arity + 1)) : 0 < Y j :=
    (div_pos (hL j) (by norm_num)).trans_le (hY j).1
  have hblock (T : Finset (Fin (arity + 1))) (hiT : i ∈ T) :
      (∏ j ∈ T, L j) / 2 ≤ ∏ j ∈ T, Y j ∧
        (∏ j ∈ T, Y j) ≤ (2 / 3 : ℝ) * ∏ j ∈ T, L j := by
    have htail : 0 ≤ ∏ j ∈ T \ {i}, L j :=
      Finset.prod_nonneg fun j _ => (hL j).le
    have hlo := mul_le_mul_of_nonneg_right (hLU i).1 htail
    have hhi := mul_le_mul_of_nonneg_right (hLU i).2 htail
    dsimp only [Y]
    rw [Finset.prod_update_of_mem hiT,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hiT L]
    constructor <;> nlinarith
  have hA0 : 0 ≤ ∏ j ∈ R, L j := Finset.prod_nonneg fun j _ => (hL j).le
  have hA2 : (∏ j ∈ R, L j) ^ 2 ≤ 2 * x := by
    calc
      _ = (∏ j ∈ R, L j) * ∏ j ∈ R, L j := by ring
      _ ≤ (∏ j ∈ R, L j) * ∏ j ∈ Rᶜ, L j :=
        mul_le_mul_of_nonneg_left hsmall hA0
      _ = ∏ j, L j := Finset.prod_mul_prod_compl R L
      _ ≤ 2 * x := hprod
  have hN0 : 0 ≤ ∏ j ∈ R, Y j := Finset.prod_nonneg fun j _ => (hYpos j).le
  have hNsq : (∏ j ∈ R, Y j) ^ 2 ≤ x := by
    have hs := (sq_le_sq₀ hN0 (by positivity :
      0 ≤ (2 / 3 : ℝ) * ∏ j ∈ R, L j)).mpr (hblock R hi).2
    nlinarith
  refine ⟨R, Y, hR, ⟨i, hi⟩, hRne, hY,
    (hblock Finset.univ (Finset.mem_univ i)).1, ?_, (hblock R hi).1, ?_⟩
  · exact Finset.prod_le_prod₀ (fun j _ => (hYpos j).le) (fun j _ => (hY j).2.1)
  · rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hNsq

open Classical in
theorem small_prime_geometric_central_scales (hArity : arity ≤ 3) (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ x : ℝ in atTop, ∀ h : ℝ, 0 < h → h ≤ 1 / 4 → ∀ b p : Fin (arity + 1) → ℕ,
      let P : Finset ℕ :=
        (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
          ⌊x ^ ((9 : ℝ) / 10)⌋₊).filter Nat.Prime
      let L (i : Fin (arity + 1)) : ℝ := max (x ^ ((9519 : ℝ) / 50000)) ((1 + h) ^ b i)
      let U (i : Fin (arity + 1)) : ℝ := min (x ^ ((9 : ℝ) / 10))
        ((⌈(1 + h) ^ (b i + 1)⌉₊ - 1 : ℕ) : ℝ)
      (∀ i, p i ∈ P) →
      (∀ i, ⌊Real.logb (1 + h) (p i : ℝ)⌋₊ = b i) →
      (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ →
      ∀ S : Finset (Fin (arity + 1)), S.Nonempty → S ≠ Finset.univ →
        x ^ ((40481 : ℝ) / 100000) ≤ ∏ i ∈ S, (p i : ℝ) →
        (∏ i ∈ S, (p i : ℝ)) ≤ x ^ ((59519 : ℝ) / 100000) →
        ∃ R : Finset (Fin (arity + 1)), ∃ Y : Fin (arity + 1) → ℝ,
          (R = S ∨ R = Sᶜ) ∧ R.Nonempty ∧ R ≠ Finset.univ ∧
          (∀ i, x ^ ((9519 : ℝ) / 100000) ≤ Y i ∧ Y i ≤ x ^ (2 : ℝ)) ∧
          (∀ i, Y i ≤ L i ∧ U i ≤ 2 * Y i) ∧
          x / 64 ≤ ∏ i, Y i ∧ (∏ i, Y i) ≤ 64 * x ∧
          x ^ ((40481 : ℝ) / 100000 - τ) ≤ ∏ i ∈ R, Y i ∧
          (∏ i ∈ R, Y i) ≤ x ^ (1 / 2 : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop hτ).eventually (eventually_ge_atTop (64 : ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9519 / 100000)).eventually
      (eventually_ge_atTop (2 : ℝ))] with x hx hxτ hxξ
  intro h hh hh4 b p P L U hp hlabel hprod S hSnon hSne hcentralLo hcentralHi
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hbase : 0 < 1 + h := by linarith
  have hscales := small_prime_geometric_active_scales hArity x h hx hh (by linarith)
    b p hp hlabel hprod
  have hLpos (i : Fin (arity + 1)) : 0 < L i :=
    (Real.rpow_pos_of_pos hx0 _).trans_le (le_max_left _ _)
  have hpLU (i : Fin (arity + 1)) : L i ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ U i := by
    have hm : p i ∈ P.filter (fun n : ℕ => ⌊Real.logb (1 + h) (n : ℝ)⌋₊ = b i) :=
      Finset.mem_filter.mpr ⟨hp i, hlabel i⟩
    rw [small_prime_geometric_bin_eq_closed_interval x h hx0 hh (b i)] at hm
    have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    exact ⟨Nat.le_of_ceil_le hm'.1,
      (Nat.cast_le.mpr hm'.2).trans (Nat.floor_le (by positivity))⟩
  have hUnarrow (i : Fin (arity + 1)) : U i ≤ (4 / 3 : ℝ) * L i := by
    have hceil : 0 < ⌈(1 + h) ^ (b i + 1)⌉₊ :=
      Nat.ceil_pos.mpr (pow_pos hbase _)
    have htop : ((⌈(1 + h) ^ (b i + 1)⌉₊ - 1 : ℕ) : ℝ) <
        (1 + h) ^ (b i + 1) := Nat.lt_ceil.mp (by omega)
    calc
      U i ≤ ((⌈(1 + h) ^ (b i + 1)⌉₊ - 1 : ℕ) : ℝ) := min_le_right _ _
      _ ≤ (1 + h) ^ (b i + 1) := htop.le
      _ = (1 + h) * (1 + h) ^ b i := by rw [pow_succ]; ring
      _ ≤ (4 / 3 : ℝ) * L i := mul_le_mul (by linarith) (le_max_right _ _)
        (pow_nonneg hbase.le _) (by norm_num)
  have hsubcompare (T : Finset (Fin (arity + 1))) :
      (∏ i ∈ T, (p i : ℝ)) ≤ 32 * ∏ i ∈ T, L i := by
    have hT : T.card ≤ 5 := by
      have ht : T.card ≤ arity + 1 := by
        simpa using (Finset.card_le_card (Finset.subset_univ T))
      omega
    have hpow : (2 : ℝ) ^ T.card ≤ 32 := by
      calc
        _ ≤ (2 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) hT
        _ = 32 := by norm_num
    calc
      _ ≤ ∏ i ∈ T, 2 * L i := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun i _ => (hpLU i).2.trans (hscales.1 i).2.2)
      _ = (2 : ℝ) ^ T.card * ∏ i ∈ T, L i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ 32 * ∏ i ∈ T, L i := mul_le_mul_of_nonneg_right hpow
        (Finset.prod_nonneg fun i _ => (hLpos i).le)
  have hpfull : x ≤ ∏ i, (p i : ℝ) := by
    exact_mod_cast Nat.le_of_ceil_le (Finset.mem_Icc.mp hprod).1
  have hpower : x ^ ((59519 : ℝ) / 100000) * x ^ ((40481 : ℝ) / 100000) = x := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hcomp : x ^ ((40481 : ℝ) / 100000) ≤ ∏ i ∈ Sᶜ, (p i : ℝ) := by
    apply le_of_mul_le_mul_left (a := x ^ ((59519 : ℝ) / 100000))
      ?_ (Real.rpow_pos_of_pos hx0 _)
    calc
      _ = x := hpower
      _ ≤ ∏ i, (p i : ℝ) := hpfull
      _ = (∏ i ∈ S, (p i : ℝ)) * ∏ i ∈ Sᶜ, (p i : ℝ) :=
        (Finset.prod_mul_prod_compl S (fun i => (p i : ℝ))).symm
      _ ≤ x ^ ((59519 : ℝ) / 100000) * ∏ i ∈ Sᶜ, (p i : ℝ) :=
        mul_le_mul_of_nonneg_right hcentralHi (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  obtain ⟨R, Y, hR, hRn, hRne, hY, hprodLo, hprodHi, hblockLo, hblockHi⟩ :=
    small_central_box_one_coordinate_scales x hx0.le L U hLpos
      (fun i => ⟨(hpLU i).1.trans (hpLU i).2, hUnarrow i⟩)
      hscales.2.2 S hSnon hSne
  have hRlower : x ^ ((40481 : ℝ) / 100000) / 32 ≤ ∏ i ∈ R, L i := by
    rcases hR with hRS | hRS
    · rw [hRS]
      linarith [hsubcompare S]
    · rw [hRS]
      linarith [hsubcompare Sᶜ]
  refine ⟨R, Y, hR, hRn, hRne, ?_, (fun i => (hY i).2), ?_, ?_, ?_, hblockHi⟩
  · intro i
    constructor
    · have hξpos : 0 < x ^ ((9519 : ℝ) / 100000) := Real.rpow_pos_of_pos hx0 _
      have hξsq : x ^ ((9519 : ℝ) / 50000) =
          x ^ ((9519 : ℝ) / 100000) * x ^ ((9519 : ℝ) / 100000) := by
        rw [← Real.rpow_add hx0]
        congr 1
        norm_num
      have hξL : x ^ ((9519 : ℝ) / 50000) ≤ L i := le_max_left _ _
      have hξmul := mul_le_mul_of_nonneg_right hxξ hξpos.le
      nlinarith [(hY i).1]
    · exact (hY i).2.1.trans ((hscales.1 i).2.1.trans
        ((min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))))
  · linarith [hscales.2.1]
  · linarith [hscales.2.2]
  · rw [Real.rpow_sub hx0]
    exact (div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hx0 _).le
      (by norm_num : (0 : ℝ) < 64) hxτ).trans (by linarith)

theorem geometric_small_box_product_bound (hArity : arity ≤ 3) (h x : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (p q : Fin (arity + 1) → ℕ) (hp : ∀ i, 1 ≤ p i) (hq : ∀ i, 1 ≤ q i)
    (hlabel : ∀ i, ⌊Real.logb (1 + h) (p i : ℝ)⌋₊ =
      ⌊Real.logb (1 + h) (q i : ℝ)⌋₊)
    (hprod : ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x) :
    ((∏ i, q i : ℕ) : ℝ) ≤ 64 * x := by
  have hp0 : 0 ≤ ∏ i, (p i : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hprod' : (∏ i, (p i : ℝ)) ≤ 2 * x := by exact_mod_cast hprod
  have hratio : (∏ i, (q i : ℝ)) ≤ (1 + h) ^ (arity + 1) * ∏ i, (p i : ℝ) := by
    calc
      _ ≤ ∏ i, ((1 + h) * p i) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
          (fun i _ => (geometric_bin_pair_ratios h hh (p i) (q i)
            (hp i) (hq i) (hlabel i)).2)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hpow : (1 + h) ^ (arity + 1) ≤ (32 : ℝ) := by
    calc
      (1 + h) ^ (arity + 1) ≤ (2 : ℝ) ^ (arity + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 32 := by norm_num
  have := hratio.trans (mul_le_mul_of_nonneg_right hpow hp0)
  exact_mod_cast this.trans (by nlinarith only [hprod'])

theorem finite_small_tuple_monomial_boundary_count (hArity : arity ≤ 3)
    (x η : ℝ) (hx : 2 ≤ x) (hη : 0 ≤ η) (i : Fin (arity + 1))
    (S : Finset (Fin (arity + 1) → ℕ)) (L U : (Fin arity → ℕ) → ℝ)
    (hS : ∀ t ∈ S,
      (∀ j, x ^ ((9519 : ℝ) / 50000) ≤ (t j : ℝ)) ∧
        ((∏ j, t j : ℕ) : ℝ) ≤ 64 * x ∧
        L (Fin.removeNth i t) ≤ (t i : ℝ) ∧
        (t i : ℝ) ≤ U (Fin.removeNth i t))
    (hwidth : ∀ r : Fin arity → ℕ, (∀ j, 0 < r j) →
      ((∏ j, r j : ℕ) : ℝ) ≤ 64 * x / x ^ ((9519 : ℝ) / 50000) →
        U r - L r ≤ η * (64 * x / ((∏ j, r j : ℕ) : ℝ))) :
    (S.card : ℝ) ≤
      64 * (η * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by
  classical
  let ξ : ℝ := 9519 / 50000
  let Z : ℝ := 64 * x
  let Y : ℝ := Z / x ^ ξ
  let N : ℕ := ⌊Y⌋₊
  let R : Finset (Fin arity → ℕ) := S.image (Fin.removeNth i)
  let H : ℝ := 1 + Real.log Z
  have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hξ0 : 0 ≤ ξ := by norm_num [ξ]
  have hξ1 : ξ ≤ 1 := by norm_num [ξ]
  have hxξ : 1 ≤ x ^ ξ := Real.one_le_rpow hx1 hξ0
  have hxξ0 : 0 < x ^ ξ := Real.rpow_pos_of_pos hx0 ξ
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hY1 : 1 ≤ Y := by
    apply (le_div_iff₀ hxξ0).mpr
    have hpow := Real.rpow_le_self_of_one_le hx1 hξ1
    dsimp [Z]
    linarith
  have hY0 : 0 ≤ Y := zero_le_one.trans hY1
  have hYZ : Y ≤ Z := div_le_self hZ.le hxξ
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa only [Nat.cast_one] using hY1)
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le hY0
  have hNZ : (N : ℝ) ≤ Z := hNY.trans hYZ
  have hH1 : 1 ≤ H := by
    have hZ1 : 1 ≤ Z := (by exact_mod_cast hN1 : (1 : ℝ) ≤ N).trans hNZ
    exact le_add_of_nonneg_right (Real.log_nonneg hZ1)
  have hlogN0 : 0 ≤ 1 + Real.log (N : ℝ) := by
    have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    positivity
  have hlogNZ : 1 + Real.log (N : ℝ) ≤ H := by
    exact add_le_add (le_refl 1)
      (Real.log_le_log (by exact_mod_cast hN1 : (0 : ℝ) < N) hNZ)
  have hpositive (t : Fin (arity + 1) → ℕ) (ht : t ∈ S) (j : Fin (arity + 1)) : 0 < t j :=
    Nat.cast_pos.mp (hxξ0.trans_le ((hS t ht).1 j))
  have hR (r : Fin arity → ℕ) (hr : r ∈ R) :
      (∀ j, 0 < r j) ∧ ((∏ j, r j : ℕ) : ℝ) ≤ Y := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨fun j => hpositive t ht (i.succAbove j), ?_⟩
    have hprod : (t i : ℝ) * ((∏ j, Fin.removeNth i t j : ℕ) : ℝ) =
        ((∏ j, t j : ℕ) : ℝ) := by
      exact_mod_cast Fin.mul_prod_removeNth i t
    apply (le_div_iff₀ hxξ0).mpr
    calc
      _ ≤ (t i : ℝ) * ((∏ j, Fin.removeNth i t j : ℕ) : ℝ) := by
        have hti : x ^ ξ ≤ (t i : ℝ) := (hS t ht).1 i
        exact (mul_le_mul_of_nonneg_left hti
          (Nat.cast_nonneg (∏ j, Fin.removeNth i t j))).trans_eq (mul_comm _ _)
      _ ≤ Z := hprod ▸ (hS t ht).2.1
  have hRnat : ∀ r ∈ R, (∀ j, 0 < r j) ∧ (∏ j, r j) ≤ N := by
    intro r hr
    exact ⟨(hR r hr).1, Nat.le_floor (hR r hr).2⟩
  obtain ⟨hRcard, hRrec⟩ := finite_positive_tuple_product_moments arity N R hRnat
  have hmoment : 2 ^ arity ≤ (8 : ℕ) :=
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) hArity).trans_eq (by norm_num)
  have hRcard' : (R.card : ℝ) ≤ Y * H ^ 15 := by
    refine hRcard.trans ?_
    exact mul_le_mul hNY
      ((pow_le_pow_left₀ hlogN0 hlogNZ (2 ^ arity - 1)).trans
        (pow_le_pow_right₀ hH1 (by omega)))
      (pow_nonneg hlogN0 _) hY0
  have hRrec' : (∑ r ∈ R, 1 / ((∏ j, r j : ℕ) : ℝ)) ≤ H ^ 16 := by
    refine hRrec.trans ?_
    exact (pow_le_pow_left₀ hlogN0 hlogNZ (2 ^ arity)).trans
      (pow_le_pow_right₀ hH1 (by omega))
  have hfiber (r : Fin arity → ℕ) (hr : r ∈ R) :
      ((S.filter (fun t => Fin.removeNth i t = r)).card : ℝ) ≤
        η * (Z / ((∏ j, r j : ℕ) : ℝ)) + 1 := by
    let T := S.filter (fun t => Fin.removeNth i t = r)
    have hinj : Set.InjOn (fun t : Fin (arity + 1) → ℕ => t i) T := by
      intro t ht u hu htu
      change t i = u i at htu
      have htR := (Finset.mem_filter.mp ht).2
      have huR := (Finset.mem_filter.mp hu).2
      calc
        t = Fin.insertNth i (t i) (Fin.removeNth i t) :=
          (Fin.insertNth_self_removeNth i t).symm
        _ = Fin.insertNth i (u i) (Fin.removeNth i u) := by rw [htR, huR, htu]
        _ = u := Fin.insertNth_self_removeNth i u
    have hcard : (T.image (fun t => t i)).card = T.card :=
      Finset.card_image_of_injOn hinj
    rw [← hcard]
    apply finite_nat_closed_band_card_le _ (L r) (U r) _ (by positivity)
    · intro n hn
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨htS, htr⟩ := Finset.mem_filter.mp ht
      simpa only [htr] using (hS t htS).2.2
    · exact hwidth r (hR r hr).1 (hR r hr).2
  have hcount : (S.card : ℝ) ≤
      η * Z * (∑ r ∈ R, 1 / ((∏ j, r j : ℕ) : ℝ)) + (R.card : ℝ) := by
    calc
      _ = ∑ r ∈ R, ((S.filter (fun t => Fin.removeNth i t = r)).card : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_image (Fin.removeNth i) S
      _ ≤ ∑ r ∈ R, (η * (Z / ((∏ j, r j : ℕ) : ℝ)) + 1) :=
        Finset.sum_le_sum hfiber
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul, mul_one, div_eq_mul_inv, one_mul, mul_assoc]
  have hYeq : Y = 64 * x ^ (1 - ξ) := by
    dsimp [Y, Z]
    rw [Real.rpow_sub hx0, Real.rpow_one]
    ring
  have hHpow : H ^ 15 ≤ H ^ 16 := by
    exact pow_le_pow_right₀ hH1 (by norm_num)
  calc
    _ ≤ η * Z * H ^ 16 + Y * H ^ 15 :=
      hcount.trans (add_le_add
        (mul_le_mul_of_nonneg_left hRrec' (mul_nonneg hη hZ.le)) hRcard')
    _ ≤ η * Z * H ^ 16 + Y * H ^ 16 :=
      (add_le_add) (le_refl _) (mul_le_mul_of_nonneg_left hHpow hY0)
    _ = _ := by rw [hYeq]; dsimp [Z, H, ξ]; ring

theorem geometric_small_monomial_comparison (h : ℝ) (hh : 0 < h)
    (p q : Fin (arity + 1) → ℕ) (hp : ∀ i, 1 ≤ p i) (hq : ∀ i, 1 ≤ q i)
    (hlabel : ∀ i, ⌊Real.logb (1 + h) (p i : ℝ)⌋₊ =
      ⌊Real.logb (1 + h) (q i : ℝ)⌋₊)
    (d : MinorantSmallMonomialCut (arity + 1)) :
    d.value p ≤ (1 + h) ^ (d.numerator.card + d.denominator.card) * d.value q ∧
    d.value q ≤ (1 + h) ^ (d.numerator.card + d.denominator.card) * d.value p := by
  have one_way (p q : Fin (arity + 1) → ℕ) (hp : ∀ i, 1 ≤ p i) (hq : ∀ i, 1 ≤ q i)
      (hlab : ∀ i, ⌊Real.logb (1 + h) (p i : ℝ)⌋₊ =
        ⌊Real.logb (1 + h) (q i : ℝ)⌋₊) :
      d.value p ≤ (1 + h) ^ (d.numerator.card + d.denominator.card) * d.value q := by
    have hp0 (i : Fin (arity + 1)) : 0 < (p i : ℝ) := by exact_mod_cast hp i
    have hq0 (i : Fin (arity + 1)) : 0 < (q i : ℝ) := by exact_mod_cast hq i
    have hnum : (∏ i ∈ d.numerator, (p i : ℝ)) ≤
        (1 + h) ^ d.numerator.card * ∏ i ∈ d.numerator, (q i : ℝ) := by
      calc
        _ ≤ ∏ i ∈ d.numerator, ((1 + h) * q i) :=
          Finset.prod_le_prod₀ (fun i _ => (hp0 i).le)
            (fun i _ => (geometric_bin_pair_ratios h hh (p i) (q i)
              (hp i) (hq i) (hlab i)).1)
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hden : (∏ i ∈ d.denominator, (q i : ℝ)) ≤
        (1 + h) ^ d.denominator.card * ∏ i ∈ d.denominator, (p i : ℝ) := by
      calc
        _ ≤ ∏ i ∈ d.denominator, ((1 + h) * p i) :=
          Finset.prod_le_prod₀ (fun i _ => (hq0 i).le)
            (fun i _ => (geometric_bin_pair_ratios h hh (p i) (q i)
              (hp i) (hq i) (hlab i)).2)
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hpd : 0 < ∏ i ∈ d.denominator, (p i : ℝ) :=
      Finset.prod_pos fun i _ => hp0 i
    have hqd : 0 < ∏ i ∈ d.denominator, (q i : ℝ) :=
      Finset.prod_pos fun i _ => hq0 i
    dsimp [MinorantSmallMonomialCut.value]
    rw [pow_add, ← mul_div_assoc, div_le_div_iff₀ hpd hqd]
    calc
      _ ≤ ((1 + h) ^ d.numerator.card * ∏ i ∈ d.numerator, (q i : ℝ)) *
          ((1 + h) ^ d.denominator.card * ∏ i ∈ d.denominator, (p i : ℝ)) :=
        mul_le_mul hnum hden hqd.le (by positivity)
      _ = _ := by ring
  exact ⟨one_way p q hp hq hlabel, one_way q p hq hp (fun i => (hlabel i).symm)⟩

theorem MinorantSmallMonomialCut.value_insertNth_factor (d : MinorantSmallMonomialCut (arity + 1))
    (i : Fin (arity + 1)) (hi : i ∈ d.numerator) (hid : i ∉ d.denominator)
    (p : Fin (arity + 1) → ℕ) :
    d.value p = (p i : ℝ) * d.value (i.insertNth 1 (i.removeNth p)) := by
  classical
  rw [Fin.insertNth_removeNth]
  simp only [MinorantSmallMonomialCut.value,
    Function.apply_update (fun (_ : Fin (arity + 1)) (n : ℕ) => (n : ℝ)), Nat.cast_one]
  rw [Finset.prod_update_of_mem hi, Finset.prod_update_of_notMem hid,
    one_mul, Finset.sdiff_singleton_eq_erase, ← Finset.mul_prod_erase _ _ hi]
  ring

theorem MinorantSmallMonomialCut.closed_coordinate_band (d : MinorantSmallMonomialCut (arity + 1))
    (i : Fin (arity + 1)) (hi : i ∈ d.numerator) (hid : i ∉ d.denominator)
    (p : Fin (arity + 1) → ℕ) (hp : ∀ k, 0 < p k) (R Z : ℝ) (hR : 0 < R)
    (hsupport : (p i : ℝ) ≤ Z)
    (hband : d.threshold / R ≤ d.value p ∧ d.value p ≤ d.threshold * R) :
    let t := d.threshold / d.value (i.insertNth 1 (i.removeNth p))
    t / R ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ min (t * R) Z := by
  intro t
  have hbase : ∀ k : Fin (arity + 1), 0 < (i.insertNth 1 (i.removeNth p) k : ℝ) := by
    rw [Fin.insertNth_removeNth,
      Function.forall_update_iff p (fun _ (n : ℕ) => 0 < (n : ℝ))]
    exact ⟨by norm_num, fun k _ => Nat.cast_pos.mpr (hp k)⟩
  have hv : 0 < d.value (i.insertNth 1 (i.removeNth p)) :=
    div_pos (Finset.prod_pos fun k _ => hbase k) (Finset.prod_pos fun k _ => hbase k)
  rw [d.value_insertNth_factor i hi hid p] at hband
  constructor
  · dsimp [t]
    rw [div_div, div_le_iff₀ (mul_pos hv hR)]
    have hh := (div_le_iff₀ hR).mp hband.1
    nlinarith only [hh]
  · apply le_min _ hsupport
    dsimp [t]
    rw [div_mul_eq_mul_div, le_div_iff₀ hv]
    exact hband.2

theorem geometric_small_monomial_test_crossing
    (h : ℝ) (hh : 0 < h) (d : MinorantSmallMonomialCut (arity + 1)) (hd : 0 ≤ d.threshold)
    (p q : Fin (arity + 1) → ℕ) (hp : ∀ i, 1 ≤ p i) (hq : ∀ i, 1 ≤ q i)
    (hlabel : ∀ i, ⌊Real.logb (1 + h) (p i : ℝ)⌋₊ =
      ⌊Real.logb (1 + h) (q i : ℝ)⌋₊)
    (hchange : ¬((if d.lower then
        if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
      else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
      (if d.lower then
        if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
      else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold))) :
    (d.threshold / (1 + h) ^ (d.numerator.card + d.denominator.card) ≤ d.value p ∧
      d.value p ≤ d.threshold * (1 + h) ^ (d.numerator.card + d.denominator.card)) ∧
    (d.threshold / (1 + h) ^ (d.numerator.card + d.denominator.card) ≤ d.value q ∧
      d.value q ≤ d.threshold * (1 + h) ^ (d.numerator.card + d.denominator.card)) := by
  have hcompare := geometric_small_monomial_comparison h hh p q hp hq hlabel d
  apply threshold_bands_of_crossing _ _ _ _ hd
    (one_le_pow₀ (by linarith)) hcompare.1 hcompare.2
  rw [not_iff, iff_iff_and_or_not_and_not] at hchange
  cases hl : d.lower <;> cases hs : d.strict <;>
    simp only [hl, hs, Bool.false_eq_true, ite_false, ite_true,
      not_le, not_lt] at hchange <;>
    rcases hchange with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    first | exact Or.inl ⟨by linarith, by linarith⟩
          | exact Or.inr ⟨by linarith, by linarith⟩

open Classical in
theorem boolean_small_monomial_mixed_geometric_box_card (hArity : arity ≤ 3)
    (x h : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (hh1 : h ≤ 1)
    (M : Finset (MinorantSmallMonomialCut (arity + 1))) (C : (Fin (arity + 1) → ℕ) → Prop)
    (hM : ∀ d ∈ M, d.numerator.Nonempty ∧ Disjoint d.numerator d.denominator ∧
      d.numerator.card + d.denominator.card ≤ arity + 1 ∧ 0 < d.threshold) :
    let P : Finset ℕ :=
      (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
        ⌊x ^ ((9 : ℝ) / 10)⌋₊).filter Nat.Prime
    let T := Fintype.piFinset (fun _ : Fin (arity + 1) => P)
    (∀ p ∈ T, ∀ q ∈ T,
      (∀ d ∈ M,
        (if d.lower then
          if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
        else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
        (if d.lower then
          if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
        else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
      (C p ↔ C q)) →
    (∀ p ∈ T, C p → ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x) →
    let label (p : Fin (arity + 1) → ℕ) : Fin (arity + 1) → ℕ :=
      fun i => ⌊Real.logb (1 + h) (p i : ℝ)⌋₊
    let U (b : Fin (arity + 1) → ℕ) := T.filter (fun p => label p = b)
    let D := (T.image label).filter
      (fun b => (∃ p ∈ U b, C p) ∧ ¬∀ p ∈ U b, C p)
    (∑ b ∈ D, ((U b).card : ℝ)) ≤
      (M.card : ℝ) * 64 *
        (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
          (1 + Real.log (64 * x)) ^ 16 := by
  intro P T hboolean hsupport label U D
  let S := T.filter (fun q => label q ∈ D)
  let R (d : MinorantSmallMonomialCut (arity + 1)) : ℝ := (1 + h) ^
    (d.numerator.card + d.denominator.card)
  let E (d : MinorantSmallMonomialCut (arity + 1)) := S.filter
    (fun q => d.threshold / R d ≤ d.value q ∧ d.value q ≤ d.threshold * R d)
  let V : ℝ := 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
    (1 + Real.log (64 * x)) ^ 16
  have hpositive (p : Fin (arity + 1) → ℕ) (hp : p ∈ T) (i : Fin (arity + 1)) : 1 ≤ p i := by
    have hprime : (p i).Prime :=
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2
    exact hprime.one_lt.le
  have hlower (p : Fin (arity + 1) → ℕ) (hp : p ∈ T) (i : Fin (arity + 1)) :
      x ^ ((9519 : ℝ) / 50000) ≤ (p i : ℝ) := by
    have hnat := (Finset.mem_Icc.mp
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).1).1
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
  have hchanged (p q : Fin (arity + 1) → ℕ) (hp : p ∈ T) (hq : q ∈ T)
      (hlab : ∀ i, ⌊Real.logb (1 + h) (p i : ℝ)⌋₊ =
        ⌊Real.logb (1 + h) (q i : ℝ)⌋₊) (hpass : C p) (hfail : ¬C q) :
      ∃ d ∈ M,
        (d.threshold / R d ≤ d.value p ∧ d.value p ≤ d.threshold * R d) ∧
        (d.threshold / R d ≤ d.value q ∧ d.value q ≤ d.threshold * R d) := by
    have hex : ∃ d ∈ M, ¬((if d.lower then
          if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
        else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
        (if d.lower then
          if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
        else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) := by
      by_contra! hnone
      exact hfail ((hboolean p hp q hq hnone).mp hpass)
    obtain ⟨d, hd, hchange⟩ := hex
    exact ⟨d, hd, geometric_small_monomial_test_crossing h hh d (hM d hd).2.2.2.le
      p q (hpositive p hp) (hpositive q hq) hlab hchange⟩
  have hboundary (q : Fin (arity + 1) → ℕ) (hq : q ∈ S) :
      ((∏ i, q i : ℕ) : ℝ) ≤ 64 * x ∧
        ∃ d ∈ M, d.threshold / R d ≤ d.value q ∧ d.value q ≤ d.threshold * R d := by
    obtain ⟨hqT, hqD⟩ := Finset.mem_filter.mp hq
    have hmix := (Finset.mem_filter.mp hqD).2
    obtain ⟨p₀, hp₀, hpass⟩ := hmix.1
    have hex : ∃ p₁ ∈ U (label q), ¬C p₁ := by
      simpa only [not_forall, exists_prop] using hmix.2
    obtain ⟨p₁, hp₁, hfail⟩ := hex
    have hp₀T : p₀ ∈ T := (Finset.mem_filter.mp hp₀).1
    have hp₁T : p₁ ∈ T := (Finset.mem_filter.mp hp₁).1
    have hlab₀ (i : Fin (arity + 1)) :
        ⌊Real.logb (1 + h) (p₀ i : ℝ)⌋₊ =
          ⌊Real.logb (1 + h) (q i : ℝ)⌋₊ :=
      congrFun (Finset.mem_filter.mp hp₀).2 i
    have hlab₁ (i : Fin (arity + 1)) :
        ⌊Real.logb (1 + h) (p₁ i : ℝ)⌋₊ =
          ⌊Real.logb (1 + h) (q i : ℝ)⌋₊ :=
      congrFun (Finset.mem_filter.mp hp₁).2 i
    refine ⟨geometric_small_box_product_bound hArity h x hh hh1 p₀ q
      (hpositive p₀ hp₀T) (hpositive q hqT) hlab₀ (hsupport p₀ hp₀T hpass), ?_⟩
    by_cases hqpass : C q
    · obtain ⟨d, hd, hb, _⟩ := hchanged q p₁ hqT hp₁T
        (fun i => (hlab₁ i).symm) hqpass hfail
      exact ⟨d, hd, hb⟩
    · obtain ⟨d, hd, _, hb⟩ := hchanged p₀ q hp₀T hqT hlab₀ hpass hqpass
      exact ⟨d, hd, hb⟩
  have hE (d : MinorantSmallMonomialCut (arity + 1)) (hd : d ∈ M) : ((E d).card : ℝ) ≤ V := by
    have hdata := hM d hd
    obtain ⟨i, hi⟩ := hdata.1
    have hid : i ∉ d.denominator := fun hb => Finset.disjoint_left.mp hdata.2.1 hi hb
    have hR : 1 ≤ R d := one_le_pow₀ (by linarith)
    have hR0 : 0 < R d := zero_lt_one.trans_le hR
    let t (r : Fin arity → ℕ) := d.threshold / d.value (i.insertNth 1 r)
    let L (r : Fin arity → ℕ) := t r / R d
    let U₀ (r : Fin arity → ℕ) := min (t r * R d) (64 * x / ((∏ k, r k : ℕ) : ℝ))
    have hwidth (r : Fin arity → ℕ) (hr : ∀ k, 0 < r k) :
        U₀ r - L r ≤ (1023 * h) * (64 * x / ((∏ k, r k : ℕ) : ℝ)) := by
      have hbase : ∀ k : Fin (arity + 1),
          0 < ((Fin.insertNth (α := fun _ : Fin (arity + 1) => ℕ) i 1 r k : ℕ) : ℝ) := by
        rw [Fin.forall_iff_succAbove i]
        simpa using hr
      have ht : 0 ≤ t r :=
        div_nonneg hdata.2.2.2.le
          (div_nonneg (Finset.prod_nonneg fun k _ => (hbase k).le)
            (Finset.prod_nonneg fun k _ => (hbase k).le))
      have hZ : 0 ≤ 64 * x / ((∏ k, r k : ℕ) : ℝ) := by positivity
      exact (monomial_clipped_band_width (t r) (R d) _ ht hR hZ).trans
        (mul_le_mul_of_nonneg_right
          (geometric_degree_five_width h hh.le hh1 _
            (hdata.2.2.1.trans (by omega))) hZ)
    apply finite_small_tuple_monomial_boundary_count hArity x (1023 * h) hx (by positivity)
      i (E d) L U₀
    · intro q hq
      obtain ⟨hqS, hband⟩ := Finset.mem_filter.mp hq
      have hqT := (Finset.mem_filter.mp hqS).1
      have hco : 0 < ((∏ k, i.removeNth q k : ℕ) : ℝ) := by
        exact_mod_cast Finset.prod_pos fun k _ =>
          zero_lt_one.trans_le (hpositive q hqT (i.succAbove k))
      have hsupport : (q i : ℝ) ≤ 64 * x / ((∏ k, i.removeNth q k : ℕ) : ℝ) := by
        rw [le_div_iff₀ hco]
        have heq : (q i : ℝ) * ((∏ k, i.removeNth q k : ℕ) : ℝ) =
            ((∏ k, q k : ℕ) : ℝ) := by exact_mod_cast Fin.mul_prod_removeNth i q
        rw [heq]
        exact (hboundary q hqS).1
      exact ⟨hlower q hqT, (hboundary q hqS).1,
        d.closed_coordinate_band i hi hid q
          (fun k => zero_lt_one.trans_le (hpositive q hqT k))
          (R d) _ hR0 hsupport hband⟩
    · intro r hr _hprod
      exact hwidth r hr
  have hcover : S ⊆ M.biUnion E := by
    intro q hq
    obtain ⟨d, hd, hband⟩ := (hboundary q hq).2
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hq, hband⟩⟩
  have hcard : (S.card : ℝ) = ∑ b ∈ D, ((U b).card : ℝ) := by
    have hc : S.card = ∑ b ∈ D, (U b).card := by
      calc
        _ = ∑ b ∈ D, (S.filter (fun q => label q = b)).card :=
          Finset.card_eq_sum_card_fiberwise (fun q hq => (Finset.mem_filter.mp hq).2)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b hb
          congr 1
          ext q
          by_cases heq : label q = b <;> simp [S, U, heq, hb]
    exact_mod_cast hc
  rw [← hcard]
  calc
    _ ≤ ∑ d ∈ M, ((E d).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ M, V := Finset.sum_le_sum hE
    _ = (M.card : ℝ) * V := by simp
    _ = _ := by dsimp [V]; ring

end

section

variable {arity : ℕ}
open Classical in
theorem central_small_prime_boolean_cut_coherent_log_saving (hArity : arity ≤ 3)
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M : Finset (MinorantSmallMonomialCut (arity + 1)), ∀ C : (Fin (arity + 1) → ℕ) → Prop,
      M.card ≤ 32 →
      (∀ d ∈ M, d.numerator.Nonempty ∧ Disjoint d.numerator d.denominator ∧
        d.numerator.card + d.denominator.card ≤ arity + 1 ∧ 0 < d.threshold) →
      let P : Finset ℕ :=
        (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
          ⌊x ^ ((9 : ℝ) / 10)⌋₊).filter Nat.Prime
      let T := Fintype.piFinset (fun _ : Fin (arity + 1) => P)
      (∀ p ∈ T, ∀ q ∈ T,
        (∀ d ∈ M,
          (if d.lower then
            if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
          else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
          (if d.lower then
            if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
          else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
        (C p ↔ C q)) →
      (∀ p ∈ T, C p →
        (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
        ∃ S : Finset (Fin (arity + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧
          x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
          ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000)) →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let F : ℕ →₀ ℂ :=
          ∑ p ∈ T, Finsupp.single (∏ i, p i) (if C p then 1 else 0)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness
              ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ j q))
        (∑ q ∈ Q, ‖fullDiscrepancy F q a‖) ≤ K * x / (Real.log x) ^ A := by
  intro A hA
  let τ : ℝ := σ - (1 / 2 - 40481 / 100000)
  have hτ : 0 < τ := sub_pos.mpr hσgap
  have hσ : 0 < σ := by linarith
  let θ : ℝ := 1 / 2 + 2 * sieveOmega
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by
    rcases hsource with ⟨_, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, hi, _, _⟩ <;>
      dsimp [θ] <;> nlinarith
  let D : ℝ := A + 20
  let E : ℝ := 4 * (D + 1)
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨Kb, Xb, hKb, hXb, hbox⟩ :=
    central_prime_box_typeII_coherent_log_saving hDeligne j (arity + 1) sieveOmega δ σ
      (9519 / 100000) 64 hω hδ hσ (by norm_num) (by norm_num) hsource
      (A + E) (by linarith)
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp
    (small_prime_geometric_central_scales hArity τ hτ)
  obtain ⟨Xs, hXs⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + 18)
      (by norm_num : (0 : ℝ) < 9519 / 50000)).eventuallyLE)
  let C0 : ℝ := 2 + Real.log 64
  let Cb : ℝ := 8 * (17 * 64) * (1023 + 1) * C0 ^ 16
  let K : ℝ := (6 : ℝ) ^ 4 * Kb + 32 * Cb
  have hC0 : 0 < C0 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 64)
    dsimp only [C0]
    linarith
  have hK : 0 < K := by dsimp only [K, Cb]; positivity
  refine ⟨K, max Xb (max Xc Xs), hK, hXb.trans (le_max_left _ _), ?_⟩
  intro x hx M C hMcard hM P T hboolean hsupport I hI a ha F Q
  have hxb : Xb ≤ x := (le_max_left _ _).trans hx
  have hxc : Xc ≤ x := (le_max_left Xc Xs).trans ((le_max_right _ _).trans hx)
  have hxs : Xs ≤ x := (le_max_right Xc Xs).trans ((le_max_right _ _).trans hx)
  have hx100 : Real.exp 100 ≤ x := hXb.trans hxb
  have hx0 : 0 < x := (Real.exp_pos 100).trans_le hx100
  have hx2 : 2 ≤ x := by
    have := Real.add_one_le_exp (100 : ℝ)
    linarith
  have hx1 : 1 ≤ x := by linarith
  have hxexp : Real.exp 1 ≤ x :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 100)).trans hx100
  have hlog100 : 100 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx100
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  let l : ℝ := Real.log x
  let h : ℝ := l ^ (-D)
  let bin (p : ℕ) := ⌊Real.logb (1 + h) (p : ℝ)⌋₊
  let label (p : Fin (arity + 1) → ℕ) : Fin (arity + 1) → ℕ := fun i => bin (p i)
  let B := T.image label
  let U (b : Fin (arity + 1) → ℕ) := T.filter (fun p => label p = b)
  let V := B.filter (fun b => ∃ p ∈ U b, C p)
  let W := V.filter (fun b => ¬∀ p ∈ U b, C p)
  let Fbox (b : Fin (arity + 1) → ℕ) : ℕ →₀ ℂ :=
    ∑ p ∈ U b, Finsupp.single (∏ i, p i) 1
  have hmesh := four_geometric_log_mesh_spec D x hD hxexp
  have hh : 0 < h := hmesh.1
  have hh1 : h ≤ 1 := hmesh.2.1
  have hhquarter : h ≤ 1 / 4 := by
    calc
      h ≤ l ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by dsimp only [D]; linarith)
      _ = 1 / l := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by dsimp only [l]; linarith)
  have hcardB : (B.card : ℝ) ≤ (6 : ℝ) ^ 4 * l ^ E :=
    small_prime_geometric_box_card_polylog hArity D x hD hxexp
  have hcardV : (V.card : ℝ) ≤ (6 : ℝ) ^ 4 * l ^ E :=
    (Nat.cast_le.mpr (Finset.card_filter_le B _)).trans hcardB
  have hBbound (b : Fin (arity + 1) → ℕ) (hb : b ∈ V) :
      (∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q a‖) ≤ Kb * x / l ^ (A + E) := by
    obtain ⟨p, hp, hCp⟩ := (Finset.mem_filter.mp hb).2
    have hpT := (Finset.mem_filter.mp hp).1
    have hlabel := (Finset.mem_filter.mp hp).2
    obtain ⟨hprod, S, hS, hSproper, hSlo, hShi⟩ := hsupport p hpT hCp
    let Lb (i : Fin (arity + 1)) : ℝ := max (x ^ ((9519 : ℝ) / 50000)) ((1 + h) ^ b i)
    let Rb (i : Fin (arity + 1)) : ℝ := min (x ^ ((9 : ℝ) / 10))
      ((⌈(1 + h) ^ (b i + 1)⌉₊ - 1 : ℕ) : ℝ)
    obtain ⟨R, Y, _hRS, hRne, hRproper, hY, hcuts, hYlo, hYhi, hNlo, hNhi⟩ :=
      hXc x hxc h hh hhquarter b p (Fintype.mem_piFinset.mp hpT)
        (fun i => congrFun hlabel i) hprod S hS hSproper
        (by simpa only [Nat.cast_prod] using hSlo)
        (by simpa only [Nat.cast_prod] using hShi)
    have hexponent : (40481 : ℝ) / 100000 - τ = 1 / 2 - σ := by
      dsimp only [τ]
      ring
    rw [hexponent] at hNlo
    have hU : U b = Fintype.piFinset (fun i : Fin (arity + 1) =>
        (Finset.Icc ⌈Lb i⌉₊ ⌊Rb i⌋₊).filter Nat.Prime) := by
      have hboxes := (finite_small_prime_box_cut_decomposition P bin C).1 b
      change U b = Fintype.piFinset
        (fun i : Fin (arity + 1) => P.filter (fun p => bin p = b i)) at hboxes
      rw [hboxes]
      congr 1
      funext i
      exact small_prime_geometric_bin_eq_closed_interval x h hx0 hh (b i)
    have hcoeff : (primeIntervalBoxAlgebra Lb Rb Finset.univ).coeff = Fbox b := by
      simpa only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Fbox, hU] using
        congrArg (fun f : MonoidAlgebra ℂ ℕ => f.coeff)
          (primeIntervalBoxAlgebra_univ_eq_tuple_sum Lb Rb)
    have hb' := hbox x hxb Y Lb Rb R hRne hRproper hY hcuts hYlo hYhi
      hNlo hNhi I hI a ha
    rw [hcoeff] at hb'
    exact hb'
  have hinterior :
      (∑ b ∈ V, ∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q a‖) ≤
        (6 : ℝ) ^ 4 * Kb * x / l ^ A := by
    calc
      _ ≤ ∑ b ∈ V, Kb * x / l ^ (A + E) := Finset.sum_le_sum hBbound
      _ = (V.card : ℝ) * (Kb * x / l ^ (A + E)) := by simp
      _ ≤ ((6 : ℝ) ^ 4 * l ^ E) * (Kb * x / l ^ (A + E)) :=
        mul_le_mul_of_nonneg_right hcardV (by positivity)
      _ = _ := by
        dsimp only [l]
        rw [Real.rpow_add hlog0]
        field_simp [(Real.rpow_pos_of_pos hlog0 A).ne',
          (Real.rpow_pos_of_pos hlog0 E).ne']
  have hW : W = B.filter
      (fun b => (∃ p ∈ U b, C p) ∧ ¬∀ p ∈ U b, C p) := by
    ext b
    simp only [W, V, Finset.mem_filter, and_assoc]
  have hmass : (∑ b ∈ W, ((U b).card : ℝ)) ≤
      (M.card : ℝ) * 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by
    rw [hW]
    apply boolean_small_monomial_mixed_geometric_box_card hArity x h hx2 hh hh1 M C hM hboolean
    intro p hp hCp
    exact (Nat.cast_le.mpr (Finset.mem_Icc.mp (hsupport p hp hCp).1).2).trans
      (Nat.floor_le (by positivity))
  have hQsub : Q ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ := Finset.filter_subset _ _
  clear_value P bin Q
  have hφsum : (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤ 4 * l ^ 2 := by
    let Q₀ := Finset.Icc 1 ⌊x ^ θ⌋₊
    have hq1 : 1 ≤ ⌊x ^ θ⌋₊ :=
      Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hx1 hθ0.le)
    have hqx : (⌊x ^ θ⌋₊ : ℝ) ≤ x :=
      (Nat.floor_le (Real.rpow_nonneg hx0.le θ)).trans
        (Real.rpow_le_self_of_one_le hx1 hθ1.le)
    have hlogQ : Real.log (⌊x ^ θ⌋₊ : ℝ) ≤ l :=
      Real.log_le_log (by exact_mod_cast zero_lt_one.trans_le hq1) hqx
    have hmoment : (∑ q ∈ Q₀, 1 / (q.totient : ℝ)) ≤
        (harmonic ⌊x ^ θ⌋₊ : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ q ∈ Q₀, (q.divisors.card : ℝ) / (q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
          have ht := div_totient_le_card_divisors q
          calc
            1 / (q.totient : ℝ) = ((q : ℝ) / (q.totient : ℝ)) / q := by
              field_simp [hq0.ne']
            _ ≤ _ := div_le_div_of_nonneg_right ht hq0.le
        _ ≤ ∑ q ∈ Q₀,
            (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) q : ℝ) / (q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
          have ht := card_divisors_pow_le_zeta_pow 1 q
            (Finset.mem_Icc.mp hq).1
          norm_num only [pow_one, pow_one] at ht
          exact_mod_cast ht
        _ ≤ _ := sum_zeta_pow_div_le_harmonic_pow 2 _
    have hH : (harmonic ⌊x ^ θ⌋₊ : ℝ) ≤ 2 * l := by
      have ht := (harmonic_le_one_add_log ⌊x ^ θ⌋₊).trans (add_le_add (le_refl 1) hlogQ)
      dsimp only [l] at *
      linarith
    have hsub : Q ⊆ Q₀ := hQsub
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)).trans
      (hmoment.trans ((pow_le_pow_left₀ (by unfold harmonic; positivity) hH 2).trans_eq
        (by ring)))
  have hsmallx : l ^ (A + 18) ≤ x ^ ((9519 : ℝ) / 50000) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), l] using hXs x hxs
  have hmassScaled : (∑ b ∈ W, ((U b).card : ℝ)) / 32 ≤
      17 * 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
    have hcount : (M.card : ℝ) ≤ 32 := by exact_mod_cast hMcard
    have hz : 0 ≤ 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by positivity
    nlinarith only [hmass, mul_le_mul_of_nonneg_right hcount hz, hz]
  have hboundary :
      2 * (∑ b ∈ W, ((U b).card : ℝ)) * (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤
        (32 * Cb) * x / l ^ A := by
    have hmassNonneg : 0 ≤ ∑ b ∈ W, ((U b).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hφNonneg : 0 ≤ ∑ q ∈ Q, 1 / (q.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
    have hb := minorant_boundary_log_arithmetic A x
      ((∑ b ∈ W, ((U b).card : ℝ)) / 32) (∑ q ∈ Q, 1 / (q.totient : ℝ))
      hA hxexp (div_nonneg hmassNonneg (by norm_num)) hφNonneg hmassScaled hφsum hsmallx
    calc
      _ = 32 * (2 * ((∑ b ∈ W, ((U b).card : ℝ)) / 32) *
          (∑ q ∈ Q, 1 / (q.totient : ℝ))) := by ring
      _ ≤ 32 * (Cb * x / l ^ A) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = _ := by ring
  have harith : (6 : ℝ) ^ 4 * Kb * x / l ^ A +
      (32 * Cb) * x / l ^ A = K * x / l ^ A := by
    dsimp only [K]
    ring
  have hcover := finite_small_prime_box_discrepancy_cover P bin C Q (fun _ => a)
  exact hcover.trans ((add_le_add hinterior hboundary).trans_eq harith)

end

section

variable {arity : ℕ}
open Classical in
theorem central_small_prime_boolean_cut_subpower_coherent_log_saving (hArity : arity ≤ 3)
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ M : Finset (MinorantSmallMonomialCut (arity + 1)), ∀ C : (Fin (arity + 1) → ℕ) → Prop,
      M.card ≤ 32 →
      (∀ d ∈ M, d.numerator.Nonempty ∧ Disjoint d.numerator d.denominator ∧
        d.numerator.card + d.denominator.card ≤ arity + 1 ∧ 0 < d.threshold) →
      let P : Finset ℕ :=
        (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
          ⌊x ^ ((9 : ℝ) / 10)⌋₊).filter Nat.Prime
      let T := Fintype.piFinset (fun _ : Fin (arity + 1) => P)
      (∀ p ∈ T, ∀ q ∈ T,
        (∀ d ∈ M,
          (if d.lower then
            if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
          else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
          (if d.lower then
            if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
          else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
        (C p ↔ C q)) →
      (∀ p ∈ T, C p →
        (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
        ∃ S : Finset (Fin (arity + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧
          x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
          ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000)) →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let F : ℕ →₀ ℂ :=
          ∑ p ∈ T, Finsupp.single (∏ i, p i) (if C p then 1 else 0)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖fullDiscrepancy F q a‖) ≤ K * x / (Real.log x) ^ A := by
  obtain ⟨r, hr, hretreat⟩ := central_typeII_parameter_retreat j sieveOmega δ σ hsource
  obtain ⟨Xr, hXr⟩ := eventually_atTop.mp
    (central_subpower_modulus_family_subset j sieveOmega δ r hr L0 hL0 hL0sub)
  intro A hA
  obtain ⟨K, Xp, hK, hXp, hp⟩ :=
    central_small_prime_boolean_cut_coherent_log_saving hArity hDeligne j (sieveOmega + r) (δ + r) σ
      (by linarith) (by linarith) hσgap hretreat A hA
  refine ⟨K, max Xp Xr, hK, hXp.trans (le_max_left _ _), ?_⟩
  intro x hx Y hY M C hMcard hM P T hboolean hsupport I hI a ha F Q
  have hxp : Xp ≤ x := (le_max_left _ _).trans hx
  have hxr : Xr ≤ x := (le_max_right _ _).trans hx
  have hsubset := hXr x hxr Y hY I
  have hbound := hp x hxp M C hMcard hM hboolean hsupport I hI a ha
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun q _ _ => norm_nonneg (fullDiscrepancy F q a))).trans hbound

end

open Classical in
theorem sourceLargeFirst_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let F : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          Finsupp.single n (sourceLargeFirst x n : ℂ)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖fullDiscrepancy F q a‖) ≤ K * x / (Real.log x) ^ A := by
  intro A hA
  obtain ⟨K, Xb, hK, hXb, hbound⟩ :=
    central_small_prime_boolean_cut_subpower_coherent_log_saving
      (arity := 1) (by norm_num) hDeligne j sieveOmega δ σ hω hδ hσgap hsource
      L0 hL0 hL0sub A hA
  obtain ⟨Xf, hXf⟩ := eventually_atTop.mp sourceLargeFirst_eventually_finsupp
  obtain ⟨Xc, hXc⟩ := eventually_atTop.mp sourceLargeFirst_eventually_compact_central
  refine ⟨K, max Xb (max Xf Xc), hK, hXb.trans (le_max_left _ _), ?_⟩
  intro x hx Y hY I hI a ha F Q
  have hxb : Xb ≤ x := (le_max_left _ _).trans hx
  have hxf : Xf ≤ x := (le_max_left Xf Xc).trans ((le_max_right _ _).trans hx)
  have hxc : Xc ≤ x := (le_max_right Xf Xc).trans ((le_max_right _ _).trans hx)
  have hx0 : 0 < x := (Real.exp_pos 100).trans_le (hXb.trans hxb)
  let P := (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
    ⌊x ^ ((9 : ℝ) / 10)⌋₊).filter Nat.Prime
  let T := Fintype.piFinset (fun _ : Fin 2 => P)
  let C (p : Fin 2 → ℕ) : Prop :=
    x ≤ ((∏ i, p i : ℕ) : ℝ) ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x ∧
      x ^ ((40481 : ℝ) / 100000) ≤ (p 0 : ℝ) ∧
      (p 0 : ℝ) < Real.sqrt (3 * x) ∧ p 0 ≤ p 1
  have hCdef : C = fun p =>
      x ≤ ((∏ i, p i : ℕ) : ℝ) ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x ∧
        x ^ ((40481 : ℝ) / 100000) ≤ (p 0 : ℝ) ∧
        (p 0 : ℝ) < Real.sqrt (3 * x) ∧ p 0 ≤ p 1 := rfl
  clear_value C
  obtain ⟨M, hMcard, hM, hboolean⟩ := sourceLargeFirst_small_monomial_representation x hx0
  have hpositive (p : Fin 2 → ℕ) (hp : p ∈ T) (i : Fin 2) : 0 < p i :=
    (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2.pos
  have hbooleanC : ∀ p ∈ T, ∀ q ∈ T,
      (∀ d ∈ M,
        (if d.lower then
          if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
        else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
        (if d.lower then
          if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
        else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
      (C p ↔ C q) := by
    intro p hp q hq ht
    rw [hCdef]
    exact hboolean p q (hpositive p hp) (hpositive q hq) ht
  have hsupport (p : Fin 2 → ℕ) (hp : p ∈ T) (hCp : C p) :
      (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
      ∃ S : Finset (Fin 2), S.Nonempty ∧ S ≠ Finset.univ ∧
        x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
        ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000) := by
    rw [hCdef] at hCp
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hCp.1,
      (Nat.le_floor_iff (by positivity : 0 ≤ 2 * x)).mpr hCp.2.1⟩, ?_⟩
    exact (hXc x hxc).2 p hp hCp.2.2.1 hCp.2.2.2.1
  have hFeq : F = ∑ p ∈ T,
      Finsupp.single (∏ i, p i) (if C p then (1 : ℂ) else 0) := by
    rw [hCdef]
    have h := hXf x hxf
    refine h.trans (Finset.sum_congr rfl ?_)
    intro p _hp
    apply congrArg (Finsupp.single (∏ i, p i))
    exact @ite_cond_congr ℂ _ _ inferInstance (Classical.propDecidable _) _ _ rfl
  have h := hbound x hxb Y hY M C hMcard hM hbooleanC hsupport I hI a ha
  rw [hFeq]
  exact h

open Classical in
theorem three_closed_mangoldt_box_eq_tuple_sum
    (A B t : Fin 3 → ℝ) (R : ℕ → Prop) :
    ((∏ i : Fin 3, (MonoidAlgebra.ofCoeff
      (minorantHBClosedMangoldt (A i) (B i) (t i)) : MonoidAlgebra ℂ ℕ)).coeff).filter R =
      ∑ p ∈ (Fintype.piFinset (fun i : Fin 3 => Finset.Icc ⌈A i⌉₊ ⌊B i⌋₊)).filter
        (fun p => R (∏ i, p i)),
        Finsupp.single (∏ i, p i)
          ((∏ i, ArithmeticFunction.vonMangoldt (p i) * (p i : ℝ) ^ (-(t i))) • (1 : ℂ)) := by
  unfold minorantHBClosedMangoldt
  rw [finite_product_sample_filter]
  apply Finset.sum_congr rfl
  intro p _hp
  congr 1
  simp only [Complex.real_smul, mul_one, Complex.ofReal_prod, Complex.ofReal_mul]
  apply Finset.prod_congr rfl
  intro i _hi
  exact mul_comm _ _

theorem three_closed_prime_box_mellin_transfer
    (η γ θ : ℝ) (hη : 0 < η) (hγ : 0 ≤ γ) (hθ : 0 < θ) (hθγ : θ < 1 - γ)
    (J : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ L U : Fin 3 → ℝ,
        (∀ i, x ^ η ≤ L i ∧ L i ≤ x ^ γ) →
        (∀ i, L i ≤ U i ∧ U i ≤ 2 * L i) →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ →
      ∀ a : ℕ → ℕ, (∀ q ∈ S, Nat.Coprime (a q) q) →
      ∀ B : ℝ,
        (∀ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) → (∀ i, t i ≤ 10) →
          (∑ q ∈ S, (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy
            (((∏ i : Fin 3, (MonoidAlgebra.ofCoeff
              (minorantHBClosedMangoldt (L i) (U i) (t i)) : MonoidAlgebra ℂ ℕ)).coeff).filter
                (fun n => n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊)) q (a q)‖) ≤ B) →
        (∑ q ∈ S, (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy
          ((primeIntervalBoxAlgebra L U Finset.univ).coeff.filter
            (fun n => n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊)) q (a q)‖) ≤
          1000 * B + K * x / (Real.log x) ^ A := by
  classical
  obtain ⟨K, X, hK, hX, htransfer⟩ :=
    three_prime_mellin_moduli_transfer η γ θ hη hγ hθ hθγ J 2 A (by norm_num) hA
  refine ⟨K, X, hK, hX, ?_⟩
  intro x hx L U hL hU S hS a ha B hraw
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le (hX.trans hx)
  let R : ℕ → Prop := fun n => n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
  let T := (Fintype.piFinset (fun i : Fin 3 => Finset.Icc ⌈L i⌉₊ ⌊U i⌋₊)).filter
    (fun p => R (∏ i, p i))
  have hT (p : Fin 3 → ℕ) (hp : p ∈ T) (i : Fin 3) :
      L i ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 2 * L i := by
    have hmem := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1 i)
    have hUpos : 0 ≤ U i := (Real.rpow_pos_of_pos hxpos η).le.trans
      ((hL i).1.trans (hU i).1)
    exact ⟨Nat.le_of_ceil_le hmem.1,
      ((Nat.cast_le.mpr hmem.2).trans (Nat.floor_le hUpos)).trans (hU i).2⟩
  have hprod (p : Fin 3 → ℕ) (hp : p ∈ T) : ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).2).2).trans
      (Nat.floor_le (by positivity))
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 10, ∀ u ∈ Set.Icc (0 : ℝ) 10,
      ∀ v ∈ Set.Icc (0 : ℝ) 10,
        (∑ q ∈ S, (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy
          (∑ p ∈ T, Finsupp.single (∏ j, p j)
            ((∏ j, ArithmeticFunction.vonMangoldt (p j) *
              (p j : ℝ) ^ (-(![t, u, v] j))) • (1 : ℂ))) q (a q)‖) ≤ B := by
    intro t ht u hu v hv
    have ht0 : ∀ i : Fin 3, 0 ≤ (![t, u, v] i : ℝ) := by
      simpa [Fin.forall_fin_succ] using And.intro ht.1 (And.intro hu.1 hv.1)
    have ht10 : ∀ i : Fin 3, (![t, u, v] i : ℝ) ≤ 10 := by
      simpa [Fin.forall_fin_succ] using And.intro ht.2 (And.intro hu.2 hv.2)
    have h := hraw ![t, u, v] ht0 ht10
    have heq :
        (((∏ i : Fin 3, (MonoidAlgebra.ofCoeff
          (minorantHBClosedMangoldt (L i) (U i) (![t, u, v] i)) :
            MonoidAlgebra ℂ ℕ)).coeff).filter
              (fun n => n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊)) =
          ∑ p ∈ T, Finsupp.single (∏ j, p j)
            ((∏ j, ArithmeticFunction.vonMangoldt (p j) *
              (p j : ℝ) ^ (-(![t, u, v] j))) • (1 : ℂ)) := by
      convert three_closed_mangoldt_box_eq_tuple_sum L U ![t, u, v] R
    rw [heq] at h
    exact h
  have h := htransfer x hx 1 (by norm_num) L hL S hS a ha T hT hprod
    (fun _ => (1 : ℂ)) (fun _ _ => by norm_num) B hM
  have heq : (primeIntervalBoxAlgebra L U Finset.univ).coeff.filter
      (fun n => n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) =
        ∑ p ∈ T, Finsupp.single (∏ i, p i)
          ((∏ i, if (p i).Prime then (1 : ℝ) else 0) • (1 : ℂ)) := by
    convert three_closed_prime_box_eq_tuple_sum L U R
  rw [heq]
  simpa only [R, T, mul_one] using h

open Classical in
theorem sourceT3_closed_prime_boxes_log_saving_of_deligne
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ (1 / 10 ^ 10 : ℝ))
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (density : ℕ) (hdensity : 1 ≤ density) (sieveOmega δ : ℝ)
    (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 12) (hδ : 0 < δ) :
    let a : ℝ := 40481 / 100000
    let ζ : ℝ := 1 - 1058 / 3125 - a
    let σclass : ℝ := 1 / 2 - a + τ
    let γ₀ : ℝ := 1058 / 3125 - τ
    ∀ σdist σIII : ℝ, σclass < σdist → σdist < 1 / 2 →
      1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σIII →
      σIII < 19 / 200 - τ →
      1 / 4 + 7 * sieveOmega + 2 * δ < γ₀ →
      ((density = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σdist < 1 ∧
          68 * sieveOmega + 14 * δ < 1) ∨
        (density = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧
          68 * sieveOmega + 14 * δ < 1) ∨
        (density = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
          48 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧
          64 * sieveOmega + 20 * δ + 2 * σdist < 1)) →
      ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
        ∀ x : ℝ, X ≤ x → ∀ L U : Fin 3 → ℝ,
          (∀ c, x ^ (ζ - τ / 10) ≤ L c) →
          (∀ c, L c ≤ U c ∧ U c ≤ 2 * L c) →
          (∀ c, U c ≤ x ^ (a + τ / 10)) →
        ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
        ∀ a₀ : ℕ, Nat.Coprime a₀ (∏ p ∈ I, p) →
          let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
            q ∣ (∏ p ∈ I, p) ∧
              Nonempty (DenseDivisibilityWitness
                ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q))
          (∑ q ∈ Q, ‖PrimeGap186.fullDiscrepancy
            ((primeIntervalBoxAlgebra L U Finset.univ).coeff.filter
              (fun n : ℕ => n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊)) q a₀‖) ≤
            K * x / (Real.log x) ^ A := by
  intro a ζ σclass γ₀ σdist σIII hσσ hσhalf hIIIlo hIIIhi hgap hdist A hA
  obtain ⟨Dr, hDr, Kr, Xr, hKr, hXr, hradial⟩ :=
    minorantHB_three_radial_error_moduli_log_saving A hA 0
  obtain ⟨Do, hDo, Ko, Xo, hKo, hXo, horiginal⟩ :=
    minorantHB_three_original_boundary_moduli_log_saving 0 A hA
  let D : ℕ := max Dr Do
  have hD : 1 ≤ D := hDr.trans (le_max_left _ _)
  obtain ⟨Ks, Xs, hKs, hXs, hselected⟩ :=
    sourceT3_selected_boxes_log_saving_of_deligne τ hτ hτsmall
      hDeligne density hdensity D hD sieveOmega δ hω hωupper hδ
      σdist σIII hσσ hσhalf hIIIlo hIIIhi hgap hdist A hA
  obtain ⟨Km, Xm, hKm, hXm, hmellin⟩ :=
    three_closed_prime_box_mellin_transfer (1 / 4) (41 / 100) (53 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 A hA
  let Kraw : ℝ := Ks + Kr + Ko
  let X : ℝ := max (max Xr Xo) (max Xs Xm)
  refine ⟨1000 * Kraw + Km, X, ?_, ?_, ?_⟩
  · dsimp only [Kraw]
    positivity
  · exact hXr.trans ((le_max_left Xr Xo).trans (le_max_left _ _))
  intro x hx L U hLwide hLU hUwide I hI a₀ ha₀ Q
  have hxr : Xr ≤ x := ((le_max_left Xr Xo).trans (le_max_left _ _)).trans hx
  have hxo : Xo ≤ x := ((le_max_right Xr Xo).trans (le_max_left _ _)).trans hx
  have hxs : Xs ≤ x := ((le_max_left Xs Xm).trans (le_max_right _ _)).trans hx
  have hxm : Xm ≤ x := ((le_max_right Xs Xm).trans (le_max_right _ _)).trans hx
  have hxexp : Real.exp 1 ≤ x := hXr.trans hxr
  have hxone : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hxexp
  have hxpos : 0 < x := zero_lt_one.trans hxone
  have hlogpos : 0 < Real.log x := Real.log_pos hxone
  have hscale (c : Fin 3) :
      x ^ ((1 : ℝ) / 4) ≤ L c ∧ L c ≤ x ^ ((41 : ℝ) / 100) := by
    refine ⟨?_, (hLU c).1.trans ((hUwide c).trans ?_)⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hxone.le
        (by dsimp only [ζ, a]; linarith only [hτ, hτsmall])).trans (hLwide c)
    · exact Real.rpow_le_rpow_of_exponent_le hxone.le (by
        dsimp only [a]
        linarith only [hτ, hτsmall])
  have hLone (c : Fin 3) : 1 ≤ L c :=
    (Real.one_le_rpow hxone.le (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans (hscale c).1
  have hθ : (1 / 2 : ℝ) + 2 * sieveOmega ≤ 53 / 100 := by
    have hγ : γ₀ < (339 : ℝ) / 1000 := by dsimp only [γ₀]; linarith only [hτ, hτsmall]
    linarith only [hgap, hδ, hγ]
  have hQ : Q ⊆ Finset.Icc 1 ⌊x ^ ((53 : ℝ) / 100)⌋₊ := by
    intro q hq
    obtain ⟨hrange, _hdvd, _hdd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqone, hqhi⟩ := Finset.mem_Icc.mp hrange
    exact Finset.mem_Icc.mpr ⟨hqone, hqhi.trans
      (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hxone.le hθ))⟩
  have hcop (q : ℕ) (hq : q ∈ Q) : Nat.Coprime a₀ q :=
    Nat.Coprime.of_dvd_right (Finset.mem_filter.mp hq).2.1 ha₀
  have hmask (n : ℕ) :
      (x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) ↔ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ := by
    rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * x)]
  have hfilter (f : ℕ →₀ ℂ) :
      f.filter (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) =
        f.filter (fun n : ℕ => n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) := by
    ext n
    simp only [Finsupp.filter_apply, hmask]
  have hraw (t : Fin 3 → ℝ) (ht : ∀ c, 0 ≤ t c) (htten : ∀ c, t c ≤ 10) :
      (∑ q ∈ Q, (q.divisors.card : ℝ) ^ 0 * ‖fullDiscrepancy
        (((∏ c : Fin 3, (MonoidAlgebra.ofCoeff
          (minorantHBClosedMangoldt (L c) (U c) (t c)) : MonoidAlgebra ℂ ℕ)).coeff).filter
            (fun n : ℕ => n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊)) q a₀‖) ≤
          Kraw * x / (Real.log x) ^ A := by
    let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
    let Uhb : ℝ := x ^ ((9 : ℝ) / 100)
    let boxes (r : Fin 3 → Fin 5) :=
      Fintype.piFinset (fun c : Fin 3 => minorantHBBoxes ((r c).val + 1) (L c) (U c) Θ)
    let β (r : Fin 3 → Fin 5)
        (ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ) : ℕ →₀ ℂ :=
      (∏ s : Σ c : Fin 3, Fin (2 * ((r c).val + 1)),
        minorantHBLocalizedSlot ((r s.1).val + 1) Uhb Θ (t s.1) (ν s.1) s.2).coeff
    let P (r : Fin 3 → Fin 5)
        (ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ) : ℝ :=
      ∏ s : Σ c : Fin 3, Fin (2 * ((r c).val + 1)), Θ ^ ν s.1 s.2
    let selected : ℕ →₀ ℂ :=
      ∑ r : Fin 3 → Fin 5,
        (∏ c : Fin 3,
          (((-1 : ℝ) ^ (r c).val * ((5 : ℕ).choose ((r c).val + 1) : ℝ) : ℝ) : ℂ)) •
            ∑ ν ∈ (boxes r).filter
              (fun ν => x * Θ ^ 30 ≤ P r ν ∧ P r ν * Θ ^ 30 ≤ 2 * x), β r ν
    let G : ℕ →₀ ℂ :=
      (∏ c : Fin 3, (MonoidAlgebra.ofCoeff
        (minorantHBUnmaskedFive (L c) (U c) Uhb Θ (t c)) : MonoidAlgebra ℂ ℕ)).coeff
    let F : ℕ →₀ ℂ :=
      (∏ c : Fin 3, (MonoidAlgebra.ofCoeff
        (minorantHBClosedMangoldt (L c) (U c) (t c)) : MonoidAlgebra ℂ ℕ)).coeff
    let R : ℕ →₀ ℂ :=
      G.filter (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) - selected
    let E : ℕ →₀ ℂ :=
      (G - F).filter (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
    have hs : (∑ q ∈ Q, ‖fullDiscrepancy selected q a₀‖) ≤
        Ks * x / (Real.log x) ^ A :=
      hselected x hxs t ht htten L U hLwide (fun c => (hLU c).1) hUwide I hI a₀ ha₀
    have hr : (∑ q ∈ Q, ‖fullDiscrepancy R q a₀‖) ≤
        Kr * x / (Real.log x) ^ A := by
      simpa only [pow_zero, one_mul] using
        hradial x hxr D (le_max_left Dr Do) L U t Uhb hLone
          (fun c => (hLU c).1) ht htten Q hQ (fun _ => a₀) hcop
    have he : (∑ q ∈ Q, ‖fullDiscrepancy E q a₀‖) ≤
        Ko * x / (Real.log x) ^ A := by
      simpa only [pow_zero, one_mul] using
        horiginal x hxo D (le_max_right Dr Do) L L U t hscale
          (fun c => ⟨le_rfl, (hLU c).1, (hLU c).2⟩)
          (fun c => ⟨ht c, htten c⟩) Q hQ (fun _ => a₀) hcop
    have hF : F.filter (fun n : ℕ => n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) =
        selected + R - E := by
      rw [← hfilter F]
      dsimp only [R, E]
      rw [Finsupp.filter_sub]
      abel
    let kernel : ℕ → ℕ → ℂ := fun q n =>
      (if n % q = a₀ % q then 1 else 0) -
        (if Nat.Coprime n q then 1 else 0) / (q.totient : ℂ)
    have hfull (f : ℕ →₀ ℂ) (q : ℕ) :
        fullDiscrepancy f q a₀ = f.sum (fun n z => z * kernel q n) := by
      change fullDiscrepancy f q a₀ = ∑ n ∈ f.support, f n * kernel q n
      simp only [fullDiscrepancy, progressionMass, reducedMass, kernel,
        div_eq_mul_inv, mul_sub, mul_ite, ite_mul, one_mul, mul_one,
        zero_mul, mul_zero, Finset.sum_sub_distrib, Finset.sum_mul]
    have hlinear (q : ℕ) :
        fullDiscrepancy (F.filter (fun n : ℕ => n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊)) q a₀ =
          fullDiscrepancy selected q a₀ + fullDiscrepancy R q a₀ -
            fullDiscrepancy E q a₀ := by
      rw [hF]
      simp only [hfull]
      rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _),
        Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    simp only [pow_zero, one_mul]
    change (∑ q ∈ Q, ‖fullDiscrepancy
      (F.filter (fun n : ℕ => n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊)) q a₀‖) ≤ _
    calc
      _ ≤ ∑ q ∈ Q, (‖fullDiscrepancy selected q a₀‖ +
          ‖fullDiscrepancy R q a₀‖ + ‖fullDiscrepancy E q a₀‖) := by
        apply Finset.sum_le_sum
        intro q _hq
        rw [hlinear]
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ Ks * x / (Real.log x) ^ A + Kr * x / (Real.log x) ^ A +
          Ko * x / (Real.log x) ^ A := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        exact add_le_add (add_le_add hs hr) he
      _ = Kraw * x / (Real.log x) ^ A := by dsimp only [Kraw]; ring
  have hprime := hmellin x hxm L U hscale hLU Q hQ (fun _ => a₀) hcop
    (Kraw * x / (Real.log x) ^ A) hraw
  simp only [pow_zero, one_mul] at hprime
  calc
    _ ≤ 1000 * (Kraw * x / (Real.log x) ^ A) + Km * x / (Real.log x) ^ A := hprime
    _ = (1000 * Kraw + Km) * x / (Real.log x) ^ A := by ring

open Classical in
theorem sourceT3_selected_dense_log_saving_of_deligne
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ (1 / 10 ^ 10 : ℝ))
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (density : ℕ) (hdensity : 1 ≤ density) (sieveOmega δ : ℝ)
    (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 12) (hδ : 0 < δ) :
    let a : ℝ := 40481 / 100000
    let _ζ : ℝ := 1 - 1058 / 3125 - a
    let σclass : ℝ := 1 / 2 - a + τ
    let γ₀ : ℝ := 1058 / 3125 - τ
    ∀ σdist σIII : ℝ, σclass < σdist → σdist < 1 / 2 →
      1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σIII →
      σIII < 19 / 200 - τ →
      1 / 4 + 7 * sieveOmega + 2 * δ < γ₀ →
      ((density = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σdist < 1 ∧
          68 * sieveOmega + 14 * δ < 1) ∨
        (density = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧
          68 * sieveOmega + 14 * δ < 1) ∨
        (density = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
          48 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧
          64 * sieveOmega + 20 * δ + 2 * σdist < 1)) →
      ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
        ∀ x : ℝ, X ≤ x →
        ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
        ∀ a₀ : ℕ, Nat.Coprime a₀ (∏ p ∈ I, p) →
          let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
            q ∣ (∏ p ∈ I, p) ∧
              Nonempty (DenseDivisibilityWitness
                ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q))
          let F : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n (sourceT3 x n : ℂ)
          (∑ q ∈ Q, ‖fullDiscrepancy F q a₀‖) ≤ K * x / (Real.log x) ^ A := by
  intro a _ζ σclass γ₀ σdist σIII hσclass hσdist hσIIIlo hσIIIhi hsmooth hsource A hA
  let θ : ℝ := 1 / 2 + 2 * sieveOmega
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  let D : ℝ := A + 20
  let E : ℝ := 4 * (D + 1)
  have hD : 0 ≤ D := by dsimp only [D]; linarith
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  obtain ⟨Kb, Xb, hKb, _hXb, hbox⟩ :=
    sourceT3_closed_prime_boxes_log_saving_of_deligne τ hτ hτsmall
      hDeligne density hdensity sieveOmega δ
      hω hωupper hδ σdist σIII hσclass hσdist hσIIIlo hσIIIhi hsmooth hsource
      (A + E) (by linarith)
  obtain ⟨Xn, _hXn, hnearby⟩ := sourceT3_nearby_original_box_bounds τ hτ hτsmall
  obtain ⟨Xf, _hXf, hcompact⟩ := sourceT3_eventually_compact_prime_finsupp
  obtain ⟨Xs, hXs⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + 18)
      (by norm_num : (0 : ℝ) < 9519 / 50000)).eventuallyLE)
  let C0 : ℝ := 2 + Real.log 64
  let Cb : ℝ := 8 * (17 * 64) * (1023 + 1) * C0 ^ 16
  let K : ℝ := (6 : ℝ) ^ 4 * Kb + 32 * Cb
  have hC0 : 0 < C0 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 64)
    dsimp only [C0]
    linarith
  have hK : 0 < K := by dsimp only [K, Cb]; positivity
  refine ⟨K, max (Real.exp 100) (max Xb (max Xn (max Xf Xs))),
    hK, le_max_left _ _, ?_⟩
  intro x hx I hI a₀ ha Q F
  have hx100 : Real.exp 100 ≤ x := (le_max_left _ _).trans hx
  have htail : max Xb (max Xn (max Xf Xs)) ≤ x := (le_max_right _ _).trans hx
  have hxb : Xb ≤ x := (le_max_left _ _).trans htail
  have hxn : Xn ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans htail)
  have hxtail : max Xf Xs ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans htail)
  have hxf : Xf ≤ x := (le_max_left _ _).trans hxtail
  have hxs : Xs ≤ x := (le_max_right _ _).trans hxtail
  have hx0 : 0 < x := (Real.exp_pos 100).trans_le hx100
  have hx2 : 2 ≤ x := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hx1 : 1 ≤ x := by linarith
  have hxgt : 1 < x := by linarith
  have hxexp : Real.exp 1 ≤ x :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 100)).trans hx100
  have hlog100 : 100 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx100
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  let P := (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
    ⌊x ^ ((9 : ℝ) / 10)⌋₊).filter Nat.Prime
  let T := Fintype.piFinset (fun _ : Fin 3 => P)
  let N := Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
  let R (n : ℕ) : Prop := n ∈ N
  have hRdef : R = fun n => n ∈ N := rfl
  clear_value R
  let C (p : Fin 3 → ℕ) : Prop :=
    (∏ i, p i) ∈ N ∧ sourceT3ExponentMask (fun i => Real.logb x (p i : ℝ)) = true
  have hCdef : C = fun p =>
      (∏ i, p i) ∈ N ∧ sourceT3ExponentMask (fun i => Real.logb x (p i : ℝ)) = true := rfl
  clear_value C
  let M := sourceT3MonomialCuts x
  have hMcard : M.card ≤ 32 := sourceT3MonomialCuts_card_le x
  have hM := sourceT3MonomialCuts_data x hx0
  have hprime (p : Fin 3 → ℕ) (hp : p ∈ T) (i : Fin 3) : (p i).Prime :=
    (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2
  have hboolean : ∀ p ∈ T, ∀ q ∈ T,
      (∀ d ∈ M,
        (if d.lower then
          if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
        else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
        (if d.lower then
          if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
        else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
      (C p ↔ C q) := by
    intro p hp q hq ht
    rw [hCdef]
    exact sourceT3MonomialCuts_boolean x hxgt p q
      (fun i => (hprime p hp i).pos) (fun i => (hprime q hq i).pos) ht
  have hCR (p : Fin 3 → ℕ) (_hp : p ∈ T) (hCp : C p) : R (∏ i, p i) := by
    rw [hRdef]
    rw [hCdef] at hCp
    exact hCp.1
  have hF : F = ∑ p ∈ T,
      Finsupp.single (∏ i, p i) (if C p then (1 : ℂ) else 0) := by
    rw [hCdef]
    refine (hcompact x hxf).trans (Finset.sum_congr rfl ?_)
    intro p _hp
    apply congrArg (Finsupp.single (∏ i, p i))
    exact @ite_cond_congr ℂ _ _ inferInstance (Classical.propDecidable _) _ _ rfl
  rw [hF]
  let l : ℝ := Real.log x
  let h : ℝ := l ^ (-D)
  let bin (p : ℕ) := ⌊Real.logb (1 + h) (p : ℝ)⌋₊
  let label (p : Fin 3 → ℕ) : Fin 3 → ℕ := fun i => bin (p i)
  let B := T.image label
  let U (b : Fin 3 → ℕ) := T.filter (fun p => label p = b)
  let V := B.filter (fun b => ∃ p ∈ U b, C p)
  let W := V.filter (fun b => ¬∀ p ∈ U b, C p)
  let Fbox (b : Fin 3 → ℕ) : ℕ →₀ ℂ :=
    ∑ p ∈ U b, Finsupp.single (∏ i, p i) (if R (∏ i, p i) then 1 else 0)
  have hmesh := four_geometric_log_mesh_spec D x hD hxexp
  have hh : 0 < h := hmesh.1
  have hh1 : h ≤ 1 := hmesh.2.1
  have hcardB : (B.card : ℝ) ≤ (6 : ℝ) ^ 4 * l ^ E :=
    small_prime_geometric_box_card_polylog (arity := 2) (by decide) D x hD hxexp
  have hcardV : (V.card : ℝ) ≤ (6 : ℝ) ^ 4 * l ^ E :=
    (Nat.cast_le.mpr (Finset.card_filter_le B _)).trans hcardB
  have hBbound (b : Fin 3 → ℕ) (hb : b ∈ V) :
      (∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q a₀‖) ≤ Kb * x / l ^ (A + E) := by
    obtain ⟨p, hp, hCp⟩ := (Finset.mem_filter.mp hb).2
    have hpT := (Finset.mem_filter.mp hp).1
    have hlabel := (Finset.mem_filter.mp hp).2
    have hCp' := hCp
    rw [hCdef] at hCp'
    let Lb (i : Fin 3) : ℝ := max (x ^ ((9519 : ℝ) / 50000)) ((1 + h) ^ b i)
    let Rb (i : Fin 3) : ℝ := min (x ^ ((9 : ℝ) / 10))
      ((⌈(1 + h) ^ (b i + 1)⌉₊ - 1 : ℕ) : ℝ)
    have hscales := small_prime_geometric_active_scales (arity := 2) (by decide)
      x h hx2 hh hh1 b p (Fintype.mem_piFinset.mp hpT)
        (fun i => congrFun hlabel i) hCp'.1
    have hU : U b = Fintype.piFinset (fun i : Fin 3 =>
        (Finset.Icc ⌈Lb i⌉₊ ⌊Rb i⌋₊).filter Nat.Prime) := by
      have hboxes := (finite_small_prime_box_cut_decomposition P bin C).1 b
      change U b = Fintype.piFinset
        (fun i : Fin 3 => P.filter (fun p => bin p = b i)) at hboxes
      rw [hboxes]
      congr 1
      funext i
      exact small_prime_geometric_bin_eq_closed_interval x h hx0 hh (b i)
    have hpLU (i : Fin 3) : Lb i ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ Rb i ∧ Rb i ≤ 2 * Lb i := by
      have hpbox : p ∈ Fintype.piFinset (fun i : Fin 3 =>
          (Finset.Icc ⌈Lb i⌉₊ ⌊Rb i⌋₊).filter Nat.Prime) := hU ▸ hp
      have hpi := Finset.mem_Icc.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hpbox i)).1
      have hRb : 0 ≤ Rb i := le_min (Real.rpow_nonneg hx0.le _) (Nat.cast_nonneg _)
      exact ⟨Nat.ceil_le.mp hpi.1, (Nat.le_floor_iff hRb).mp hpi.2,
        (hscales.1 i).2.2⟩
    have hprod : ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x :=
      (Nat.le_floor_iff (by positivity : 0 ≤ 2 * x)).mp (Finset.mem_Icc.mp hCp'.1).2
    have hwide := hnearby x hxn p (hprime p hpT) hprod hCp'.2 Lb Rb hpLU
    have hcoeff : ((primeIntervalBoxAlgebra Lb Rb Finset.univ).coeff.filter R) = Fbox b := by
      have hbase : (primeIntervalBoxAlgebra Lb Rb Finset.univ).coeff =
          ∑ p ∈ U b, Finsupp.single (∏ i, p i) (1 : ℂ) := by
        simpa only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, hU] using
          congrArg (fun f : MonoidAlgebra ℂ ℕ => f.coeff)
            (primeIntervalBoxAlgebra_univ_eq_tuple_sum Lb Rb)
      rw [hbase, Finsupp.filter_sum]
      apply Finset.sum_congr rfl
      intro q _hq
      by_cases hr : R (∏ i, q i)
      · rw [Finsupp.filter_single_of_pos R hr, ite_eq_left hr]
      · rw [Finsupp.filter_single_of_neg R hr, ite_eq_right hr, Finsupp.single_zero]
    have hb' := hbox x hxb Lb Rb (fun i => (hwide i).1)
      (fun i => ⟨(hscales.1 i).2.1, (hscales.1 i).2.2⟩)
      (fun i => (hwide i).2.1) I hI a₀ ha
    change (∑ q ∈ Q, ‖fullDiscrepancy
      ((primeIntervalBoxAlgebra Lb Rb Finset.univ).coeff.filter (fun n => n ∈ N)) q a₀‖) ≤ _ at hb'
    have hcoeffN :
        ((primeIntervalBoxAlgebra Lb Rb Finset.univ).coeff.filter (fun n => n ∈ N)) =
          Fbox b := by
      simpa only [hRdef] using hcoeff
    rw [hcoeffN] at hb'
    exact hb'
  have hinterior :
      (∑ b ∈ V, ∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q a₀‖) ≤
        (6 : ℝ) ^ 4 * Kb * x / l ^ A := by
    calc
      _ ≤ ∑ b ∈ V, Kb * x / l ^ (A + E) := Finset.sum_le_sum hBbound
      _ = (V.card : ℝ) * (Kb * x / l ^ (A + E)) := by simp
      _ ≤ ((6 : ℝ) ^ 4 * l ^ E) * (Kb * x / l ^ (A + E)) :=
        mul_le_mul_of_nonneg_right hcardV (by positivity)
      _ = _ := by
        dsimp only [l]
        rw [Real.rpow_add hlog0]
        field_simp [(Real.rpow_pos_of_pos hlog0 A).ne',
          (Real.rpow_pos_of_pos hlog0 E).ne']
  have hW : W = B.filter
      (fun b => (∃ p ∈ U b, C p) ∧ ¬∀ p ∈ U b, C p) := by
    ext b
    simp only [W, V, Finset.mem_filter, and_assoc]
  have hmass : (∑ b ∈ W, ((U b).card : ℝ)) ≤
      (M.card : ℝ) * 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by
    rw [hW]
    apply boolean_small_monomial_mixed_geometric_box_card
      (arity := 2) (by decide) x h hx2 hh hh1 M C hM hboolean
    intro p hp hCp
    have hN := hCR p hp hCp
    rw [hRdef] at hN
    exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hN).2).trans
      (Nat.floor_le (by positivity))
  have hQsub : Q ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ := Finset.filter_subset _ _
  clear_value P bin Q
  have hφsum : (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤ 4 * l ^ 2 := by
    let Q₀ := Finset.Icc 1 ⌊x ^ θ⌋₊
    have hq1 : 1 ≤ ⌊x ^ θ⌋₊ :=
      Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hx1 hθ0.le)
    have hqx : (⌊x ^ θ⌋₊ : ℝ) ≤ x :=
      (Nat.floor_le (Real.rpow_nonneg hx0.le θ)).trans
        (Real.rpow_le_self_of_one_le hx1 hθ1.le)
    have hlogQ : Real.log (⌊x ^ θ⌋₊ : ℝ) ≤ l :=
      Real.log_le_log (by exact_mod_cast zero_lt_one.trans_le hq1) hqx
    have hmoment : (∑ q ∈ Q₀, 1 / (q.totient : ℝ)) ≤
        (harmonic ⌊x ^ θ⌋₊ : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ q ∈ Q₀, (q.divisors.card : ℝ) / (q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
          have ht := div_totient_le_card_divisors q
          calc
            1 / (q.totient : ℝ) = ((q : ℝ) / (q.totient : ℝ)) / q := by
              field_simp [hq0.ne']
            _ ≤ _ := div_le_div_of_nonneg_right ht hq0.le
        _ ≤ ∑ q ∈ Q₀,
            (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) q : ℝ) / (q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
          have ht := card_divisors_pow_le_zeta_pow 1 q
            (Finset.mem_Icc.mp hq).1
          norm_num only [pow_one, pow_one] at ht
          exact_mod_cast ht
        _ ≤ _ := sum_zeta_pow_div_le_harmonic_pow 2 _
    have hH : (harmonic ⌊x ^ θ⌋₊ : ℝ) ≤ 2 * l := by
      have ht := (harmonic_le_one_add_log ⌊x ^ θ⌋₊).trans (add_le_add (le_refl 1) hlogQ)
      dsimp only [l] at *
      linarith
    have hsub : Q ⊆ Q₀ := hQsub
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)).trans
      (hmoment.trans ((pow_le_pow_left₀ (by unfold harmonic; positivity) hH 2).trans_eq
        (by ring)))
  have hsmallx : l ^ (A + 18) ≤ x ^ ((9519 : ℝ) / 50000) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), l] using hXs x hxs
  have hmassScaled : (∑ b ∈ W, ((U b).card : ℝ)) / 32 ≤
      17 * 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
    have hcount : (M.card : ℝ) ≤ 32 := by exact_mod_cast hMcard
    have hz : 0 ≤ 64 * (1023 * h * x + x ^ (1 - (9519 : ℝ) / 50000)) *
        (1 + Real.log (64 * x)) ^ 16 := by positivity
    nlinarith only [hmass, mul_le_mul_of_nonneg_right hcount hz, hz]
  have hboundary :
      2 * (∑ b ∈ W, ((U b).card : ℝ)) * (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤
        (32 * Cb) * x / l ^ A := by
    have hmassNonneg : 0 ≤ ∑ b ∈ W, ((U b).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hφNonneg : 0 ≤ ∑ q ∈ Q, 1 / (q.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
    have hb := minorant_boundary_log_arithmetic A x
      ((∑ b ∈ W, ((U b).card : ℝ)) / 32) (∑ q ∈ Q, 1 / (q.totient : ℝ))
      hA hxexp (div_nonneg hmassNonneg (by norm_num)) hφNonneg hmassScaled hφsum hsmallx
    calc
      _ = 32 * (2 * ((∑ b ∈ W, ((U b).card : ℝ)) / 32) *
          (∑ q ∈ Q, 1 / (q.totient : ℝ))) := by ring
      _ ≤ 32 * (Cb * x / l ^ A) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = _ := by ring
  have harith : (6 : ℝ) ^ 4 * Kb * x / l ^ A +
      (32 * Cb) * x / l ^ A = K * x / l ^ A := by
    dsimp only [K]
    ring
  have hcover := finite_small_prime_box_relative_discrepancy_cover
    (arity := 2) P bin C R hCR Q (fun _ => a₀)
  exact hcover.trans ((add_le_add hinterior hboundary).trans_eq harith)

open Classical in
theorem sourceT3_lower_dense_log_saving_of_deligne
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ (1 / 10 ^ 10 : ℝ))
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : Fin 2) (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega <
      59519 / 100000 - τ)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ <
      1058 / 3125 - τ)
    (hI : if j = 0 then
      54 * sieveOmega + 15 * δ + 5 * (1 / 2 - 40481 / 100000 + τ) < 1
      else
      56 * sieveOmega + 16 * δ + 4 * (1 / 2 - 40481 / 100000 + τ) < 1)
    (hII : 68 * sieveOmega + 14 * δ < 1)
    (hthree : (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 <
      19 / 200 - τ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let ρx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((sourceT3 x n : ℝ) : ℂ)
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness
                Y (j.val + 1) q))
        (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤
          K * x / (Real.log x) ^ A := by
  let σ : ℝ := 1 / 2 - 40481 / 100000 + τ
  have hsource :
      ((j.val + 1) = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      ((j.val + 1) = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      ((j.val + 1) = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1) := by
    fin_cases j
    · left
      exact ⟨rfl, by simpa [σ] using hI, hII⟩
    · right
      left
      exact ⟨rfl, by simpa [σ] using hI, hII⟩
  have hthree' : (1 / 18 : ℝ) + 28 / 9 * sieveOmega + 2 / 9 * δ <
      19 / 200 - τ := by linarith only [hthree]
  obtain ⟨ω', δ', σdist, σIII, _hωretreat, _hδretreat, hω', hωupper, hδ',
    hσclass, hσhalf, hσIIIlo, hσIIIhi, _hlevel', hsmooth', hsource', hfamily⟩ :=
    sourceT3_scalar_retreat τ hτ hτsmall
      (j.val + 1) sieveOmega δ hω hδ hlevel hsmooth hthree' hsource
      L0 hL0 hL0sub
  obtain ⟨Xr, hXr⟩ := eventually_atTop.mp hfamily
  intro A hA
  obtain ⟨K, Xb, hK, hXb, hb⟩ :=
    sourceT3_selected_dense_log_saving_of_deligne τ hτ hτsmall
      hDeligne (j.val + 1) (by omega) ω' δ'
      hω' hωupper hδ' σdist σIII hσclass hσhalf hσIIIlo hσIIIhi hsmooth' hsource' A hA
  refine ⟨K, max Xb Xr, hK, ?_, ?_⟩
  · exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 100)).trans_le
      (hXb.trans (le_max_left _ _))
  · intro x hx Y hY I hIprime a₀ ha F Q
    have hxb : Xb ≤ x := (le_max_left _ _).trans hx
    have hxr : Xr ≤ x := (le_max_right _ _).trans hx
    have hsubset := (hXr x hxr).2.2 Y hY I
    have h := hb x hxb I hIprime a₀ ha
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun q _ _ => norm_nonneg (fullDiscrepancy F q a₀))).trans h

open Classical in
theorem sourceT3_triply_dense_log_saving_of_deligne
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ (1 / 10 ^ 10 : ℝ))
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega <
      59519 / 100000 - τ)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ <
      1058 / 3125 - τ)
    (hI : 72 * sieveOmega + 24 * δ < 1)
    (hII : (1 / 4 : ℝ) + 12 * sieveOmega + 4 * δ <
      40481 / 100000 - τ)
    (hIII : 32 * sieveOmega + 10 * δ <
      40481 / 100000 - τ)
    (hthree : (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 <
      19 / 200 - τ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let ρx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((sourceT3 x n : ℝ) : ℂ)
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness Y 3 q))
        (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤
          K * x / (Real.log x) ^ A := by
  let σ : ℝ := 1 / 2 - 40481 / 100000 + τ
  have hsource :
      (3 = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (3 = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (3 = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1) := by
    right
    right
    refine ⟨rfl, hI, ?_, ?_⟩
    · dsimp only [σ]
      linarith
    · dsimp only [σ]
      linarith
  have hthree' : (1 / 18 : ℝ) + 28 / 9 * sieveOmega + 2 / 9 * δ <
      19 / 200 - τ := by linarith only [hthree]
  obtain ⟨ω', δ', σdist, σIII, _hωretreat, _hδretreat, hω', hωupper, hδ',
    hσclass, hσhalf, hσIIIlo, hσIIIhi, _hlevel', hsmooth', hsource', hfamily⟩ :=
    sourceT3_scalar_retreat τ hτ hτsmall 3 sieveOmega δ hω hδ hlevel hsmooth hthree' hsource
      L0 hL0 hL0sub
  obtain ⟨Xr, hXr⟩ := eventually_atTop.mp hfamily
  intro A hA
  obtain ⟨K, Xb, hK, hXb, hb⟩ :=
    sourceT3_selected_dense_log_saving_of_deligne τ hτ hτsmall
      hDeligne 3 (by omega) ω' δ'
      hω' hωupper hδ' σdist σIII hσclass hσhalf hσIIIlo hσIIIhi hsmooth' hsource' A hA
  refine ⟨K, max Xb Xr, hK, ?_, ?_⟩
  · exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 100)).trans_le
      (hXb.trans (le_max_left _ _))
  · intro x hx Y hY I hIprime a₀ ha F Q
    have hxb : Xb ≤ x := (le_max_left _ _).trans hx
    have hxr : Xr ≤ x := (le_max_right _ _).trans hx
    have hsubset := (hXr x hxr).2.2 Y hY I
    have h := hb x hxb I hIprime a₀ ha
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun q _ _ => norm_nonneg (fullDiscrepancy F q a₀))).trans h

open Classical in
theorem siftedTheta_restricted_harman_raw_long_identity
    (x : ℝ) (hx : 1 < x) (l : Fin 6) (w : List ℕ → ℝ)
    (n : ℕ) (hn : n ≤ ⌊2 * x⌋₊) :
    let H := x ^ ((40481 : ℝ) / 100000)
    let z := x ^ ((9519 : ℝ) / 50000)
    let M0 := x ^ (1 - (1058 : ℝ) / 3125)
    let C := Finset.Icc 1 ⌊2 * x⌋₊
    let U (ps : List ℕ) : ArithmeticFunction ℝ :=
      ⟨fun r => if r = 0 then 0 else
        if r = (siftedPrimeGroups l ps).1 then 1 else 0, by simp⟩
    let V (ps : List ℕ) : ArithmeticFunction ℝ :=
      ⟨fun s => if s = 0 then 0 else
        if s = (siftedPrimeGroups l ps).2 then 1 else 0, by simp⟩
    let rawLong : ℝ := ∑ ps ∈ siftedPrimeTuples x l,
      let r := (siftedPrimeGroups l ps).1
      let s := (siftedPrimeGroups l ps).2
      w ps * ∑ h ∈ C, ∑ d ∈ C, ∑ k ∈ C,
        if ps.prod * h * d * k = n ∧ 1 < h ∧
            ((max 1 (h.primeFactors.sup id) : ℕ) : ℝ) < z ∧
            ((r * h : ℕ) : ℝ) / (h.minFac : ℝ) < H ∧
            H ≤ ((r * h : ℕ) : ℝ) ∧
            max 1 (d.primeFactors.sup id) < h.minFac ∧
            M0 < ((r * s * h * d : ℕ) : ℝ) then
          (ArithmeticFunction.moebius h : ℝ) * (ArithmeticFunction.moebius d : ℝ)
        else 0
    (∑ ps ∈ siftedPrimeTuples x l, w ps *
      ∑ a ∈ n.divisorsAntidiagonal, ∑ b ∈ a.2.divisorsAntidiagonal,
        ∑ c ∈ b.2.divisorsAntidiagonal, ∑ e ∈ c.2.divisorsAntidiagonal,
          if 1 < c.1 ∧
              ((max 1 (c.1.primeFactors.sup id) : ℕ) : ℝ) < z ∧
              ((a.1 * c.1 : ℕ) : ℝ) / (c.1.minFac : ℝ) < H ∧
              H ≤ ((a.1 * c.1 : ℕ) : ℝ) ∧
              max 1 (e.1.primeFactors.sup id) < c.1.minFac ∧
              M0 < ((a.1 * b.1 * c.1 * e.1 : ℕ) : ℝ) then
            U ps a.1 * V ps b.1 * (ArithmeticFunction.moebius c.1 : ℝ) *
              (ArithmeticFunction.moebius e.1 : ℝ)
          else 0) = rawLong ∧
      siftedTheta x l w n =
        (∑ ps ∈ siftedPrimeTuples x l, w ps *
          (harmanA0 (U ps) (V ps) z M0 *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n) + rawLong := by
  intro H z M0 C U V rawLong
  have hfinite (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (F : ℕ → ℕ → ℝ) :
      (∑ a ∈ n.divisorsAntidiagonal, ∑ b ∈ a.2.divisorsAntidiagonal,
        ∑ c ∈ b.2.divisorsAntidiagonal, ∑ e ∈ c.2.divisorsAntidiagonal,
          if a.1 = r ∧ b.1 = s then F c.1 e.1 else 0) =
        ∑ h ∈ C, ∑ d ∈ C, ∑ k ∈ C,
          if r * s * h * d * k = n then F h d else 0 := by
    let T : Finset (Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, ℕ × ℕ) :=
      (n.divisorsAntidiagonal.sigma (fun a =>
        a.2.divisorsAntidiagonal.sigma (fun b =>
          b.2.divisorsAntidiagonal.sigma (fun c => c.2.divisorsAntidiagonal)))).filter
        (fun v => v.1.1 = r ∧ v.2.1.1 = s)
    let R : Finset (ℕ × (ℕ × ℕ)) :=
      (C ×ˢ (C ×ˢ C)).filter (fun u => r * s * u.1 * u.2.1 * u.2.2 = n)
    let f : (Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, ℕ × ℕ) →
        ℕ × (ℕ × ℕ) := fun v => (v.2.2.1.1, (v.2.2.2.1, v.2.2.2.2))
    calc
      _ = ∑ v ∈ T, F v.2.2.1.1 v.2.2.2.1 := by
        simp only [T, Finset.sum_filter, Finset.sum_sigma]
      _ = ∑ u ∈ R, F u.1 u.2.1 := by
        refine Finset.sum_bij (fun v _ => f v) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro v hv
          obtain ⟨hvT, hvEq⟩ := Finset.mem_filter.mp hv
          obtain ⟨ha, hbc⟩ := Finset.mem_sigma.mp hvT
          obtain ⟨hb, hce⟩ := Finset.mem_sigma.mp hbc
          obtain ⟨hc, he⟩ := Finset.mem_sigma.mp hce
          have htotal : r * s * v.2.2.1.1 * v.2.2.2.1 * v.2.2.2.2 = n := by
            rw [← hvEq.1, ← hvEq.2]
            simp only [Nat.mul_assoc, (Nat.mem_divisorsAntidiagonal.mp he).1,
              (Nat.mem_divisorsAntidiagonal.mp hc).1,
              (Nat.mem_divisorsAntidiagonal.mp hb).1,
              (Nat.mem_divisorsAntidiagonal.mp ha).1]
          have hnpos : 0 < n :=
            Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp ha).2
          have hbox (m : ℕ) (hm : 0 < m) (hmd : m ∣ n) : m ∈ C :=
            Finset.mem_Icc.mpr ⟨hm, (Nat.le_of_dvd hnpos hmd).trans hn⟩
          have hhdiv : v.2.2.1.1 ∣ n := by
            refine ⟨r * s * v.2.2.2.1 * v.2.2.2.2, ?_⟩
            rw [← htotal]
            ring
          have hddiv : v.2.2.2.1 ∣ n := by
            refine ⟨r * s * v.2.2.1.1 * v.2.2.2.2, ?_⟩
            rw [← htotal]
            ring
          have hkdiv : v.2.2.2.2 ∣ n := by
            refine ⟨r * s * v.2.2.1.1 * v.2.2.2.1, ?_⟩
            rw [← htotal]
            ring
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩,
            htotal⟩
          · exact hbox _
              (Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hc)) hhdiv
          · exact hbox _
              (Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal he)) hddiv
          · exact hbox _
              (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal he)) hkdiv
        · intro v hv v' hv' heq
          dsimp only [f] at heq
          have hh : v.2.2.1.1 = v'.2.2.1.1 :=
            congrArg (fun u : ℕ × (ℕ × ℕ) => u.1) heq
          have hd : v.2.2.2.1 = v'.2.2.2.1 :=
            congrArg (fun u : ℕ × (ℕ × ℕ) => u.2.1) heq
          have hk : v.2.2.2.2 = v'.2.2.2.2 :=
            congrArg (fun u : ℕ × (ℕ × ℕ) => u.2.2) heq
          obtain ⟨hvT, hvEq⟩ := Finset.mem_filter.mp hv
          obtain ⟨hv'T, hv'Eq⟩ := Finset.mem_filter.mp hv'
          obtain ⟨_ha, hbc⟩ := Finset.mem_sigma.mp hvT
          obtain ⟨hb, hce⟩ := Finset.mem_sigma.mp hbc
          obtain ⟨hc, he⟩ := Finset.mem_sigma.mp hce
          obtain ⟨_ha', hbc'⟩ := Finset.mem_sigma.mp hv'T
          obtain ⟨hb', hce'⟩ := Finset.mem_sigma.mp hbc'
          obtain ⟨hc', he'⟩ := Finset.mem_sigma.mp hce'
          have hctail : v.2.2.1.2 = v'.2.2.1.2 := by
            rw [← (Nat.mem_divisorsAntidiagonal.mp he).1,
              ← (Nat.mem_divisorsAntidiagonal.mp he').1, hd, hk]
          have hbtail : v.2.1.2 = v'.2.1.2 := by
            rw [← (Nat.mem_divisorsAntidiagonal.mp hc).1,
              ← (Nat.mem_divisorsAntidiagonal.mp hc').1, hh, hctail]
          have hatail : v.1.2 = v'.1.2 := by
            rw [← (Nat.mem_divisorsAntidiagonal.mp hb).1,
              ← (Nat.mem_divisorsAntidiagonal.mp hb').1,
              hvEq.2.trans hv'Eq.2.symm, hbtail]
          exact Sigma.ext (Prod.ext (hvEq.1.trans hv'Eq.1.symm) hatail)
            (heq_of_eq (Sigma.ext (Prod.ext (hvEq.2.trans hv'Eq.2.symm) hbtail)
              (heq_of_eq (Sigma.ext (Prod.ext hh hctail) (heq_of_eq (Prod.ext hd hk))))))
        · intro u hu
          obtain ⟨huR, hproduct⟩ := Finset.mem_filter.mp hu
          obtain ⟨hhC, hdkC⟩ := Finset.mem_product.mp huR
          obtain ⟨hdC, hkC⟩ := Finset.mem_product.mp hdkC
          have hhpos : 0 < u.1 := (Finset.mem_Icc.mp hhC).1
          have hdpos : 0 < u.2.1 := (Finset.mem_Icc.mp hdC).1
          have hkpos : 0 < u.2.2 := (Finset.mem_Icc.mp hkC).1
          have hdk : u.2.1 * u.2.2 ≠ 0 := (Nat.mul_pos hdpos hkpos).ne'
          have hhdk : u.1 * (u.2.1 * u.2.2) ≠ 0 :=
            (Nat.mul_pos hhpos (Nat.mul_pos hdpos hkpos)).ne'
          have hshdk : s * (u.1 * (u.2.1 * u.2.2)) ≠ 0 :=
            (Nat.mul_pos hs (Nat.mul_pos hhpos (Nat.mul_pos hdpos hkpos))).ne'
          have hnzero : n ≠ 0 := by
            rw [← hproduct]
            exact (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr hs) hhpos)
              hdpos) hkpos).ne'
          let v : Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, ℕ × ℕ :=
            ⟨(r, s * (u.1 * (u.2.1 * u.2.2))),
              ⟨(s, u.1 * (u.2.1 * u.2.2)), ⟨(u.1, u.2.1 * u.2.2), u.2⟩⟩⟩
          have hv : v ∈ T := by
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_sigma.mpr ⟨?_,
              Finset.mem_sigma.mpr ⟨?_, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩⟩, ⟨rfl, rfl⟩⟩
            · exact Nat.mem_divisorsAntidiagonal.mpr
                ⟨by simpa only [Nat.mul_assoc] using hproduct, hnzero⟩
            · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hshdk⟩
            · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hhdk⟩
            · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hdk⟩
          exact ⟨v, hv, rfl⟩
      _ = _ := by
        simp only [R, Finset.sum_filter, Finset.sum_product]
  have hdelta (d : ℕ) (hd : 0 < d) (m : ℕ) :
      (if m = 0 then (0 : ℝ) else if m = d then 1 else 0) =
        if m = d then 1 else 0 := by
    by_cases hm : m = 0 <;> simp [hm, hd.ne]
  have hraw : (∑ ps ∈ siftedPrimeTuples x l, w ps *
      ∑ a ∈ n.divisorsAntidiagonal, ∑ b ∈ a.2.divisorsAntidiagonal,
        ∑ c ∈ b.2.divisorsAntidiagonal, ∑ e ∈ c.2.divisorsAntidiagonal,
          if 1 < c.1 ∧
              ((max 1 (c.1.primeFactors.sup id) : ℕ) : ℝ) < z ∧
              ((a.1 * c.1 : ℕ) : ℝ) / (c.1.minFac : ℝ) < H ∧
              H ≤ ((a.1 * c.1 : ℕ) : ℝ) ∧
              max 1 (e.1.primeFactors.sup id) < c.1.minFac ∧
              M0 < ((a.1 * b.1 * c.1 * e.1 : ℕ) : ℝ) then
            U ps a.1 * V ps b.1 * (ArithmeticFunction.moebius c.1 : ℝ) *
              (ArithmeticFunction.moebius e.1 : ℝ)
          else 0) = rawLong := by
    dsimp only [rawLong]
    apply Finset.sum_congr rfl
    intro ps hps
    apply congrArg (fun t : ℝ => w ps * t)
    let r := (siftedPrimeGroups l ps).1
    let s := (siftedPrimeGroups l ps).2
    obtain ⟨hr, hs, hprod, _, _, _⟩ := siftedPrimeTuples_group_bounds x hx l ps hps
    have hU (a : ℕ) : U ps a = if a = r then 1 else 0 := hdelta _ hr a
    have hV (b : ℕ) : V ps b = if b = s then 1 else 0 := hdelta _ hs b
    let F (h d : ℕ) : ℝ :=
      if 1 < h ∧ ((max 1 (h.primeFactors.sup id) : ℕ) : ℝ) < z ∧
          ((r * h : ℕ) : ℝ) / (h.minFac : ℝ) < H ∧
          H ≤ ((r * h : ℕ) : ℝ) ∧
          max 1 (d.primeFactors.sup id) < h.minFac ∧
          M0 < ((r * s * h * d : ℕ) : ℝ) then
        (ArithmeticFunction.moebius h : ℝ) * (ArithmeticFunction.moebius d : ℝ)
      else 0
    have hpoint (a b h d : ℕ) :
        (if 1 < h ∧ ((max 1 (h.primeFactors.sup id) : ℕ) : ℝ) < z ∧
            ((a * h : ℕ) : ℝ) / (h.minFac : ℝ) < H ∧
            H ≤ ((a * h : ℕ) : ℝ) ∧
            max 1 (d.primeFactors.sup id) < h.minFac ∧
            M0 < ((a * b * h * d : ℕ) : ℝ) then
          U ps a * V ps b * (ArithmeticFunction.moebius h : ℝ) *
            (ArithmeticFunction.moebius d : ℝ) else 0) =
          if a = r ∧ b = s then F h d else 0 := by
      by_cases ha : a = r <;> by_cases hb : b = s <;> simp [hU, hV, ha, hb, F]
    simp_rw [hpoint]
    simpa only [F, r, s, ← ite_and, hprod] using hfinite r s hr hs F
  refine ⟨hraw, ?_⟩
  rw [← hraw]
  simpa only [mul_add, Finset.sum_add_distrib] using
    siftedTheta_restricted_harman_decomposition x hx l w n

open Classical in
theorem signed_finite_box_discrepancy_cover {α ι : Type*} [DecidableEq ι]
    (T : Finset α) (key : α → ι) (v : α → ℕ) (w : α → ℝ)
    (Good : α → Prop) [DecidablePred Good] (Q : Finset ℕ) (a : ℕ → ℕ) :
    let B := T.image key
    let U (b : ι) := T.filter (fun t => key t = b)
    let I := B.filter (fun b => ∀ t ∈ U b, Good t)
    let D := B.filter (fun b =>
      (∃ t ∈ U b, Good t) ∧ ∃ t ∈ U b, ¬Good t)
    let Fcut : ℕ →₀ ℂ :=
      ∑ t ∈ T, Finsupp.single (v t) (if Good t then (w t : ℂ) else 0)
    let Fbox (b : ι) : ℕ →₀ ℂ :=
      ∑ t ∈ U b, Finsupp.single (v t) (w t : ℂ)
    let Gbox (b : ι) : ℕ →₀ ℂ :=
      ∑ t ∈ U b, Finsupp.single (v t) ((|w t| : ℝ) : ℂ)
    (∑ q ∈ Q, ‖fullDiscrepancy Fcut q (a q)‖) ≤
      (∑ b ∈ I, ∑ q ∈ Q, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
        (∑ b ∈ D, ∑ q ∈ Q, ‖fullDiscrepancy (Gbox b) q (a q)‖) +
        2 * (∑ b ∈ D, ∑ t ∈ U b, |w t|) * ∑ q ∈ Q, 1 / (q.totient : ℝ) := by
  intro B U I D Fcut Fbox Gbox
  let E (b : ι) : ℕ →₀ ℂ :=
    ∑ t ∈ U b, Finsupp.single (v t) (if Good t then (w t : ℂ) else 0)
  have hsplit (test : α → ℂ) :
      (∑ t ∈ T, if Good t then test t else 0) =
        (∑ b ∈ I, ∑ t ∈ U b, test t) +
          ∑ b ∈ D, ∑ t ∈ U b, if Good t then test t else 0 := by
    have hbox (b : ι) :
        (∑ t ∈ U b, if Good t then test t else 0) =
          (if ∀ t ∈ U b, Good t then ∑ t ∈ U b, test t else 0) +
            if (∃ t ∈ U b, Good t) ∧ ∃ t ∈ U b, ¬Good t then
              ∑ t ∈ U b, if Good t then test t else 0
            else 0 := by
      by_cases hi : ∀ t ∈ U b, Good t
      · have hnb : ¬((∃ t ∈ U b, Good t) ∧ ∃ t ∈ U b, ¬Good t) := by
          rintro ⟨_, t, ht, hbad⟩
          exact hbad (hi t ht)
        rw [ite_eq_left hi, ite_eq_right hnb, add_zero]
        exact Finset.sum_congr rfl fun t ht => ite_eq_left (hi t ht)
      · have hbad : ∃ t ∈ U b, ¬Good t := by
          simpa only [not_forall, exists_prop] using hi
        by_cases hg : ∃ t ∈ U b, Good t
        · rw [ite_eq_right hi, ite_eq_left (And.intro hg hbad), zero_add]
        · have hnb : ¬((∃ t ∈ U b, Good t) ∧ ∃ t ∈ U b, ¬Good t) :=
            fun hb => hg hb.1
          rw [ite_eq_right hi, ite_eq_right hnb, zero_add]
          exact Finset.sum_eq_zero fun t ht =>
            ite_eq_right (fun hgood => hg ⟨t, ht, hgood⟩)
    calc
      _ = ∑ b ∈ B, ∑ t ∈ U b, if Good t then test t else 0 := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (fun t ht => Finset.mem_image_of_mem key ht)
          (fun t => if Good t then test t else 0)
      _ = (∑ b ∈ B, if ∀ t ∈ U b, Good t then ∑ t ∈ U b, test t else 0) +
          ∑ b ∈ B,
            if (∃ t ∈ U b, Good t) ∧ ∃ t ∈ U b, ¬Good t then
              ∑ t ∈ U b, if Good t then test t else 0
            else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => hbox b
      _ = _ := by simp only [I, D, Finset.sum_filter]
  have hpush (S : Finset α) (f : α → ℂ) :
      (∑ t ∈ S, Finsupp.single (v t) (f t)) =
        ∑ n ∈ S.image v, Finsupp.single n (∑ t ∈ S, if v t = n then f t else 0) := by
    ext n
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hn : n ∈ S.image v
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn]
      exact Finset.sum_eq_zero fun t ht =>
        ite_eq_right (fun heq => hn (Finset.mem_image.mpr ⟨t, ht, heq⟩))
  have hcutnorm (t : α) : ‖if Good t then (w t : ℂ) else 0‖ ≤ |w t| := by
    by_cases ht : Good t
    · simp only [ite_eq_left ht, Complex.norm_real, Real.norm_eq_abs, le_refl]
    · simpa only [ite_eq_right ht, norm_zero] using abs_nonneg (w t)
  have hboundary (b : ι) (q r : ℕ) :
      ‖fullDiscrepancy (E b) q r‖ ≤ ‖fullDiscrepancy (Gbox b) q r‖ +
        2 * (∑ t ∈ U b, |w t|) / (q.totient : ℝ) := by
    let V := (U b).image v
    let e : ℕ → ℂ := fun n =>
      ∑ t ∈ U b, if v t = n then (if Good t then (w t : ℂ) else 0) else 0
    let g : ℕ → ℝ := fun n => ∑ t ∈ U b, if v t = n then |w t| else 0
    have hE : E b = ∑ n ∈ V, Finsupp.single n (e n) :=
      hpush (U b) (fun t => if Good t then (w t : ℂ) else 0)
    have hcast (n : ℕ) : (g n : ℂ) =
        ∑ t ∈ U b, if v t = n then ((|w t| : ℝ) : ℂ) else 0 := by
      simp only [g, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
    have hGbox : Gbox b = ∑ n ∈ V, Finsupp.single n (g n : ℂ) := by
      change (∑ t ∈ U b, Finsupp.single (v t) ((|w t| : ℝ) : ℂ)) = _
      rw [hpush]
      apply Finset.sum_congr rfl
      intro n _
      rw [hcast]
    have hg : ∀ n ∈ V, 0 ≤ g n := by
      intro n _
      exact Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
    have heg : ∀ n ∈ V, ‖e n‖ ≤ g n := by
      intro n _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro t _
      by_cases htn : v t = n
      · simpa only [ite_eq_left htn] using hcutnorm t
      · simp only [ite_eq_right htn, norm_zero, le_refl]
    have hmass : (∑ n ∈ V, g n) = ∑ t ∈ U b, |w t| := by
      dsimp only [g]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      exact Finset.sum_ite_eq_of_mem V (v t) (fun _ => |w t|)
        (Finset.mem_image_of_mem v ht)
    have hbound := fullDiscrepancy_sample_le_positive_majorant V e g hg heg q r
    rw [← hE, ← hGbox, hmass] at hbound
    exact hbound
  have hdelta (q : ℕ) : fullDiscrepancy Fcut q (a q) =
      (∑ b ∈ I, fullDiscrepancy (Fbox b) q (a q)) +
        ∑ b ∈ D, fullDiscrepancy (E b) q (a q) := by
    simpa only [Fcut, Fbox, E, fullDiscrepancy_indexed_sample, ite_mul, zero_mul] using
      hsplit (fun t => (w t : ℂ) *
        ((if v t % q = a q % q then (1 : ℂ) else 0) -
          (if Nat.Coprime (v t) q then (1 : ℂ) else 0) / (q.totient : ℂ)))
  have hpoint (q : ℕ) :
      ‖fullDiscrepancy Fcut q (a q)‖ ≤
        (∑ b ∈ I, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
          (∑ b ∈ D, ‖fullDiscrepancy (Gbox b) q (a q)‖) +
          2 * (∑ b ∈ D, ∑ t ∈ U b, |w t|) / (q.totient : ℝ) := by
    calc
      _ = ‖(∑ b ∈ I, fullDiscrepancy (Fbox b) q (a q)) +
          ∑ b ∈ D, fullDiscrepancy (E b) q (a q)‖ := by rw [hdelta]
      _ ≤ (∑ b ∈ I, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
          ∑ b ∈ D, ‖fullDiscrepancy (E b) q (a q)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
      _ ≤ (∑ b ∈ I, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
          ∑ b ∈ D, (‖fullDiscrepancy (Gbox b) q (a q)‖ +
            2 * (∑ t ∈ U b, |w t|) / (q.totient : ℝ)) :=
        (add_le_add) (le_refl _) (Finset.sum_le_sum fun b _ => hboundary b q (a q))
      _ = _ := by
        rw [Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_div, ← Finset.mul_sum]
  calc
    _ ≤ ∑ q ∈ Q,
        ((∑ b ∈ I, ‖fullDiscrepancy (Fbox b) q (a q)‖) +
          (∑ b ∈ D, ‖fullDiscrepancy (Gbox b) q (a q)‖) +
          2 * (∑ b ∈ D, ∑ t ∈ U b, |w t|) / (q.totient : ℝ)) :=
      Finset.sum_le_sum fun q _ => hpoint q
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1 <;> exact Finset.sum_comm
      · simp only [div_eq_mul_inv, one_mul, Finset.mul_sum]

open Classical in
theorem siftedPrimeTuples_named_enumeration
    (x : ℝ) (hx : 1 < x) (l : Fin 6) (U : ℕ)
    (hU : ⌈x ^ ((40481 : ℝ) / 100000)⌉₊ ≤ U) (hUone : 1 ≤ U)
    (w : List ℕ → ℝ) :
    let C := Finset.Icc 1 U
    let ps (p q s : ℕ) : List ℕ := match l.val with
      | 0 => []
      | 1 => [p]
      | 2 => [p, s]
      | 3 => [p, s]
      | 4 => [q, p, s]
      | _ => [s, p, q]
    (∑ zs ∈ siftedPrimeTuples x l, w zs) =
      ∑ p ∈ C, ∑ q ∈ C, ∑ s ∈ C,
        if (match l.val with
          | 0 => p = 1 ∧ q = 1 ∧ s = 1
          | 1 => q = 1 ∧ s = 1
          | 2 => q = 1
          | 3 => q = 1
          | _ => True) ∧ ps p q s ∈ siftedPrimeTuples x l then
            w (ps p q s)
        else 0 := by
  intro C ps
  have hone : 1 ∈ C := Finset.mem_Icc.mpr ⟨le_refl _, hUone⟩
  have hentries (zs : List ℕ) (hzs : zs ∈ siftedPrimeTuples x l) :
      ∀ p ∈ zs, p ∈ C := by
    obtain ⟨_, _, _, hR, hS, hprime⟩ := siftedPrimeTuples_group_bounds x hx l zs hzs
    have hSle : x ^ (1 - (1058 : ℝ) / 3125) /
        x ^ ((40481 : ℝ) / 100000) ≤ x ^ ((40481 : ℝ) / 100000) := by
      rw [← Real.rpow_sub (zero_lt_one.trans hx)]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
    have htake (k p : ℕ) (hp : p ∈ zs.take k) : p ≤ (zs.take k).prod :=
      List.single_le_prod (fun q hq =>
        (hprime q (List.mem_of_mem_take hq)).1.one_le) p hp
    have hdrop (k p : ℕ) (hp : p ∈ zs.drop k) : p ≤ (zs.drop k).prod :=
      List.single_le_prod (fun q hq =>
        (hprime q (List.mem_of_mem_drop hq)).1.one_le) p hp
    intro p hp
    have hloc (k : ℕ) : p ∈ zs.take k ∨ p ∈ zs.drop k := by
      rw [← List.mem_append, List.take_append_drop]
      exact hp
    have hpH : (p : ℝ) < x ^ ((40481 : ℝ) / 100000) := by
      by_cases hl : l.val = 5
      · rcases hloc 1 with ht | hd
        · have hle : p ≤ (siftedPrimeGroups l zs).2 := by
            simpa only [siftedPrimeGroups, ite_eq_left hl] using htake 1 p ht
          exact (Nat.cast_le.mpr hle).trans_lt (hS.trans_le hSle)
        · have hle : p ≤ (siftedPrimeGroups l zs).1 := by
            simpa only [siftedPrimeGroups, ite_eq_left hl] using hdrop 1 p hd
          exact (Nat.cast_le.mpr hle).trans_lt hR
      · rcases hloc (if l.val = 4 then 2 else 1) with ht | hd
        · have hle : p ≤ (siftedPrimeGroups l zs).1 := by
            simpa only [siftedPrimeGroups, ite_eq_right hl] using
              htake (if l.val = 4 then 2 else 1) p ht
          exact (Nat.cast_le.mpr hle).trans_lt hR
        · have hle : p ≤ (siftedPrimeGroups l zs).2 := by
            simpa only [siftedPrimeGroups, ite_eq_right hl] using
              hdrop (if l.val = 4 then 2 else 1) p hd
          exact (Nat.cast_le.mpr hle).trans_lt (hS.trans_le hSle)
    exact Finset.mem_Icc.mpr ⟨(hprime p hp).1.pos, (Nat.lt_ceil.mpr hpH).le.trans hU⟩
  have hshape (zs : List ℕ) (hzs : zs ∈ siftedPrimeTuples x l) :
      match l.val with
      | 0 => zs = []
      | 1 => ∃ p, zs = [p]
      | 2 => ∃ p s, zs = [p, s]
      | 3 => ∃ p s, zs = [p, s]
      | 4 => ∃ p q s, zs = [q, p, s]
      | _ => ∃ p q s, zs = [s, p, q] := by
    have hmem := (mem_siftedPrimeTuples_iff x hx l zs).mp hzs
    fin_cases l <;>
      rcases zs with _ | ⟨p, _ | ⟨q, _ | ⟨s, _ | ⟨t, ts⟩⟩⟩⟩ <;>
      simp at hmem ⊢
  let R : Finset (ℕ × (ℕ × ℕ)) :=
    (C ×ˢ (C ×ˢ C)).filter (fun t =>
      (match l.val with
        | 0 => t.1 = 1 ∧ t.2.1 = 1 ∧ t.2.2 = 1
        | 1 => t.2.1 = 1 ∧ t.2.2 = 1
        | 2 => t.2.1 = 1
        | 3 => t.2.1 = 1
        | _ => True) ∧ ps t.1 t.2.1 t.2.2 ∈ siftedPrimeTuples x l)
  calc
    _ = ∑ t ∈ R, w (ps t.1 t.2.1 t.2.2) := by
      symm
      refine Finset.sum_bij (fun t _ => ps t.1 t.2.1 t.2.2) ?_ ?_ ?_
        (fun _ _ => rfl)
      · intro t ht
        exact (Finset.mem_filter.mp ht).2.2
      · intro t ht t' ht' heq
        have htDummy := (Finset.mem_filter.mp ht).2.1
        have ht'Dummy := (Finset.mem_filter.mp ht').2.1
        rcases t with ⟨p, q, s⟩
        rcases t' with ⟨p', q', s'⟩
        fin_cases l
        · change p = 1 ∧ q = 1 ∧ s = 1 at htDummy
          change p' = 1 ∧ q' = 1 ∧ s' = 1 at ht'Dummy
          exact Prod.ext (htDummy.1.trans ht'Dummy.1.symm)
            (Prod.ext (htDummy.2.1.trans ht'Dummy.2.1.symm)
              (htDummy.2.2.trans ht'Dummy.2.2.symm))
        · change [p] = [p'] at heq
          change q = 1 ∧ s = 1 at htDummy
          change q' = 1 ∧ s' = 1 at ht'Dummy
          exact Prod.ext (List.cons.inj heq).1
            (Prod.ext (htDummy.1.trans ht'Dummy.1.symm)
              (htDummy.2.trans ht'Dummy.2.symm))
        · change [p, s] = [p', s'] at heq
          change q = 1 at htDummy
          change q' = 1 at ht'Dummy
          obtain ⟨hpp, htail⟩ := List.cons.inj heq
          exact Prod.ext hpp (Prod.ext (htDummy.trans ht'Dummy.symm)
            (List.cons.inj htail).1)
        · change [p, s] = [p', s'] at heq
          change q = 1 at htDummy
          change q' = 1 at ht'Dummy
          obtain ⟨hpp, htail⟩ := List.cons.inj heq
          exact Prod.ext hpp (Prod.ext (htDummy.trans ht'Dummy.symm)
            (List.cons.inj htail).1)
        · change [q, p, s] = [q', p', s'] at heq
          obtain ⟨hqq, htail⟩ := List.cons.inj heq
          obtain ⟨hpp, hlast⟩ := List.cons.inj htail
          exact Prod.ext hpp (Prod.ext hqq (List.cons.inj hlast).1)
        · change [s, p, q] = [s', p', q'] at heq
          obtain ⟨hss, htail⟩ := List.cons.inj heq
          obtain ⟨hpp, hlast⟩ := List.cons.inj htail
          exact Prod.ext hpp (Prod.ext (List.cons.inj hlast).1 hss)
      · intro zs hzs
        have hzC := hentries zs hzs
        have hzshape := hshape zs hzs
        have hmk (p q s : ℕ) (hp : p ∈ C) (hq : q ∈ C) (hs : s ∈ C)
            (hdummy : match l.val with
              | 0 => p = 1 ∧ q = 1 ∧ s = 1
              | 1 => q = 1 ∧ s = 1
              | 2 => q = 1
              | 3 => q = 1
              | _ => True)
            (heq : ps p q s = zs) :
            ∃ t, ∃ _ht : t ∈ R, ps t.1 t.2.1 t.2.2 = zs := by
          refine ⟨(p, (q, s)), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, hs⟩⟩,
              ⟨hdummy, ?_⟩⟩, heq⟩
          rw [heq]
          exact hzs
        fin_cases l
        · change zs = [] at hzshape
          subst zs
          exact hmk 1 1 1 hone hone hone (by simp) (by simp [ps])
        · change ∃ p, zs = [p] at hzshape
          obtain ⟨p, rfl⟩ := hzshape
          exact hmk p 1 1 (hzC p (by simp)) hone hone (by simp) (by simp [ps])
        · change ∃ p s, zs = [p, s] at hzshape
          obtain ⟨p, s, rfl⟩ := hzshape
          exact hmk p 1 s (hzC p (by simp)) hone (hzC s (by simp))
            rfl (by simp [ps])
        · change ∃ p s, zs = [p, s] at hzshape
          obtain ⟨p, s, rfl⟩ := hzshape
          exact hmk p 1 s (hzC p (by simp)) hone (hzC s (by simp))
            rfl (by simp [ps])
        · change ∃ p q s, zs = [q, p, s] at hzshape
          obtain ⟨p, q, s, rfl⟩ := hzshape
          exact hmk p q s (hzC p (by simp)) (hzC q (by simp)) (hzC s (by simp))
            True.intro (by simp [ps])
        · change ∃ p q s, zs = [s, p, q] at hzshape
          obtain ⟨p, q, s, rfl⟩ := hzshape
          exact hmk p q s (hzC p (by simp)) (hzC q (by simp)) (hzC s (by simp))
            True.intro (by simp [ps])
    _ = _ := by simp only [R, Finset.sum_filter, Finset.sum_product]

open Classical in
theorem sifted_short_harmanA0_arithmetic_identity
    (x : ℝ) (hx : 1 < x) (l : Fin 6) :
    let z := x ^ ((9519 : ℝ) / 50000)
    let M0 := x ^ (1 - (1058 : ℝ) / 3125)
    let U (p : List ℕ) : ArithmeticFunction ℝ :=
      ⟨fun r => if r = 0 then 0 else
        if r = (siftedPrimeGroups l p).1 then 1 else 0, by simp⟩
    let V (p : List ℕ) : ArithmeticFunction ℝ :=
      ⟨fun s => if s = 0 then 0 else
        if s = (siftedPrimeGroups l p).2 then 1 else 0, by simp⟩
    let S0 : ArithmeticFunction ℝ :=
      ⟨fun n => if (n : ℝ) ≤ M0 then
        ∑ ps ∈ siftedPrimeTuples x l, ∑ d ∈ n.divisorsAntidiagonal,
          if d.1 = ps.prod then smallPrimeMobius z d.2 else 0 else 0, by simp⟩
    S0 = ∑ ps ∈ siftedPrimeTuples x l, harmanA0 (U ps) (V ps) z M0 ∧
      S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
        ∑ ps ∈ siftedPrimeTuples x l,
          harmanA0 (U ps) (V ps) z M0 *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  intro z M0 U V S0
  have hdelta (d : ℕ) (hd : 0 < d) (m : ℕ) :
      (if m = 0 then (0 : ℝ) else if m = d then 1 else 0) =
        if m = d then 1 else 0 := by
    by_cases hm : m = 0 <;> simp [hm, hd.ne]
  have hA0 (p : List ℕ) (hp : p ∈ siftedPrimeTuples x l) (m : ℕ) :
      harmanA0 (U p) (V p) z M0 m =
        if (m : ℝ) ≤ M0 then
          ∑ d ∈ m.divisorsAntidiagonal,
            if d.1 = p.prod then smallPrimeMobius z d.2 else 0
        else 0 := by
    obtain ⟨hrpos, hspos, hprod, _, _, _⟩ :=
      siftedPrimeTuples_group_bounds x hx l p hp
    have hU (r : ℕ) : U p r = if r = (siftedPrimeGroups l p).1 then 1 else 0 :=
      hdelta _ hrpos r
    have hV (s : ℕ) : V p s = if s = (siftedPrimeGroups l p).2 then 1 else 0 :=
      hdelta _ hspos s
    have hprodpos : 0 < p.prod := hprod ▸ Nat.mul_pos hrpos hspos
    have hUV (k : ℕ) : (U p * V p) k = if k = p.prod then 1 else 0 := by
      rw [ArithmeticFunction.mul_apply]
      have hpoint (d : ℕ × ℕ) :
          U p d.1 * V p d.2 = if d = siftedPrimeGroups l p then 1 else 0 := by
        simp only [hU, hV, ite_mul, one_mul, zero_mul, Prod.ext_iff, ite_and]
      simp_rw [hpoint]
      rw [Finset.sum_ite_eq']
      by_cases hk : k = p.prod <;>
        simp [Nat.mem_divisorsAntidiagonal, hprod, hk, hprodpos.ne', eq_comm]
    change (if (m : ℝ) ≤ M0 then (U p * V p * smallPrimeMobius z) m else 0) = _
    rw [ArithmeticFunction.mul_apply]
    simp_rw [hUV]
    simp only [ite_mul, one_mul, zero_mul]
  have hshort (m : ℕ) :
      (∑ ps ∈ siftedPrimeTuples x l, harmanA0 (U ps) (V ps) z M0 m) = S0 m := by
    change (∑ ps ∈ siftedPrimeTuples x l, harmanA0 (U ps) (V ps) z M0 m) =
      if (m : ℝ) ≤ M0 then
        ∑ ps ∈ siftedPrimeTuples x l, ∑ d ∈ m.divisorsAntidiagonal,
          if d.1 = ps.prod then smallPrimeMobius z d.2 else 0
      else 0
    by_cases hm : (m : ℝ) ≤ M0
    · rw [ite_eq_left hm]
      exact Finset.sum_congr rfl (fun ps hps => by
        simpa only [ite_eq_left hm] using hA0 ps hps m)
    · rw [ite_eq_right hm]
      exact Finset.sum_eq_zero (fun ps hps => by
        simpa only [ite_eq_right hm] using hA0 ps hps m)
  have hidentity : S0 = ∑ ps ∈ siftedPrimeTuples x l,
      harmanA0 (U ps) (V ps) z M0 := by
    apply ArithmeticFunction.ext
    intro n
    let ev : ArithmeticFunction ℝ →+ ℝ :=
      { toFun := fun F => F n
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change S0 n = ev (∑ ps ∈ siftedPrimeTuples x l, harmanA0 (U ps) (V ps) z M0)
    rw [map_sum]
    exact (hshort n).symm
  refine ⟨hidentity, ?_⟩
  rw [hidentity, Finset.sum_mul]

open Classical in
theorem sifted_long_independent_factor_identity (x : ℝ) (hx : 1 < x) (l : Fin 6) :
    let H := x ^ ((40481 : ℝ) / 100000)
    let z := x ^ ((9519 : ℝ) / 50000)
    let M0 := x ^ (1 - (1058 : ℝ) / 3125)
    let S := x ^ (1 - (1058 : ℝ) / 3125 - (40481 : ℝ) / 100000)
    let Bthreshold := x ^ ((59519 : ℝ) / 100000)
    let U := ⌊8 * x⌋₊
    let C := Finset.Icc 1 U
    let A := (Fintype.piFinset (fun _ : Fin 3 => C)).filter (fun a : Fin 3 → ℕ =>
      let u : ℕ := a 0
      let v : ℕ := a 1
      let h : ℕ := a 2
      let r : ℕ := u * v
      let m : ℕ := r * h
      m ≤ U ∧
        (match l.val with
          | 0 => u = 1 ∧ v = 1
          | 1 | 2 | 3 => u = 1 ∧ v.Prime ∧ z ≤ (v : ℝ)
          | 4 => u.Prime ∧ v.Prime ∧ z ≤ (u : ℝ) ∧ u < v
          | _ => u.Prime ∧ v.Prime ∧ z ≤ (u : ℝ) ∧ u ≤ v) ∧
        (r : ℝ) < H ∧ 1 < h ∧ ((max 1 (h.primeFactors.sup id) : ℕ) : ℝ) < z ∧
        ((m / h.minFac : ℕ) : ℝ) < H ∧ H ≤ (m : ℝ))
    let B := (Fintype.piFinset (fun _ : Fin 3 => C)).filter (fun b : Fin 3 → ℕ =>
      let s : ℕ := b 0
      let d : ℕ := b 1
      let k : ℕ := b 2
      let n : ℕ := s * d * k
      n ≤ U ∧ (if l.val ≤ 1 then s = 1 else s.Prime ∧ z ≤ (s : ℝ)) ∧ (s : ℝ) < S)
    let feature (a b : Fin 3 → ℕ) : Fin 7 → ℕ :=
      ![a 0 * a 1 * a 2, (a 2).minFac, if l.val ≤ 3 then a 1 else a 0,
        b 0 * b 1 * b 2, b 0 * b 1, max 1 ((b 1).primeFactors.sup id), b 0]
    let Good (f : Fin 7 → ℕ) : Prop :=
      f 5 < f 1 ∧ M0 < ((f 0 * f 4 : ℕ) : ℝ) ∧
        x ≤ ((f 0 * f 3 : ℕ) : ℝ) ∧ ((f 0 * f 3 : ℕ) : ℝ) ≤ 2 * x ∧
        match l.val with
        | 2 => f 6 < f 2 ∧ ((f 2 * f 6 : ℕ) : ℝ) < H
        | 3 => f 6 < f 2 ∧ Bthreshold < ((f 2 * f 6 : ℕ) : ℝ)
        | 4 => f 6 < f 2
        | 5 => f 2 < f 6
        | _ => True
    let S0 : ArithmeticFunction ℝ :=
      ⟨fun n => if (n : ℝ) ≤ M0 then
        ∑ ps ∈ siftedPrimeTuples x l, ∑ d ∈ n.divisorsAntidiagonal,
          if d.1 = ps.prod then smallPrimeMobius z d.2 else 0 else 0, by simp⟩
    (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
      Finsupp.single n
        ((siftedTheta x l (fun _ => 1) n -
          (S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ)) =
      ∑ a ∈ A, ∑ b ∈ B,
        Finsupp.single (feature a b 0 * feature a b 3)
          ((if Good (feature a b) then
            (ArithmeticFunction.moebius (a 2) : ℝ) *
              (ArithmeticFunction.moebius (b 1) : ℝ) else 0 : ℝ) : ℂ) := by
  intro H z M0 S Bthreshold U C A B feature Good S0
  let W := Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
  let C2 := Finset.Icc 1 ⌊2 * x⌋₊
  let cube := Fintype.piFinset (fun _ : Fin 3 => C)
  let ps (u v s : ℕ) : List ℕ := match l.val with
    | 0 => [] | 1 => [v] | 2 => [v, s] | 3 => [v, s]
    | 4 => [v, u, s] | _ => [s, u, v]
  let Dummy (u v s : ℕ) : Prop := match l.val with
    | 0 => u = 1 ∧ v = 1 ∧ s = 1
    | 1 => u = 1 ∧ s = 1 | 2 => u = 1 | 3 => u = 1 | _ => True
  let NamedA (u v : ℕ) : Prop := match l.val with
    | 0 => u = 1 ∧ v = 1
    | 1 | 2 | 3 => u = 1 ∧ v.Prime ∧ z ≤ (v : ℝ)
    | 4 => u.Prime ∧ v.Prime ∧ z ≤ (u : ℝ) ∧ u < v
    | _ => u.Prime ∧ v.Prime ∧ z ≤ (u : ℝ) ∧ u ≤ v
  let NamedB (s : ℕ) : Prop := if l.val ≤ 1 then s = 1 else s.Prime ∧ z ≤ (s : ℝ)
  let Cross (u v s : ℕ) : Prop := match l.val with
    | 2 => s < v ∧ ((v * s : ℕ) : ℝ) < H
    | 3 => s < v ∧ Bthreshold < ((v * s : ℕ) : ℝ)
    | 4 => s < u | 5 => u < s | _ => True
  let RA (u v h : ℕ) : Prop :=
    u * v * h ≤ U ∧ NamedA u v ∧ ((u * v : ℕ) : ℝ) < H ∧ 1 < h ∧
      ((max 1 (h.primeFactors.sup id) : ℕ) : ℝ) < z ∧
      ((u * v * h / h.minFac : ℕ) : ℝ) < H ∧ H ≤ ((u * v * h : ℕ) : ℝ)
  let RB (s d k : ℕ) : Prop := s * d * k ≤ U ∧ NamedB s ∧ (s : ℝ) < S
  let Raw (n : ℕ) (zs : List ℕ) (h d k : ℕ) : Prop :=
    zs.prod * h * d * k = n ∧ 1 < h ∧
      ((max 1 (h.primeFactors.sup id) : ℕ) : ℝ) < z ∧
      (((siftedPrimeGroups l zs).1 * h : ℕ) : ℝ) / (h.minFac : ℝ) < H ∧
      H ≤ (((siftedPrimeGroups l zs).1 * h : ℕ) : ℝ) ∧
      max 1 (d.primeFactors.sup id) < h.minFac ∧
      M0 < (((siftedPrimeGroups l zs).1 * (siftedPrimeGroups l zs).2 * h * d : ℕ) : ℝ)
  let U0 (zs : List ℕ) : ArithmeticFunction ℝ :=
    ⟨fun r => if r = 0 then 0 else
      if r = (siftedPrimeGroups l zs).1 then 1 else 0, by simp⟩
  let V0 (zs : List ℕ) : ArithmeticFunction ℝ :=
    ⟨fun s => if s = 0 then 0 else
      if s = (siftedPrimeGroups l zs).2 then 1 else 0, by simp⟩
  have hxpos : 0 < x := zero_lt_one.trans hx
  have h2nonneg : 0 ≤ 2 * x := by positivity
  have hUone : 1 ≤ U := (Nat.one_le_floor_iff (8 * x)).mpr (by linarith)
  have h2U : ⌊2 * x⌋₊ ≤ U := Nat.floor_mono (by linarith)
  have hU : ⌈H⌉₊ ≤ U := by
    have hHle : H ≤ x := Real.rpow_le_self_of_one_le hx.le (by norm_num)
    have hceil : (⌈H⌉₊ : ℝ) < H + 1 := Nat.ceil_lt_add_one (by positivity)
    exact Nat.le_floor (by linarith)
  have hCsub : C2 ⊆ C := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans h2U⟩
  have hW (n : ℕ) : n ∈ W ↔ x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x := by
    simp only [W, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff h2nonneg]
  have hcuts (u v s : ℕ) :
      (Dummy u v s ∧ ps u v s ∈ siftedPrimeTuples x l) ↔
        NamedA u v ∧ ((u * v : ℕ) : ℝ) < H ∧ NamedB s ∧ (s : ℝ) < S ∧
          Cross u v s := harman_named_factor_cuts x hx l u v s
  have hgroups (u v s : ℕ) (hd : Dummy u v s) :
      siftedPrimeGroups l (ps u v s) = (u * v, s) ∧ (ps u v s).prod = u * v * s := by
    fin_cases l
    · change u = 1 ∧ v = 1 ∧ s = 1 at hd
      rcases hd with ⟨rfl, rfl, rfl⟩
      simp [ps, siftedPrimeGroups]
    · change u = 1 ∧ s = 1 at hd
      rcases hd with ⟨rfl, rfl⟩
      simp [ps, siftedPrimeGroups]
    · change u = 1 at hd
      subst u
      simp [ps, siftedPrimeGroups]
    · change u = 1 at hd
      subst u
      simp [ps, siftedPrimeGroups]
    · simp [ps, siftedPrimeGroups, Nat.mul_comm]
      ring
    · simp [ps, siftedPrimeGroups, Nat.mul_comm, Nat.mul_left_comm]
  have hgood (u v h s d k : ℕ) :
      Good (feature ![u, v, h] ![s, d, k]) ↔
        max 1 (d.primeFactors.sup id) < h.minFac ∧
          M0 < (((u * v * h) * (s * d) : ℕ) : ℝ) ∧
          x ≤ (((u * v * h) * (s * d * k) : ℕ) : ℝ) ∧
          (((u * v * h) * (s * d * k) : ℕ) : ℝ) ≤ 2 * x ∧ Cross u v s := by
    fin_cases l <;> rfl
  have henum (w : List ℕ → ℝ) :
      (∑ zs ∈ siftedPrimeTuples x l, w zs) =
        ∑ u ∈ C, ∑ v ∈ C, ∑ s ∈ C,
          if Dummy u v s ∧ ps u v s ∈ siftedPrimeTuples x l then w (ps u v s) else 0 := by
    have he := siftedPrimeTuples_named_enumeration x hx l U hU hUone w
    dsimp only at he
    fin_cases l
    · rw [Finset.sum_comm] at he
      simpa only [Dummy, ps, and_left_comm] using he
    · rw [Finset.sum_comm] at he
      simpa only [Dummy, ps] using he
    · rw [Finset.sum_comm] at he
      simpa only [Dummy, ps] using he
    · rw [Finset.sum_comm] at he
      simpa only [Dummy, ps] using he
    · simpa only [Dummy, ps] using he
    · simpa only [Dummy, ps] using he
  have hcube (f : (Fin 3 → ℕ) → ℝ) :
      (∑ a ∈ cube, f a) = ∑ u ∈ C, ∑ v ∈ C, ∑ h ∈ C, f ![u, v, h] := by
    calc
      _ = ∑ t ∈ C ×ˢ (C ×ˢ C), f ![t.1, t.2.1, t.2.2] := by
        symm
        refine Finset.sum_bij (fun t _ => ![t.1, t.2.1, t.2.2]) ?_ ?_ ?_
          (fun _ _ => rfl)
        · intro t ht
          obtain ⟨hu, hvh⟩ := Finset.mem_product.mp ht
          obtain ⟨hv, hh⟩ := Finset.mem_product.mp hvh
          apply Fintype.mem_piFinset.mpr
          intro i
          fin_cases i <;> assumption
        · intro t _ht t' _ht' heq
          exact Prod.ext (congrFun heq 0)
            (Prod.ext (congrFun heq 1) (congrFun heq 2))
        · intro a ha
          have haC := Fintype.mem_piFinset.mp ha
          refine ⟨(a 0, (a 1, a 2)), Finset.mem_product.mpr
            ⟨haC 0, Finset.mem_product.mpr ⟨haC 1, haC 2⟩⟩, ?_⟩
          funext i
          fin_cases i <;> rfl
      _ = _ := by simp only [Finset.sum_product]
  have hext (n : ℕ) (hn : n ≤ ⌊2 * x⌋₊)
      (zs : List ℕ) (hzs : zs ∈ siftedPrimeTuples x l) :
      (∑ h ∈ C2, ∑ d ∈ C2, ∑ k ∈ C2,
        if Raw n zs h d k then
          (ArithmeticFunction.moebius h : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0) =
      ∑ h ∈ C, ∑ d ∈ C, ∑ k ∈ C,
        if Raw n zs h d k then
          (ArithmeticFunction.moebius h : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0 := by
    obtain ⟨hr, hs, hp, _, _, _⟩ := siftedPrimeTuples_group_bounds x hx l zs hzs
    have hpPos : 0 < zs.prod := hp ▸ Nat.mul_pos hr hs
    calc
      _ = ∑ t ∈ C2 ×ˢ (C2 ×ˢ C2),
          if Raw n zs t.1 t.2.1 t.2.2 then
            (ArithmeticFunction.moebius t.1 : ℝ) *
              (ArithmeticFunction.moebius t.2.1 : ℝ) else 0 := by
        simp only [Finset.sum_product]
      _ = ∑ t ∈ C ×ˢ (C ×ˢ C),
          if Raw n zs t.1 t.2.1 t.2.2 then
            (ArithmeticFunction.moebius t.1 : ℝ) *
              (ArithmeticFunction.moebius t.2.1 : ℝ) else 0 := by
        apply Finset.sum_subset
        · intro t ht
          obtain ⟨hh, hdk⟩ := Finset.mem_product.mp ht
          obtain ⟨hd, hk⟩ := Finset.mem_product.mp hdk
          exact Finset.mem_product.mpr ⟨hCsub hh,
            Finset.mem_product.mpr ⟨hCsub hd, hCsub hk⟩⟩
        · intro t ht hnot
          by_cases hraw : Raw n zs t.1 t.2.1 t.2.2
          · obtain ⟨hh, hdk⟩ := Finset.mem_product.mp ht
            obtain ⟨hd, hk⟩ := Finset.mem_product.mp hdk
            have hhpos : 0 < t.1 := (Finset.mem_Icc.mp hh).1
            have hdpos : 0 < t.2.1 := (Finset.mem_Icc.mp hd).1
            have hkpos : 0 < t.2.2 := (Finset.mem_Icc.mp hk).1
            have hnpos : 0 < n := hraw.1 ▸
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpPos hhpos) hdpos) hkpos
            have hbound (m : ℕ) (hm : 0 < m) (hmd : m ∣ n) : m ∈ C2 :=
              Finset.mem_Icc.mpr ⟨hm, (Nat.le_of_dvd hnpos hmd).trans hn⟩
            have hhdiv : t.1 ∣ n := by
              refine ⟨zs.prod * t.2.1 * t.2.2, ?_⟩
              rw [← hraw.1]
              ring
            have hddiv : t.2.1 ∣ n := by
              refine ⟨zs.prod * t.1 * t.2.2, ?_⟩
              rw [← hraw.1]
              ring
            have hkdiv : t.2.2 ∣ n := by
              refine ⟨zs.prod * t.1 * t.2.1, ?_⟩
              rw [← hraw.1]
              ring
            exact (hnot (Finset.mem_product.mpr ⟨hbound _ hhpos hhdiv,
              Finset.mem_product.mpr ⟨hbound _ hdpos hddiv, hbound _ hkpos hkdiv⟩⟩)).elim
          · exact ite_eq_right hraw
      _ = _ := by simp only [Finset.sum_product]
  have hshort (n : ℕ) :
      (S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
        ∑ zs ∈ siftedPrimeTuples x l,
          (harmanA0 (U0 zs) (V0 zs) z M0 *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    have he := (sifted_short_harmanA0_arithmetic_identity x hx l).2
    change S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
      ∑ zs ∈ siftedPrimeTuples x l,
        harmanA0 (U0 zs) (V0 zs) z M0 *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) at he
    let ev : ArithmeticFunction ℝ →+ ℝ :=
      { toFun := fun F => F n
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change ev (S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) = _
    rw [he, map_sum]
    rfl
  have hrawCoefficient (n : ℕ) (hn : n ≤ ⌊2 * x⌋₊) :
      siftedTheta x l (fun _ => 1) n -
          (S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
        ∑ zs ∈ siftedPrimeTuples x l, ∑ h ∈ C, ∑ d ∈ C, ∑ k ∈ C,
          if Raw n zs h d k then
            (ArithmeticFunction.moebius h : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0 := by
    have he := (siftedTheta_restricted_harman_raw_long_identity x hx l (fun _ => 1) n hn).2
    change siftedTheta x l (fun _ => 1) n =
      (∑ zs ∈ siftedPrimeTuples x l, 1 *
        (harmanA0 (U0 zs) (V0 zs) z M0 *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n) +
      ∑ zs ∈ siftedPrimeTuples x l, 1 * ∑ h ∈ C2, ∑ d ∈ C2, ∑ k ∈ C2,
        if Raw n zs h d k then
          (ArithmeticFunction.moebius h : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0 at he
    simp only [one_mul] at he
    rw [hshort]
    calc
      _ = ∑ zs ∈ siftedPrimeTuples x l, ∑ h ∈ C2, ∑ d ∈ C2, ∑ k ∈ C2,
          if Raw n zs h d k then
            (ArithmeticFunction.moebius h : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0 := by
        linarith [he]
      _ = _ := Finset.sum_congr rfl (fun zs hzs => hext n hn zs hzs)
  have hgate (n : ℕ) (hn : n ∈ W) (u v h s d k : ℕ) :
      ((Dummy u v s ∧ ps u v s ∈ siftedPrimeTuples x l) ∧ Raw n (ps u v s) h d k) ↔
        RA u v h ∧ RB s d k ∧
          feature ![u, v, h] ![s, d, k] 0 * feature ![u, v, h] ![s, d, k] 3 = n ∧
          Good (feature ![u, v, h] ![s, d, k]) := by
    have hnreal := (hW n).mp hn
    have hnpos : 0 < n := Nat.cast_pos.mp (hxpos.trans_le hnreal.1)
    have hnU : n ≤ U := (Finset.mem_Icc.mp hn).2.trans h2U
    have hquot : ((u * v * h / h.minFac : ℕ) : ℝ) =
        ((u * v * h : ℕ) : ℝ) / (h.minFac : ℝ) :=
      Nat.cast_div_charZero (dvd_mul_of_dvd_right (Nat.minFac_dvd h) (u * v))
    have hbound (heq : (u * v * h) * (s * d * k) = n) :
        u * v * h ≤ U ∧ s * d * k ≤ U := by
      constructor
      · exact (Nat.le_of_dvd hnpos ⟨s * d * k, heq.symm⟩).trans hnU
      · exact (Nat.le_of_dvd hnpos ⟨u * v * h, by rw [← heq]; ring⟩).trans hnU
    constructor
    · rintro ⟨hnamed, hraw⟩
      obtain ⟨hna, hrH, hnb, hsS, hcross⟩ := (hcuts u v s).mp hnamed
      obtain ⟨hgrp, hprod⟩ := hgroups u v s hnamed.1
      dsimp only [Raw] at hraw
      rw [hgrp, hprod] at hraw
      obtain ⟨heq, hhone, hhP, hhquot, hhH, hdP, hM⟩ := hraw
      have hmn : (u * v * h) * (s * d * k) = n := by
        calc
          _ = u * v * s * h * d * k := by ring
          _ = n := heq
      obtain ⟨hmU, hnBU⟩ := hbound hmn
      refine ⟨⟨hmU, hna, hrH, hhone, hhP, by simpa only [hquot] using hhquot, hhH⟩,
        ⟨hnBU, hnb, hsS⟩, hmn, (hgood u v h s d k).mpr ?_⟩
      refine ⟨hdP, ?_, ?_, ?_, hcross⟩
      · convert hM using 1
        congr 1
        ring
      · simpa only [hmn] using hnreal.1
      · simpa only [hmn] using hnreal.2
    · rintro ⟨⟨_hmU, hna, hrH, hhone, hhP, hhquot, hhH⟩,
        ⟨_hnBU, hnb, hsS⟩, heq, hg⟩
      obtain ⟨hdP, hM, _hlo, _hhi, hcross⟩ := (hgood u v h s d k).mp hg
      have hnamed := (hcuts u v s).mpr ⟨hna, hrH, hnb, hsS, hcross⟩
      obtain ⟨hgrp, hprod⟩ := hgroups u v s hnamed.1
      refine ⟨hnamed, ?_⟩
      dsimp only [Raw]
      rw [hgrp, hprod]
      refine ⟨?_, hhone, hhP, by simpa only [hquot] using hhquot, hhH, hdP, ?_⟩
      · change (u * v * h) * (s * d * k) = n at heq
        calc
          _ = (u * v * h) * (s * d * k) := by ring
          _ = n := heq
      · convert hM using 1
        congr 1
        ring
  have hbox (n : ℕ) :
      (∑ a ∈ A, ∑ b ∈ B,
        if feature a b 0 * feature a b 3 = n ∧ Good (feature a b) then
          (ArithmeticFunction.moebius (a 2) : ℝ) *
            (ArithmeticFunction.moebius (b 1) : ℝ) else 0) =
      ∑ u ∈ C, ∑ v ∈ C, ∑ h ∈ C, ∑ s ∈ C, ∑ d ∈ C, ∑ k ∈ C,
        if RA u v h ∧ RB s d k ∧
            feature ![u, v, h] ![s, d, k] 0 * feature ![u, v, h] ![s, d, k] 3 = n ∧
            Good (feature ![u, v, h] ![s, d, k]) then
          (ArithmeticFunction.moebius h : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0 := by
    change (∑ a ∈ cube.filter (fun a => RA (a 0) (a 1) (a 2)),
      ∑ b ∈ cube.filter (fun b => RB (b 0) (b 1) (b 2)),
        if feature a b 0 * feature a b 3 = n ∧ Good (feature a b) then
          (ArithmeticFunction.moebius (a 2) : ℝ) *
            (ArithmeticFunction.moebius (b 1) : ℝ) else 0) = _
    simp only [Finset.sum_filter]
    simp_rw [hcube, Finset.ite_sum_zero, ← ite_and]
    rfl
  have hreal (n : ℕ) :
      (if n ∈ W then siftedTheta x l (fun _ => 1) n -
          (S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n else 0) =
      ∑ a ∈ A, ∑ b ∈ B,
        if feature a b 0 * feature a b 3 = n ∧ Good (feature a b) then
          (ArithmeticFunction.moebius (a 2) : ℝ) *
            (ArithmeticFunction.moebius (b 1) : ℝ) else 0 := by
    by_cases hn : n ∈ W
    · rw [ite_eq_left hn, hrawCoefficient n (Finset.mem_Icc.mp hn).2, hbox]
      calc
        _ = ∑ u ∈ C, ∑ v ∈ C, ∑ s ∈ C,
            if Dummy u v s ∧ ps u v s ∈ siftedPrimeTuples x l then
              ∑ h ∈ C, ∑ d ∈ C, ∑ k ∈ C,
                if Raw n (ps u v s) h d k then
                  (ArithmeticFunction.moebius h : ℝ) *
                    (ArithmeticFunction.moebius d : ℝ) else 0
            else 0 := henum (fun zs => ∑ h ∈ C, ∑ d ∈ C, ∑ k ∈ C,
              if Raw n zs h d k then
                (ArithmeticFunction.moebius h : ℝ) *
                  (ArithmeticFunction.moebius d : ℝ) else 0)
        _ = ∑ u ∈ C, ∑ v ∈ C, ∑ s ∈ C, ∑ h ∈ C, ∑ d ∈ C, ∑ k ∈ C,
            if (Dummy u v s ∧ ps u v s ∈ siftedPrimeTuples x l) ∧
                Raw n (ps u v s) h d k then
              (ArithmeticFunction.moebius h : ℝ) *
                (ArithmeticFunction.moebius d : ℝ) else 0 := by
          simp only [Finset.ite_sum_zero, ← ite_and]
        _ = ∑ u ∈ C, ∑ v ∈ C, ∑ h ∈ C, ∑ s ∈ C, ∑ d ∈ C, ∑ k ∈ C,
            if (Dummy u v s ∧ ps u v s ∈ siftedPrimeTuples x l) ∧
                Raw n (ps u v s) h d k then
              (ArithmeticFunction.moebius h : ℝ) *
                (ArithmeticFunction.moebius d : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro u _hu
          apply Finset.sum_congr rfl
          intro v _hv
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro u _hu
          apply Finset.sum_congr rfl
          intro v _hv
          apply Finset.sum_congr rfl
          intro h _hh
          apply Finset.sum_congr rfl
          intro s _hs
          apply Finset.sum_congr rfl
          intro d _hd
          apply Finset.sum_congr rfl
          intro k _hk
          simp only [hgate n hn u v h s d k]
    · rw [ite_eq_right hn]
      symm
      apply Finset.sum_eq_zero
      intro a _ha
      apply Finset.sum_eq_zero
      intro b _hb
      apply ite_eq_right
      rintro ⟨heq, hg⟩
      apply hn
      apply (hW n).mpr
      have hlo : x ≤ ((feature a b 0 * feature a b 3 : ℕ) : ℝ) := hg.2.2.1
      have hhi : ((feature a b 0 * feature a b 3 : ℕ) : ℝ) ≤ 2 * x := hg.2.2.2.1
      exact ⟨heq ▸ hlo, heq ▸ hhi⟩
  ext n
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  have he := congrArg (fun r : ℝ => (r : ℂ)) (hreal n)
  simpa only [W, Complex.ofReal_sum, apply_ite, Complex.ofReal_zero, ← ite_and] using he

open Classical in
theorem sifted_long_pure_power_distribution
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ) (hσ : 0 < σ)
    (hσa : (1 / 2 : ℝ) - σ < 40481 / 100000)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ l : Fin 6,
      let z := x ^ ((9519 : ℝ) / 50000)
      let M0 := x ^ (1 - (1058 : ℝ) / 3125)
      let S0 : ArithmeticFunction ℝ :=
        ⟨fun n => if (n : ℝ) ≤ M0 then
          ∑ ps ∈ siftedPrimeTuples x l, ∑ d ∈ n.divisorsAntidiagonal,
            if d.1 = ps.prod then smallPrimeMobius z d.2 else 0 else 0, by simp⟩
      let ρx : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        Finsupp.single n
          (((siftedTheta x l (fun _ => 1) n -
            (S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ)) : ℂ)
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
            q ∣ (∏ p ∈ I, p) ∧ Nonempty
              (DenseDivisibilityWitness
                ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ j q)),
          ‖fullDiscrepancy ρx q a‖) ≤ K * x / (Real.log x) ^ A := by
  intro A hA
  have hAmass : 0 < A + 2 := by linarith
  obtain ⟨D, E, hD, hE, Km, Xm, hKm, hXm, hmass⟩ :=
    harman_uniform_boundary_mass_log_saving (A + 2) hAmass
  let J : ℕ := 7 * (D + E + 1)
  let Abox : ℝ := A + (J : ℝ)
  have hAbox : 0 < Abox := by
    dsimp only [Abox]
    exact add_pos_of_pos_of_nonneg hA (Nat.cast_nonneg J)
  obtain ⟨Kb, Xb, hKb, _hXb, hbox⟩ :=
    sifted_long_active_feature_cell_log_saving hDeligne j sieveOmega δ σ
      hω hδ hσ hσa hsource Abox hAbox
  let K : ℝ := 2 * (20 : ℝ) ^ 7 * Kb + 56 * Km
  let X : ℝ := max Xm Xb
  have hK : 0 < K := by dsimp only [K]; positivity
  have hX : Real.exp 100 ≤ X := hXm.trans (le_max_left _ _)
  refine ⟨K, X, hK, hX, ?_⟩
  intro x hx l
  have hxm : Xm ≤ x := (le_max_left _ _).trans hx
  have hxb : Xb ≤ x := (le_max_right _ _).trans hx
  have hx100 : Real.exp 100 ≤ x := hX.trans hx
  have hxpos : 0 < x := (Real.exp_pos 100).trans_le hx100
  have hxone : 1 < x :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 100)).trans_le hx100
  have hlog100 : 100 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx100
  have hlogone : 1 ≤ Real.log x := by linarith only [hlog100]
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlogone
  have hx2 : Real.exp 2 ≤ x :=
    (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 100)).trans hx100
  let H := x ^ ((40481 : ℝ) / 100000)
  let z := x ^ ((9519 : ℝ) / 50000)
  let M0 := x ^ (1 - (1058 : ℝ) / 3125)
  let S := x ^ (1 - (1058 : ℝ) / 3125 - (40481 : ℝ) / 100000)
  let Bthreshold := x ^ ((59519 : ℝ) / 100000)
  let U := ⌊8 * x⌋₊
  let C := Finset.Icc 1 U
  let TA := (Fintype.piFinset (fun _ : Fin 3 => C)).filter (fun a : Fin 3 → ℕ =>
    let u := a 0
    let v := a 1
    let h₀ := a 2
    let r := u * v
    let m := r * h₀
    m ≤ U ∧
      (match l.val with
        | 0 => u = 1 ∧ v = 1
        | 1 | 2 | 3 => u = 1 ∧ v.Prime ∧ z ≤ (v : ℝ)
        | 4 => u.Prime ∧ v.Prime ∧ z ≤ (u : ℝ) ∧ u < v
        | _ => u.Prime ∧ v.Prime ∧ z ≤ (u : ℝ) ∧ u ≤ v) ∧
      (r : ℝ) < H ∧ 1 < h₀ ∧ ((max 1 (h₀.primeFactors.sup id) : ℕ) : ℝ) < z ∧
      ((m / h₀.minFac : ℕ) : ℝ) < H ∧ H ≤ (m : ℝ))
  let TB := (Fintype.piFinset (fun _ : Fin 3 => C)).filter (fun b : Fin 3 → ℕ =>
    let s := b 0
    let d := b 1
    let k := b 2
    let n := s * d * k
    n ≤ U ∧ (if l.val ≤ 1 then s = 1 else s.Prime ∧ z ≤ (s : ℝ)) ∧ (s : ℝ) < S)
  let feature (a b : Fin 3 → ℕ) : Fin 7 → ℕ :=
    ![a 0 * a 1 * a 2, (a 2).minFac, if l.val ≤ 3 then a 1 else a 0,
      b 0 * b 1 * b 2, b 0 * b 1, max 1 ((b 1).primeFactors.sup id), b 0]
  let Good (f : Fin 7 → ℕ) : Prop :=
    f 5 < f 1 ∧ M0 < ((f 0 * f 4 : ℕ) : ℝ) ∧
      x ≤ ((f 0 * f 3 : ℕ) : ℝ) ∧ ((f 0 * f 3 : ℕ) : ℝ) ≤ 2 * x ∧
      match l.val with
      | 2 => f 6 < f 2 ∧ ((f 2 * f 6 : ℕ) : ℝ) < H
      | 3 => f 6 < f 2 ∧ Bthreshold < ((f 2 * f 6 : ℕ) : ℝ)
      | 4 => f 6 < f 2
      | 5 => f 2 < f 6
      | _ => True
  let S0 : ArithmeticFunction ℝ :=
    ⟨fun n => if (n : ℝ) ≤ M0 then
      ∑ ps ∈ siftedPrimeTuples x l, ∑ d ∈ n.divisorsAntidiagonal,
        if d.1 = ps.prod then smallPrimeMobius z d.2 else 0 else 0, by simp⟩
  let ρx : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
    Finsupp.single n
      ((siftedTheta x l (fun _ => 1) n -
        (S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ)
  let T := TA ×ˢ TB
  let value (t : (Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
    feature t.1 t.2 0 * feature t.1 t.2 3
  let weight (t : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : ℝ :=
    (ArithmeticFunction.moebius (t.1 2) : ℝ) *
      (ArithmeticFunction.moebius (t.2 1) : ℝ)
  let good (t : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : Prop := Good (feature t.1 t.2)
  have hfeature (t : (Fin 3 → ℕ) × (Fin 3 → ℕ)) (ht : t ∈ T) :
      ∀ r : Fin 7, 1 ≤ feature t.1 t.2 r ∧ feature t.1 t.2 r ≤ U := by
    clear hmass hbox
    obtain ⟨hta, htb⟩ := Finset.mem_product.mp ht
    obtain ⟨hpa, hca⟩ := Finset.mem_filter.mp hta
    obtain ⟨hpb, hcb⟩ := Finset.mem_filter.mp htb
    exact harman_long_feature_bounds l U t.1 t.2
      (fun i => Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hpa) i))
      (fun i => Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hpb) i))
      hca.1 hcb.1
  have hρ : ρx = ∑ t ∈ T, Finsupp.single (value t)
      (if good t then (weight t : ℂ) else 0) := by
    clear hmass hbox
    have hid := sifted_long_independent_factor_identity x hxone l
    change ρx = ∑ a ∈ TA, ∑ d ∈ TB,
      Finsupp.single (feature a d 0 * feature a d 3)
        ((if Good (feature a d) then
          (ArithmeticFunction.moebius (a 2) : ℝ) *
            (ArithmeticFunction.moebius (d 1) : ℝ) else 0 : ℝ) : ℂ) at hid
    rw [hid]
    change _ = ∑ t ∈ TA ×ˢ TB, Finsupp.single (value t)
      (if good t then (weight t : ℂ) else 0)
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro d _hd
    congr 1
    change ((if Good (feature a d) then weight (a, d) else 0 : ℝ) : ℂ) =
      if Good (feature a d) then (weight (a, d) : ℂ) else 0
    split_ifs <;> rfl
  let L : ℕ := ⌊Real.log x⌋₊ ^ E
  let h : ℝ := (Real.log x) ^ (-(D : ℝ))
  have hU : 1 ≤ U := Nat.le_floor
    (show ((1 : ℕ) : ℝ) ≤ 8 * x by norm_num; linarith only [hxone])
  have hL : 1 ≤ L := one_le_pow₀
    (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ Real.log x by
      simpa only [Nat.cast_one] using hlogone))
  have hh : 0 < h := Real.rpow_pos_of_pos hlogpos _
  have hh1 : h ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlogone (neg_nonpos.mpr (Nat.cast_nonneg D))
  obtain ⟨N, b, lo, hi, hN, hindex, hcell, hsingleton, hlow,
    _hopenends, _hhighends, horder, hdiameter, hlowends, hends⟩ :=
      harman_positive_feature_mesh U L h hU hL hh hh1
  let key (t : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : Fin 7 → ℕ :=
    fun r => b (feature t.1 t.2 r)
  let labels := T.image key
  let cell (c : Fin 7 → ℕ) := T.filter (fun t => key t = c)
  let interior := labels.filter (fun c => ∀ t ∈ cell c, good t)
  let boundary := labels.filter (fun c =>
    (∃ t ∈ cell c, good t) ∧ ∃ t ∈ cell c, ¬good t)
  let signed (c : Fin 7 → ℕ) : ℕ →₀ ℂ :=
    ∑ t ∈ cell c, Finsupp.single (value t) (weight t : ℂ)
  let positive (c : Fin 7 → ℕ) : ℕ →₀ ℂ :=
    ∑ t ∈ cell c, Finsupp.single (value t) ((|weight t| : ℝ) : ℂ)
  have hlabelcard : labels.card ≤ N ^ 7 :=
    harman_seven_feature_label_card_le T (fun t => feature t.1 t.2)
      U N b hfeature hindex
  have hlabelpoly : (N : ℝ) ^ 7 ≤ (20 : ℝ) ^ 7 * (Real.log x) ^ J :=
    harman_feature_mesh_seven_label_polylog D E hD hE x hx2 N hN
  have hmassx := hmass x hxm
  have hboundarymass :
      (∑ c ∈ boundary, ∑ t ∈ cell c, |weight t|) ≤
        7 * Km * x / (Real.log x) ^ (A + 2) :=
    harman_long_mixed_cell_mass_le x (A + 2) Km h L l
      hx100 hL hh.le hh1 hmassx.1 hmassx.2 b lo hi
      hlow hsingleton horder hdiameter hends
  clear hmass hmassx
  change ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
    ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
      (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧ Nonempty
            (DenseDivisibilityWitness
              ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ j q)),
        ‖fullDiscrepancy ρx q a‖) ≤ K * x / (Real.log x) ^ A
  intro I hI a ha
  let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
    q ∣ (∏ p ∈ I, p) ∧ Nonempty
      (DenseDivisibilityWitness
        ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ j q))
  change (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤ K * x / (Real.log x) ^ A
  have hcover := signed_finite_box_discrepancy_cover T key value weight good Q (fun _ => a)
  change (∑ q ∈ Q,
      ‖fullDiscrepancy
        (∑ t ∈ T, Finsupp.single (value t) (if good t then (weight t : ℂ) else 0))
        q a‖) ≤
      (∑ c ∈ interior, ∑ q ∈ Q, ‖fullDiscrepancy (signed c) q a‖) +
        (∑ c ∈ boundary, ∑ q ∈ Q, ‖fullDiscrepancy (positive c) q a‖) +
        2 * (∑ c ∈ boundary, ∑ t ∈ cell c, |weight t|) *
          ∑ q ∈ Q, 1 / (q.totient : ℝ) at hcover
  rw [← hρ] at hcover
  have hactive (c : Fin 7 → ℕ)
      (hc : (∃ t ∈ cell c, good t)) :
      ∃ a ∈ TA, ∃ d ∈ TB, Good (feature a d) ∧
        ∀ r : Fin 7, b (feature a d r) = c r := by
    obtain ⟨t, ht, hgood⟩ := hc
    obtain ⟨htT, htc⟩ := Finset.mem_filter.mp ht
    obtain ⟨hta, htd⟩ := Finset.mem_product.mp htT
    exact ⟨t.1, hta, t.2, htd, hgood, fun r => congrFun htc r⟩
  have hactiveInterior (c : Fin 7 → ℕ) (hc : c ∈ interior) :
      ∃ t ∈ cell c, good t := by
    obtain ⟨hcLabel, hcGood⟩ := Finset.mem_filter.mp hc
    obtain ⟨t, ht, htc⟩ := Finset.mem_image.mp hcLabel
    have htcell : t ∈ cell c := Finset.mem_filter.mpr ⟨ht, htc⟩
    exact ⟨t, htcell, hcGood t htcell⟩
  have hfiltered (c : Fin 7 → ℕ)
      (f : ((Fin 3 → ℕ) × (Fin 3 → ℕ)) → ℂ) :
      (∑ t ∈ cell c, Finsupp.single (value t) (f t)) =
        ∑ aa ∈ TA, ∑ d ∈ TB,
          Finsupp.single (feature aa d 0 * feature aa d 3)
            (if ∀ r : Fin 7, b (feature aa d r) = c r then f (aa, d) else 0) := by
    change (∑ t ∈ T.filter (fun t => key t = c),
      Finsupp.single (value t) (f t)) = _
    rw [Finset.sum_filter]
    change (∑ t ∈ TA ×ˢ TB,
      if key t = c then Finsupp.single (value t) (f t) else 0) = _
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro aa _haa
    apply Finset.sum_congr rfl
    intro d _hd
    by_cases heq : key (aa, d) = c
    · have heq' : ∀ r : Fin 7, b (feature aa d r) = c r :=
        fun r => congrFun heq r
      simp only [ite_eq_left heq, ite_eq_left heq']
      rfl
    · have heq' : ¬∀ r : Fin 7, b (feature aa d r) = c r :=
        fun heq' => heq (funext heq')
      simp only [ite_eq_right heq, ite_eq_right heq', Finsupp.single_zero]
  have hcellbound (c : Fin 7 → ℕ) (hc : ∃ t ∈ cell c, good t)
      (takeAbs : Bool) :
      (∑ q ∈ Q,
        ‖fullDiscrepancy
          (∑ t ∈ cell c, Finsupp.single (value t)
            ((if takeAbs then |weight t| else weight t : ℝ) : ℂ)) q a‖) ≤
        Kb * x / (Real.log x) ^ Abox := by
    have hb := hbox x hxb l L b lo hi h hh hh1 hcell hlowends hends
      c (hactive c hc) takeAbs I hI a ha
    have hcoeff (aa d : Fin 3 → ℕ) :
        ((if takeAbs then |weight (aa, d)| else weight (aa, d) : ℝ) : ℂ) =
          ((if takeAbs then |ArithmeticFunction.moebius (aa 2)|
            else ArithmeticFunction.moebius (aa 2) : ℤ) : ℂ) *
          ((if takeAbs then |ArithmeticFunction.moebius (d 1)|
            else ArithmeticFunction.moebius (d 1) : ℤ) : ℂ) := by
      clear * - aa d takeAbs weight
      cases takeAbs
      · dsimp only [Bool.false_eq_true, ite_false, weight]
        norm_cast
      · simp only [ite_true, weight]
        rw [abs_mul, Complex.ofReal_mul]
        congr 1 <;> norm_cast
    have hF :
        (∑ t ∈ cell c, Finsupp.single (value t)
          ((if takeAbs then |weight t| else weight t : ℝ) : ℂ)) =
          ∑ aa ∈ TA, ∑ d ∈ TB,
            Finsupp.single (feature aa d 0 * feature aa d 3)
              (if ∀ r : Fin 7, b (feature aa d r) = c r then
                ((if takeAbs then |ArithmeticFunction.moebius (aa 2)|
                  else ArithmeticFunction.moebius (aa 2) : ℤ) : ℂ) *
                ((if takeAbs then |ArithmeticFunction.moebius (d 1)|
                  else ArithmeticFunction.moebius (d 1) : ℤ) : ℂ)
                else 0) := by
      rw [hfiltered]
      apply Finset.sum_congr rfl
      intro aa _haa
      apply Finset.sum_congr rfl
      intro d _hd
      rw [hcoeff aa d]
    rw [hF]
    exact hb
  have hIbound (c : Fin 7 → ℕ) (hc : c ∈ interior) :
      (∑ q ∈ Q, ‖fullDiscrepancy (signed c) q a‖) ≤
        Kb * x / (Real.log x) ^ Abox := by
    simpa only [Bool.false_eq_true, ite_false] using
      hcellbound c (hactiveInterior c hc) false
  have hDbound (c : Fin 7 → ℕ) (hc : c ∈ boundary) :
      (∑ q ∈ Q, ‖fullDiscrepancy (positive c) q a‖) ≤
        Kb * x / (Real.log x) ^ Abox := by
    simpa only [Bool.coe_sort_true, ite_true] using
      hcellbound c (Finset.mem_filter.mp hc).2.1 true
  clear hbox hcellbound hactive hactiveInterior hfiltered
  have hbudget : 0 ≤ Kb * x / (Real.log x) ^ Abox := by
    clear * - Kb x Abox hKb hxpos hlogpos
    positivity
  have hinteriorcard : (interior.card : ℝ) ≤ (N : ℝ) ^ 7 := by
    have hc : interior.card ≤ labels.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast hc.trans hlabelcard
  have hboundarycard : (boundary.card : ℝ) ≤ (N : ℝ) ^ 7 := by
    have hc : boundary.card ≤ labels.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast hc.trans hlabelcard
  have hlevel : 0 < (1 / 2 : ℝ) + 2 * sieveOmega ∧ (1 / 2 : ℝ) + 2 * sieveOmega ≤ 1 := by
    clear * - hsource hω hδ
    constructor
    · linarith only [hω]
    · rcases hsource with ⟨_, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, hi, _, _⟩
      all_goals linarith only [hi, hδ, hω]
  have htotient :
      (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤ 4 * (Real.log x) ^ 2 :=
    harman_dense_moduli_inv_totient_le x (1 / 2 + 2 * sieveOmega)
      hx100 hlevel.1 hlevel.2 Q (Finset.filter_subset _ _)
  have htotientnonneg : 0 ≤ ∑ q ∈ Q, 1 / (q.totient : ℝ) :=
    Finset.sum_nonneg fun q _ => by positivity
  clear_value key labels cell interior boundary signed positive Q
  clear * - hcover hIbound hDbound hinteriorcard hboundarycard hlabelpoly
    hboundarymass hbudget htotient htotientnonneg hlogpos hKb hKm hxpos
  have hsumInterior :
      (∑ c ∈ interior, ∑ q ∈ Q, ‖fullDiscrepancy (signed c) q a‖) ≤
        (N : ℝ) ^ 7 * (Kb * x / (Real.log x) ^ Abox) := by
    calc
      _ ≤ ∑ _c ∈ interior, Kb * x / (Real.log x) ^ Abox :=
        Finset.sum_le_sum hIbound
      _ = (interior.card : ℝ) * (Kb * x / (Real.log x) ^ Abox) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hinteriorcard hbudget
  have hsumBoundary :
      (∑ c ∈ boundary, ∑ q ∈ Q, ‖fullDiscrepancy (positive c) q a‖) ≤
        (N : ℝ) ^ 7 * (Kb * x / (Real.log x) ^ Abox) := by
    calc
      _ ≤ ∑ _c ∈ boundary, Kb * x / (Real.log x) ^ Abox :=
        Finset.sum_le_sum hDbound
      _ = (boundary.card : ℝ) * (Kb * x / (Real.log x) ^ Abox) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hboundarycard hbudget
  have hpolyCancellation :
      ((20 : ℝ) ^ 7 * (Real.log x) ^ J) *
          (Kb * x / (Real.log x) ^ Abox) =
        (20 : ℝ) ^ 7 * Kb * x / (Real.log x) ^ A := by
    clear * - A J Abox Kb x hlogpos
    dsimp only [Abox]
    rw [Real.rpow_add hlogpos, Real.rpow_natCast]
    field_simp [hlogpos.ne', (Real.rpow_pos_of_pos hlogpos A).ne']
  have hsinglebudget :
      (N : ℝ) ^ 7 * (Kb * x / (Real.log x) ^ Abox) ≤
        (20 : ℝ) ^ 7 * Kb * x / (Real.log x) ^ A := by
    calc
      _ ≤ ((20 : ℝ) ^ 7 * (Real.log x) ^ J) *
          (Kb * x / (Real.log x) ^ Abox) :=
        mul_le_mul_of_nonneg_right hlabelpoly hbudget
      _ = _ := hpolyCancellation
  have hmeanbound :
      2 * (∑ c ∈ boundary, ∑ t ∈ cell c, |weight t|) *
          (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤
        56 * Km * x / (Real.log x) ^ A := by
    calc
      _ ≤ 2 * (7 * Km * x / (Real.log x) ^ (A + 2)) *
          (4 * (Real.log x) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hboundarymass (by norm_num))
          htotient htotientnonneg (by positivity)
      _ = _ := by
        clear * - x A Km hlogpos
        rw [Real.rpow_add hlogpos, Real.rpow_two]
        field_simp [hlogpos.ne', (Real.rpow_pos_of_pos hlogpos A).ne']
        ring
  calc
    _ ≤ (∑ c ∈ interior, ∑ q ∈ Q, ‖fullDiscrepancy (signed c) q a‖) +
        (∑ c ∈ boundary, ∑ q ∈ Q, ‖fullDiscrepancy (positive c) q a‖) +
        2 * (∑ c ∈ boundary, ∑ t ∈ cell c, |weight t|) *
          ∑ q ∈ Q, 1 / (q.totient : ℝ) := hcover
    _ ≤ ((20 : ℝ) ^ 7 * Kb * x / (Real.log x) ^ A) +
        ((20 : ℝ) ^ 7 * Kb * x / (Real.log x) ^ A) +
        56 * Km * x / (Real.log x) ^ A :=
      (add_le_add) (add_le_add (hsumInterior.trans hsinglebudget)
        (hsumBoundary.trans hsinglebudget)) hmeanbound
    _ = K * x / (Real.log x) ^ A := by
      clear * - A Km Kb K x
      dsimp only [K]
      ring

open Classical in
theorem siftedTheta_coherent_distribution_assembly
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 10 ^ 10)
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega < 59519 / 100000 - τ)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ < 1058 / 3125 - τ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ +
          5 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        64 * sieveOmega + 20 * δ +
          2 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ l : Fin 6,
      ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
      let ρx : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        Finsupp.single n ((siftedTheta x l (fun _ => 1) n : ℝ) : ℂ)
      let Q : Finset ℕ :=
        (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
          (fun q => q ∣ ∏ p ∈ I, p ∧
            Nonempty (DenseDivisibilityWitness Y j q))
      (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤ K * x / (Real.log x) ^ A := by
  let σ : ℝ := 1 / 2 - 40481 / 100000 + τ
  have hσ : 0 < σ := by dsimp only [σ]; linarith only [hτ]
  have hσa : (1 / 2 : ℝ) - σ < 40481 / 100000 := by
    dsimp only [σ]
    linarith only [hτ]
  obtain ⟨r, hr, hretreat⟩ := central_typeII_parameter_retreat j sieveOmega δ σ hsource
  obtain ⟨Xr, hXr⟩ := eventually_atTop.mp
    (central_subpower_modulus_family_subset j sieveOmega δ r hr L0 hL0 hL0sub)
  intro A hA
  obtain ⟨Ks, Xs, hKs, hXs, hs⟩ :=
    sifted_short_subpower_coherent_log_saving τ hτ hτsmall hDeligne j sieveOmega δ hω hδ
      hlevel hsmooth hsource L0 hL0 hL0sub A hA
  obtain ⟨Kl, Xl, hKl, _hXl, hl⟩ :=
    sifted_long_pure_power_distribution hDeligne j (sieveOmega + r) (δ + r) σ
      (by linarith) (by linarith) hσ hσa hretreat A hA
  refine ⟨Ks + Kl, max Xs (max Xl Xr), by positivity,
    hXs.trans_le (le_max_left _ _), ?_⟩
  intro x hx l Y hY I hI a ha ρx Q
  have hxs : Xs ≤ x := (le_max_left _ _).trans hx
  have hxl : Xl ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxr : Xr ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  let z : ℝ := x ^ ((9519 : ℝ) / 50000)
  let M0 : ℝ := x ^ (1 - (1058 : ℝ) / 3125)
  let S0 : ArithmeticFunction ℝ :=
    ⟨fun n => if (n : ℝ) ≤ M0 then
      ∑ ps ∈ siftedPrimeTuples x l, ∑ d ∈ n.divisorsAntidiagonal,
        if d.1 = ps.prod then smallPrimeMobius z d.2 else 0 else 0, by simp⟩
  let short : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
    Finsupp.single n
      (((S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ)
  let long : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
    Finsupp.single n
      ((siftedTheta x l (fun _ => 1) n -
        (S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ)
  have hshort : (∑ q ∈ Q, ‖fullDiscrepancy short q a‖) ≤
      Ks * x / (Real.log x) ^ A := hs x hxs l Y hY I hI a ha
  have hlong : (∑ q ∈ Q, ‖fullDiscrepancy long q a‖) ≤
      Kl * x / (Real.log x) ^ A := by
    have hsubset := hXr x hxr Y hY I
    have hbound := hl x hxl l I hI a ha
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun q _ _ => norm_nonneg (fullDiscrepancy long q a))).trans hbound
  have hsplit : ρx = short + long := by
    change (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
      Finsupp.single n ((siftedTheta x l (fun _ => 1) n : ℝ) : ℂ)) =
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          Finsupp.single n
            (((S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ)) +
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          Finsupp.single n
            ((siftedTheta x l (fun _ => 1) n -
              (S0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← Finsupp.single_add]
    congr 1
    push_cast
    ring
  have hmask (P : ℕ → Prop) [DecidablePred P] :
      (short + long).sum (fun n c => if P n then c else (0 : ℂ)) =
        short.sum (fun n c => if P n then c else (0 : ℂ)) +
          long.sum (fun n c => if P n then c else (0 : ℂ)) := by
    apply Finsupp.sum_add_index'
    · intro n
      simp
    · intro n c d
      by_cases hp : P n <;> simp [hp]
  have hdiscrepancy (q : ℕ) :
      fullDiscrepancy ρx q a =
        fullDiscrepancy short q a + fullDiscrepancy long q a := by
    rw [hsplit]
    have hp := hmask (fun n => n % q = a % q)
    have hr := hmask (fun n => Nat.Coprime n q)
    simp only [Finsupp.sum] at hp hr
    simp only [fullDiscrepancy, progressionMass, reducedMass, hp, hr, add_div]
    ring
  calc
    (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤
        ∑ q ∈ Q, (‖fullDiscrepancy short q a‖ + ‖fullDiscrepancy long q a‖) := by
      apply Finset.sum_le_sum
      intro q _
      rw [hdiscrepancy]
      exact norm_add_le _ _
    _ = (∑ q ∈ Q, ‖fullDiscrepancy short q a‖) +
        (∑ q ∈ Q, ‖fullDiscrepancy long q a‖) := Finset.sum_add_distrib
    _ ≤ Ks * x / (Real.log x) ^ A + Kl * x / (Real.log x) ^ A :=
      (add_le_add) hshort hlong
    _ = (Ks + Kl) * x / (Real.log x) ^ A := by ring

open Classical in
theorem siftedTheta_lower_dense_log_saving_of_deligne
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 10 ^ 10)
    (l : Fin 6)
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : Fin 2) (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega <
      59519 / 100000 - τ)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ <
      1058 / 3125 - τ)
    (hI : if j = 0 then
      54 * sieveOmega + 15 * δ + 5 * (1 / 2 - 40481 / 100000 + τ) < 1
      else
      56 * sieveOmega + 16 * δ + 4 * (1 / 2 - 40481 / 100000 + τ) < 1)
    (hII : 68 * sieveOmega + 14 * δ < 1)
    (_hthree : (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 <
      19 / 200 - τ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let ρx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((siftedTheta x l (fun _ => 1) n : ℝ) : ℂ)
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness
                Y (j.val + 1) q))
        (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤
          K * x / (Real.log x) ^ A := by
  have hsource :
      (j.val + 1 = 1 ∧ 54 * sieveOmega + 15 * δ +
          5 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j.val + 1 = 2 ∧ 56 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j.val + 1 = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        64 * sieveOmega + 20 * δ +
          2 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1) := by
    by_cases hj : j = 0
    · exact Or.inl ⟨by simp [hj], by simpa only [ite_eq_left hj] using hI, hII⟩
    · have hjval : j.val = 1 := by
        have hlt := j.isLt
        have hne : j.val ≠ 0 := by
          intro he
          exact hj (Fin.ext he)
        omega
      exact Or.inr (Or.inl ⟨by omega, by simpa only [ite_eq_right hj] using hI, hII⟩)
  intro A hA
  obtain ⟨K, X, hK, hX, hdist⟩ :=
    siftedTheta_coherent_distribution_assembly τ hτ hτsmall hDeligne (j.val + 1) sieveOmega δ hω hδ
      hlevel hsmooth hsource L0 hL0 hL0sub A hA
  exact ⟨K, X, hK, hX, fun x hx Y hY I hI a ha => hdist x hx l Y hY I hI a ha⟩

open Classical in
theorem siftedTheta_triply_dense_log_saving_of_deligne
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 10 ^ 10)
    (l : Fin 6)
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega <
      59519 / 100000 - τ)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ <
      1058 / 3125 - τ)
    (hI : 72 * sieveOmega + 24 * δ < 1)
    (hII : (1 / 4 : ℝ) + 12 * sieveOmega + 4 * δ <
      40481 / 100000 - τ)
    (hIII : 32 * sieveOmega + 10 * δ <
      40481 / 100000 - τ)
    (_hthree : (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 <
      19 / 200 - τ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let ρx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((siftedTheta x l (fun _ => 1) n : ℝ) : ℂ)
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness Y 3 q))
        (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤
          K * x / (Real.log x) ^ A := by
  have hsource :
      (3 = 1 ∧ 54 * sieveOmega + 15 * δ +
          5 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (3 = 2 ∧ 56 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (3 = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
        64 * sieveOmega + 20 * δ +
          2 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1) := by
    exact Or.inr (Or.inr ⟨rfl, hI, by linarith, by linarith⟩)
  intro A hA
  obtain ⟨K, X, hK, hX, hdist⟩ :=
    siftedTheta_coherent_distribution_assembly τ hτ hτsmall hDeligne 3 sieveOmega δ hω hδ
      hlevel hsmooth hsource L0 hL0 hL0sub A hA
  exact ⟨K, X, hK, hX, fun x hx Y hY I hI a ha => hdist x hx l Y hY I hI a ha⟩

open Classical in
theorem sourceCentralPair_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 100 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let F : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          Finsupp.single n (sourceCentralPair x n : ℂ)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖fullDiscrepancy F q a‖) ≤ K * x / (Real.log x) ^ A := by
  intro A hA
  obtain ⟨K3, X3, hK3, hX3, hb3⟩ :=
    central_small_prime_boolean_cut_subpower_coherent_log_saving
      (arity := 2) (by norm_num) hDeligne j sieveOmega δ σ hω hδ hσgap hsource
      L0 hL0 hL0sub A hA
  obtain ⟨K4, X4, hK4, _hX4, hb4⟩ :=
    central_small_prime_boolean_cut_subpower_coherent_log_saving
      (arity := 3) (by norm_num) hDeligne j sieveOmega δ σ hω hδ hσgap hsource
      L0 hL0 hL0sub A hA
  obtain ⟨K5, X5, hK5, _hX5, hb5⟩ :=
    central_five_prime_boolean_cut_subpower_coherent_log_saving
      hDeligne j sieveOmega δ σ hω hδ hσgap hsource
      L0 hL0 hL0sub A hA
  obtain ⟨Xf, _hXf, hfinite⟩ := sourceCentralPair_eventually_finsupp
  refine ⟨K3 + K4 + K5, max (max X3 X4) (max X5 Xf),
    (add_pos) (add_pos hK3 hK4) hK5,
    hX3.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro x hx Y hY I hI a ha F Q
  have hx3 : X3 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx4 : X4 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx5 : X5 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxf : Xf ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx1 : 1 < x :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 100)).trans_le (hX3.trans hx3)
  have hx2 : 0 ≤ 2 * x := by linarith
  let α (p : ℕ) : ℝ := Real.logb x (p : ℝ)
  let Ps := (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
    ⌊x ^ ((9 : ℝ) / 10)⌋₊).filter Nat.Prime
  let Pf := (Finset.Icc ⌈x ^ ((9519 : ℝ) / 50000)⌉₊
    ⌊x ^ ((6 : ℝ) / 25)⌋₊).filter Nat.Prime
  let T3 := Fintype.piFinset (fun _ : Fin 3 => Ps)
  let C3 (p : Fin 3 → ℕ) : Prop :=
    x ≤ ((∏ i, p i : ℕ) : ℝ) ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x ∧
      (9519 : ℝ) / 50000 ≤ α (p 1) ∧ α (p 1) < α (p 0) ∧
      α (p 0) < (40481 : ℝ) / 100000 ∧
      (40481 : ℝ) / 100000 ≤ α (p 0) + α (p 1) ∧
      α (p 0) + α (p 1) ≤ (59519 : ℝ) / 100000 ∧ p 1 ≤ p 2
  have hC3def : C3 = fun p =>
    x ≤ ((∏ i, p i : ℕ) : ℝ) ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x ∧
      (9519 : ℝ) / 50000 ≤ α (p 1) ∧ α (p 1) < α (p 0) ∧
      α (p 0) < (40481 : ℝ) / 100000 ∧
      (40481 : ℝ) / 100000 ≤ α (p 0) + α (p 1) ∧
      α (p 0) + α (p 1) ≤ (59519 : ℝ) / 100000 ∧ p 1 ≤ p 2 := rfl
  clear_value C3
  let F3 : ℕ →₀ ℂ := ∑ p ∈ T3, Finsupp.single (∏ i, p i)
    (if C3 p then 1 else 0)
  obtain ⟨M3, hM3card, hM3data, hM3bits⟩ :=
    sourceCentralPair_three_monomial_representation x hx1
  have hbits3 : ∀ p ∈ T3, ∀ q ∈ T3,
      (∀ d ∈ M3,
        (if d.lower then
          if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
        else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
        (if d.lower then
          if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
        else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
      (C3 p ↔ C3 q) := by
    intro p hp q hq ht
    rw [hC3def]
    exact hM3bits p hp q hq ht
  have hs3 (p : Fin 3 → ℕ) (hp : p ∈ T3) (hC : C3 p) :
      (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
      ∃ S : Finset (Fin 3), S.Nonempty ∧ S ≠ Finset.univ ∧
        x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
        ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000) := by
    rw [hC3def] at hC
    obtain ⟨hlo, hhi, _hξ, _hqp, _hpa, hpairlo, hpairhi, _horders⟩ := hC
    have hpos (i : Fin 3) : 0 < (p i : ℝ) :=
      Nat.cast_pos.mpr (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2.pos
    have hprod : ((∏ i ∈ ({0, 1} : Finset (Fin 3)), p i : ℕ) : ℝ) =
        (p 0 : ℝ) * p 1 := by simp
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, (Nat.le_floor_iff hx2).mpr hhi⟩,
      {0, 1}, by decide, by decide, ?_, ?_⟩
    · rw [hprod]
      apply (Real.le_logb_iff_rpow_le hx1 (mul_pos (hpos 0) (hpos 1))).mp
      rw [Real.logb_mul (hpos 0).ne' (hpos 1).ne']
      exact hpairlo
    · rw [hprod]
      apply (Real.logb_le_iff_le_rpow hx1 (mul_pos (hpos 0) (hpos 1))).mp
      rw [Real.logb_mul (hpos 0).ne' (hpos 1).ne']
      exact hpairhi
  have h3 : (∑ q ∈ Q, ‖fullDiscrepancy F3 q a‖) ≤
      K3 * x / (Real.log x) ^ A :=
    hb3 x hx3 Y hY M3 C3 hM3card hM3data hbits3 hs3 I hI a ha
  let T4 := Fintype.piFinset (fun _ : Fin 4 => Ps)
  let C4 (p : Fin 4 → ℕ) : Prop :=
    x ≤ ((∏ i, p i : ℕ) : ℝ) ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x ∧
      (9519 : ℝ) / 50000 ≤ α (p 1) ∧ α (p 1) < α (p 0) ∧
      α (p 0) < (40481 : ℝ) / 100000 ∧
      (40481 : ℝ) / 100000 ≤ α (p 0) + α (p 1) ∧
      α (p 0) + α (p 1) ≤ (59519 : ℝ) / 100000 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3
  have hC4def : C4 = fun p =>
    x ≤ ((∏ i, p i : ℕ) : ℝ) ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x ∧
      (9519 : ℝ) / 50000 ≤ α (p 1) ∧ α (p 1) < α (p 0) ∧
      α (p 0) < (40481 : ℝ) / 100000 ∧
      (40481 : ℝ) / 100000 ≤ α (p 0) + α (p 1) ∧
      α (p 0) + α (p 1) ≤ (59519 : ℝ) / 100000 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3 := rfl
  clear_value C4
  let F4 : ℕ →₀ ℂ := ∑ p ∈ T4, Finsupp.single (∏ i, p i)
    (if C4 p then 1 else 0)
  obtain ⟨M4, hM4card, hM4data, hM4bits⟩ :=
    sourceCentralPair_four_monomial_representation x hx1
  have hbits4 : ∀ p ∈ T4, ∀ q ∈ T4,
      (∀ d ∈ M4,
        (if d.lower then
          if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
        else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
        (if d.lower then
          if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
        else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
      (C4 p ↔ C4 q) := by
    intro p hp q hq ht
    rw [hC4def]
    exact hM4bits p hp q hq ht
  have hs4 (p : Fin 4 → ℕ) (hp : p ∈ T4) (hC : C4 p) :
      (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
      ∃ S : Finset (Fin 4), S.Nonempty ∧ S ≠ Finset.univ ∧
        x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
        ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000) := by
    rw [hC4def] at hC
    obtain ⟨hlo, hhi, _hξ, _hqp, _hpa, hpairlo, hpairhi, _horders⟩ := hC
    have hpos (i : Fin 4) : 0 < (p i : ℝ) :=
      Nat.cast_pos.mpr (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2.pos
    have hprod : ((∏ i ∈ ({0, 1} : Finset (Fin 4)), p i : ℕ) : ℝ) =
        (p 0 : ℝ) * p 1 := by simp
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, (Nat.le_floor_iff hx2).mpr hhi⟩,
      {0, 1}, by decide, by decide, ?_, ?_⟩
    · rw [hprod]
      apply (Real.le_logb_iff_rpow_le hx1 (mul_pos (hpos 0) (hpos 1))).mp
      rw [Real.logb_mul (hpos 0).ne' (hpos 1).ne']
      exact hpairlo
    · rw [hprod]
      apply (Real.logb_le_iff_le_rpow hx1 (mul_pos (hpos 0) (hpos 1))).mp
      rw [Real.logb_mul (hpos 0).ne' (hpos 1).ne']
      exact hpairhi
  have h4 : (∑ q ∈ Q, ‖fullDiscrepancy F4 q a‖) ≤
      K4 * x / (Real.log x) ^ A :=
    hb4 x hx4 Y hY M4 C4 hM4card hM4data hbits4 hs4 I hI a ha
  let T5 := Fintype.piFinset (fun _ : Fin 5 => Pf)
  let C5 (p : Fin 5 → ℕ) : Prop :=
    x ≤ ((∏ i, p i : ℕ) : ℝ) ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x ∧
      (9519 : ℝ) / 50000 ≤ α (p 1) ∧ α (p 1) < α (p 0) ∧
      α (p 0) < (40481 : ℝ) / 100000 ∧
      (40481 : ℝ) / 100000 ≤ α (p 0) + α (p 1) ∧
      α (p 0) + α (p 1) ≤ (59519 : ℝ) / 100000 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3 ∧ p 3 ≤ p 4
  have hC5def : C5 = fun p =>
    x ≤ ((∏ i, p i : ℕ) : ℝ) ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x ∧
      (9519 : ℝ) / 50000 ≤ α (p 1) ∧ α (p 1) < α (p 0) ∧
      α (p 0) < (40481 : ℝ) / 100000 ∧
      (40481 : ℝ) / 100000 ≤ α (p 0) + α (p 1) ∧
      α (p 0) + α (p 1) ≤ (59519 : ℝ) / 100000 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3 ∧ p 3 ≤ p 4 := rfl
  clear_value C5
  let F5 : ℕ →₀ ℂ := ∑ p ∈ T5, Finsupp.single (∏ i, p i)
    (if C5 p then 1 else 0)
  obtain ⟨M5, hM5card, hM5data, hM5bits⟩ :=
    sourceCentralPair_five_monomial_representation x hx1
  have hbits5 : ∀ p ∈ T5, ∀ q ∈ T5,
      (∀ d ∈ M5,
        (if d.lower then
          if d.strict then d.threshold < d.value p else d.threshold ≤ d.value p
        else if d.strict then d.value p < d.threshold else d.value p ≤ d.threshold) ↔
        (if d.lower then
          if d.strict then d.threshold < d.value q else d.threshold ≤ d.value q
        else if d.strict then d.value q < d.threshold else d.value q ≤ d.threshold)) →
      (C5 p ↔ C5 q) := by
    intro p hp q hq ht
    rw [hC5def]
    exact hM5bits p hp q hq ht
  have hs5 (p : Fin 5 → ℕ) (hp : p ∈ T5) (hC : C5 p) :
      (∏ i, p i) ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ ∧
      ∃ S : Finset (Fin 5), (S.card = 2 ∨ S.card = 3) ∧
        x ^ ((40481 : ℝ) / 100000) ≤ ((∏ i ∈ S, p i : ℕ) : ℝ) ∧
        ((∏ i ∈ S, p i : ℕ) : ℝ) ≤ x ^ ((59519 : ℝ) / 100000) := by
    rw [hC5def] at hC
    obtain ⟨hlo, hhi, _hξ, _hqp, _hpa, hpairlo, hpairhi, _horders⟩ := hC
    have hpos (i : Fin 5) : 0 < (p i : ℝ) :=
      Nat.cast_pos.mpr (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2.pos
    have hprod : ((∏ i ∈ ({0, 1} : Finset (Fin 5)), p i : ℕ) : ℝ) =
        (p 0 : ℝ) * p 1 := by simp
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, (Nat.le_floor_iff hx2).mpr hhi⟩,
      {0, 1}, Or.inl (by decide), ?_, ?_⟩
    · rw [hprod]
      apply (Real.le_logb_iff_rpow_le hx1 (mul_pos (hpos 0) (hpos 1))).mp
      rw [Real.logb_mul (hpos 0).ne' (hpos 1).ne']
      exact hpairlo
    · rw [hprod]
      apply (Real.logb_le_iff_le_rpow hx1 (mul_pos (hpos 0) (hpos 1))).mp
      rw [Real.logb_mul (hpos 0).ne' (hpos 1).ne']
      exact hpairhi
  have h5 : (∑ q ∈ Q, ‖fullDiscrepancy F5 q a‖) ≤
      K5 * x / (Real.log x) ^ A :=
    hb5 x hx5 Y hY M5 C5 hM5card hM5data hbits5 hs5 I hI a ha
  have hpi {n : ℕ} (t : Fin n → Finset ℕ) (dec : DecidableEq (Fin n)) :
      @Fintype.piFinset (Fin n) dec _ (fun _ => ℕ) t =
        @Fintype.piFinset (Fin n) (Classical.typeDecidableEq _) _ (fun _ => ℕ) t := by
    ext r
    simp only [Fintype.mem_piFinset]
  have hite (p : Prop) (dec : Decidable p) (z w : ℂ) :
      @ite ℂ p dec z w = @ite ℂ p (Classical.propDecidable p) z w :=
    @ite_cond_congr ℂ p p dec (Classical.propDecidable p) z w rfl
  have hidentity : F = F3 + F4 + F5 := by
    dsimp only [F3, F4, F5]
    rw [hC3def, hC4def, hC5def]
    simpa only [T3, T4, T5, α, and_assoc, hpi, hite] using hfinite x hxf
  have hadd (f g : ℕ →₀ ℂ) (q : ℕ) : fullDiscrepancy (f + g) q a =
      fullDiscrepancy f q a + fullDiscrepancy g q a := by
    simp_rw [fullDiscrepancy_eq_finsupp_sum]
    rw [Finsupp.sum_add_index' (fun n => by simp)
      (fun n z w => by split_ifs <;> ring)]
  rw [hidentity]
  calc
    _ ≤ ∑ q ∈ Q,
        (‖fullDiscrepancy F3 q a‖ + ‖fullDiscrepancy F4 q a‖ +
          ‖fullDiscrepancy F5 q a‖) := by
      apply Finset.sum_le_sum
      intro q _hq
      rw [hadd, hadd]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ = (∑ q ∈ Q, ‖fullDiscrepancy F3 q a‖) +
        (∑ q ∈ Q, ‖fullDiscrepancy F4 q a‖) +
        ∑ q ∈ Q, ‖fullDiscrepancy F5 q a‖ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ K3 * x / (Real.log x) ^ A + K4 * x / (Real.log x) ^ A +
        K5 * x / (Real.log x) ^ A := add_le_add (add_le_add h3 h4) h5
    _ = (K3 + K4 + K5) * x / (Real.log x) ^ A := by ring

open Classical in
theorem literal_minorant_log_saving_of_twelve_components
    (j : ℕ) (sieveOmega δ A : ℝ) (L0 : ℝ → ℝ)
    (hparts : ∀ i : Fin 12, ∃ K X : ℝ, 0 < K ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let F : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          Finsupp.single n (literalMinorantBuchstabPiece x i n : ℂ)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖fullDiscrepancy F q a‖) ≤ K * x / (Real.log x) ^ A) :
    ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let ρx : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          Finsupp.single n
            (((if n.Prime then (1 : ℝ) else 0) - exceptionalPrimeDefect x 0 n -
              exceptionalPrimeDefect x 1 n : ℝ) : ℂ)
        let Q := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter (fun q =>
          q ∣ (∏ p ∈ I, p) ∧
            Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤ K * x / (Real.log x) ^ A := by
  choose K X hK hb using hparts
  obtain ⟨Xc, hXc⟩ := eventually_atTop.mp literal_minorant_buchstab_weighted_discrepancy_cover
  let X0 := max 2 (max Xc (∑ i : Fin 12, |X i|))
  have hsumpos : 0 < ∑ i : Fin 12, K i :=
    Finset.sum_pos (fun i _hi => hK i) Finset.univ_nonempty
  refine ⟨∑ i : Fin 12, K i, X0, hsumpos, ?_, ?_⟩
  · exact (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  · intro x hx Y hY I hI a ha ρx Q
    have hxc : Xc ≤ x :=
      (le_max_left Xc _).trans ((le_max_right _ _).trans hx)
    have hxi (i : Fin 12) : X i ≤ x := by
      calc
        X i ≤ |X i| := le_abs_self _
        _ ≤ ∑ l : Fin 12, |X l| :=
          Finset.single_le_sum (fun l _hl => abs_nonneg (X l)) (Finset.mem_univ i)
        _ ≤ x := (le_max_right Xc _).trans ((le_max_right _ _).trans hx)
    have hcover := hXc x hxc (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) Finset.Subset.rfl
      Q (fun _ => a) (fun _ => 1) (fun _ _ => by norm_num)
    simp only [one_mul] at hcover
    calc
      (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤
          ∑ i : Fin 12, ∑ q ∈ Q, ‖fullDiscrepancy
            (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
              Finsupp.single n (literalMinorantBuchstabPiece x i n : ℂ)) q a‖ := hcover
      _ ≤ ∑ i : Fin 12, K i * x / (Real.log x) ^ A := by
        apply Finset.sum_le_sum
        intro i _hi
        exact hb i x (hxi i) Y hY I hI a ha
      _ = (∑ i : Fin 12, K i) * x / (Real.log x) ^ A := by
        rw [← Finset.sum_div, ← Finset.sum_mul]

open Classical in
theorem literal_minorant_lower_coherent_log_saving_of_deligne
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 10 ^ 10)
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : Fin 2) (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega <
      59519 / 100000 - τ)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ <
      1058 / 3125 - τ)
    (hI : if j = 0 then
      54 * sieveOmega + 15 * δ + 5 * (1 / 2 - 40481 / 100000 + τ) < 1
      else
      56 * sieveOmega + 16 * δ + 4 * (1 / 2 - 40481 / 100000 + τ) < 1)
    (hII : 68 * sieveOmega + 14 * δ < 1)
    (hthree : (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 <
      19 / 200 - τ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let ρx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n
              (((if n.Prime then (1 : ℝ) else 0) -
                exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n : ℝ) : ℂ)
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness
                Y (j.val + 1) q))
        (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤
          K * x / (Real.log x) ^ A := by
  let σ : ℝ := 1 / 2 - 40481 / 100000 + τ
  have hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ := by
    dsimp only [σ]
    exact lt_add_of_pos_right _ hτ
  have hsource :
      ((j.val + 1) = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      ((j.val + 1) = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      ((j.val + 1) = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1) := by
    fin_cases j
    · left
      exact ⟨rfl, by simpa [σ] using hI, hII⟩
    · right
      left
      exact ⟨rfl, by simpa [σ] using hI, hII⟩
  intro A hA
  apply literal_minorant_log_saving_of_twelve_components (j.val + 1) sieveOmega δ A L0
  intro i
  fin_cases i
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      siftedTheta_lower_dense_log_saving_of_deligne τ hτ hτsmall (0 : Fin 6) hDeligne j sieveOmega δ hω hδ
        hlevel hsmooth hI hII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      siftedTheta_lower_dense_log_saving_of_deligne τ hτ hτsmall (1 : Fin 6) hDeligne j sieveOmega δ hω hδ
        hlevel hsmooth hI hII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      siftedTheta_lower_dense_log_saving_of_deligne τ hτ hτsmall (2 : Fin 6) hDeligne j sieveOmega δ hω hδ
        hlevel hsmooth hI hII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      siftedTheta_lower_dense_log_saving_of_deligne τ hτ hτsmall (3 : Fin 6) hDeligne j sieveOmega δ hω hδ
        hlevel hsmooth hI hII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      siftedTheta_lower_dense_log_saving_of_deligne τ hτ hτsmall (4 : Fin 6) hDeligne j sieveOmega δ hω hδ
        hlevel hsmooth hI hII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      sourceLargeFirst_coherent_log_saving_of_deligne hDeligne
        (j.val + 1) sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      sourceCentralPair_coherent_log_saving_of_deligne hDeligne
        (j.val + 1) sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      sourceT3_lower_dense_log_saving_of_deligne τ hτ hτsmall hDeligne j sieveOmega δ hω hδ
        hlevel hsmooth hI hII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      sourceT5_sub_exceptionalPrimeDefect_zero_coherent_log_saving_of_deligne hDeligne
        (j.val + 1) sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      sourceT4_sub_sourceU1_coherent_log_saving_of_deligne hDeligne
        (j.val + 1) sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      siftedTheta_lower_dense_log_saving_of_deligne τ hτ hτsmall (5 : Fin 6) hDeligne j sieveOmega δ hω hδ
        hlevel hsmooth hI hII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      sourceU3_sub_exceptionalPrimeDefect_one_coherent_log_saving_of_deligne hDeligne
        (j.val + 1) sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩

open Classical in
theorem literal_minorant_coherent_log_saving_of_deligne
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 10 ^ 10)
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega <
      59519 / 100000 - τ)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ <
      1058 / 3125 - τ)
    (hI : 72 * sieveOmega + 24 * δ < 1)
    (hII : (1 / 4 : ℝ) + 12 * sieveOmega + 4 * δ <
      40481 / 100000 - τ)
    (hIII : 32 * sieveOmega + 10 * δ <
      40481 / 100000 - τ)
    (hthree : (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 <
      19 / 200 - τ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let ρx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n
              (((if n.Prime then (1 : ℝ) else 0) -
                exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n : ℝ) : ℂ)
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness Y 3 q))
        (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤
          K * x / (Real.log x) ^ A := by
  let σ : ℝ := 1 / 2 - 40481 / 100000 + τ
  have hσgap : (1 / 2 : ℝ) - 40481 / 100000 < σ := by
    dsimp only [σ]
    exact lt_add_of_pos_right _ hτ
  have hsource :
      (3 = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (3 = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (3 = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σ < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σ < 1) := by
    right
    right
    refine ⟨rfl, hI, ?_, ?_⟩
    · dsimp only [σ]
      linarith
    · dsimp only [σ]
      linarith
  intro A hA
  apply literal_minorant_log_saving_of_twelve_components 3 sieveOmega δ A L0
  intro i
  fin_cases i
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      siftedTheta_triply_dense_log_saving_of_deligne τ hτ hτsmall (0 : Fin 6) hDeligne sieveOmega δ hω hδ
        hlevel hsmooth hI hII hIII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      siftedTheta_triply_dense_log_saving_of_deligne τ hτ hτsmall (1 : Fin 6) hDeligne sieveOmega δ hω hδ
        hlevel hsmooth hI hII hIII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      siftedTheta_triply_dense_log_saving_of_deligne τ hτ hτsmall (2 : Fin 6) hDeligne sieveOmega δ hω hδ
        hlevel hsmooth hI hII hIII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      siftedTheta_triply_dense_log_saving_of_deligne τ hτ hτsmall (3 : Fin 6) hDeligne sieveOmega δ hω hδ
        hlevel hsmooth hI hII hIII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      siftedTheta_triply_dense_log_saving_of_deligne τ hτ hτsmall (4 : Fin 6) hDeligne sieveOmega δ hω hδ
        hlevel hsmooth hI hII hIII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      sourceLargeFirst_coherent_log_saving_of_deligne hDeligne
        3 sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      sourceCentralPair_coherent_log_saving_of_deligne hDeligne
        3 sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      sourceT3_triply_dense_log_saving_of_deligne τ hτ hτsmall hDeligne sieveOmega δ hω hδ
        hlevel hsmooth hI hII hIII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      sourceT5_sub_exceptionalPrimeDefect_zero_coherent_log_saving_of_deligne hDeligne
        3 sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      sourceT4_sub_sourceU1_coherent_log_saving_of_deligne hDeligne
        3 sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      siftedTheta_triply_dense_log_saving_of_deligne τ hτ hτsmall (5 : Fin 6) hDeligne sieveOmega δ hω hδ
        hlevel hsmooth hI hII hIII hthree L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩
  · obtain ⟨K, X, hK, _hX, h⟩ :=
      sourceU3_sub_exceptionalPrimeDefect_one_coherent_log_saving_of_deligne hDeligne
        3 sieveOmega δ σ hω hδ hσgap hsource L0 hL0 hL0sub A hA
    exact ⟨K, X, hK, h⟩

open Classical in
theorem exists_minorant_parameter_tolerance (j : ℕ) (sieveOmega δ : ℝ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega < 59519 / 100000)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ < 1058 / 3125)
    (hthree : (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 < 19 / 200)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * ((1 / 2 : ℝ) - 40481 / 100000) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * ((1 / 2 : ℝ) - 40481 / 100000) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * ((1 / 2 : ℝ) - 40481 / 100000) < 1 ∧
        64 * sieveOmega + 20 * δ + 2 * ((1 / 2 : ℝ) - 40481 / 100000) < 1)) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 10 ^ 10 ∧
      (1 / 2 : ℝ) + 2 * sieveOmega < 59519 / 100000 - τ ∧
      (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ < 1058 / 3125 - τ ∧
      (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 < 19 / 200 - τ ∧
      ((j = 1 ∧ 54 * sieveOmega + 15 * δ +
          5 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
          68 * sieveOmega + 14 * δ < 1) ∨
        (j = 2 ∧ 56 * sieveOmega + 16 * δ +
          4 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
          68 * sieveOmega + 14 * δ < 1) ∨
        (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
          48 * sieveOmega + 16 * δ + 4 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1 ∧
          64 * sieveOmega + 20 * δ + 2 * ((1 / 2 : ℝ) - 40481 / 100000 + τ) < 1)) := by
  have small (η : ℝ) (hη : 0 < η) :
      ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 10 ^ 10 ∧ τ < η ∧
        (1 / 2 : ℝ) + 2 * sieveOmega < 59519 / 100000 - τ ∧
        (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ < 1058 / 3125 - τ ∧
        (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 < 19 / 200 - τ := by
    obtain ⟨τ, hτ, hbound⟩ := exists_between
      (lt_min (by norm_num : (0 : ℝ) < 1 / 10 ^ 10)
        (lt_min hη (lt_min (sub_pos.mpr hlevel)
          (lt_min (sub_pos.mpr hsmooth) (sub_pos.mpr hthree)))))
    simp only [lt_min_iff] at hbound
    obtain ⟨hcap, hη', hlevel', hsmooth', hthree'⟩ := hbound
    exact ⟨τ, hτ, hcap.le, hη', by linarith, by linarith, by linarith⟩
  rcases hsource with ⟨hj, hI, hII⟩ | ⟨hj, hI, hII⟩ | ⟨hj, hII, hI, hI'⟩
  · obtain ⟨τ, hτ, hcap, hsmall, hlevel', hsmooth', hthree'⟩ :=
      small ((1 - (54 * sieveOmega + 15 * δ + 5 * ((1 / 2 : ℝ) - 40481 / 100000))) / 5)
        (by linarith)
    exact ⟨τ, hτ, hcap, hlevel', hsmooth', hthree',
      Or.inl ⟨hj, by linarith, hII⟩⟩
  · obtain ⟨τ, hτ, hcap, hsmall, hlevel', hsmooth', hthree'⟩ :=
      small ((1 - (56 * sieveOmega + 16 * δ + 4 * ((1 / 2 : ℝ) - 40481 / 100000))) / 4)
        (by linarith)
    exact ⟨τ, hτ, hcap, hlevel', hsmooth', hthree',
      Or.inr (Or.inl ⟨hj, by linarith, hII⟩)⟩
  · obtain ⟨τ, hτ, hcap, hsmall, hlevel', hsmooth', hthree'⟩ :=
      small (min
        ((1 - (48 * sieveOmega + 16 * δ + 4 * ((1 / 2 : ℝ) - 40481 / 100000))) / 4)
        ((1 - (64 * sieveOmega + 20 * δ + 2 * ((1 / 2 : ℝ) - 40481 / 100000))) / 2))
        (lt_min (by linarith) (by linarith))
    rcases lt_min_iff.mp hsmall with ⟨hsmall, hsmall'⟩
    exact ⟨τ, hτ, hcap, hlevel', hsmooth', hthree',
      Or.inr (Or.inr ⟨hj, hII, by linarith, by linarith⟩)⟩

open Classical in
theorem literal_minorant_closed_source_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega < 59519 / 100000)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ < 1058 / 3125)
    (hthree : (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 < 19 / 200)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * ((1 / 2 : ℝ) - 40481 / 100000) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * ((1 / 2 : ℝ) - 40481 / 100000) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * ((1 / 2 : ℝ) - 40481 / 100000) < 1 ∧
        64 * sieveOmega + 20 * δ + 2 * ((1 / 2 : ℝ) - 40481 / 100000) < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let ρx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n
              (((if n.Prime then (1 : ℝ) else 0) -
                exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n : ℝ) : ℂ)
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤
          K * x / (Real.log x) ^ A := by
  obtain ⟨τ, hτ, hτsmall, hlevelτ, hsmoothτ, hthreeτ, hsourceτ⟩ :=
    exists_minorant_parameter_tolerance j sieveOmega δ hlevel hsmooth hthree hsource
  rcases hsourceτ with ⟨rfl, hI, hII⟩ | ⟨rfl, hI, hII⟩ | ⟨rfl, hI, hII, hIII⟩
  · exact literal_minorant_lower_coherent_log_saving_of_deligne τ hτ hτsmall
      hDeligne 0 sieveOmega δ hω hδ hlevelτ hsmoothτ (by simpa using hI) hII hthreeτ
      L0 hL0 hL0sub
  · exact literal_minorant_lower_coherent_log_saving_of_deligne τ hτ hτsmall
      hDeligne 1 sieveOmega δ hω hδ hlevelτ hsmoothτ (by simpa using hI) hII hthreeτ
      L0 hL0 hL0sub
  · exact literal_minorant_coherent_log_saving_of_deligne τ hτ hτsmall
      hDeligne sieveOmega δ hω hδ hlevelτ hsmoothτ hI
      (by linarith only [hII]) (by linarith only [hIII]) hthreeτ L0 hL0 hL0sub

section
open Filter Asymptotics

theorem closed_interval_sum_eq_half_open_add_endpoint
    {M : Type*} [AddCommMonoid M] (x : ℝ) (hx : 0 ≤ x) (f : ℕ → M) :
    (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, f n) =
      (∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊, f n) +
        if (⌊2 * x⌋₊ : ℝ) = 2 * x then f ⌊2 * x⌋₊ else 0 := by
  classical
  by_cases h : (⌊2 * x⌋₊ : ℝ) = 2 * x
  · have hc : ⌈2 * x⌉₊ = ⌊2 * x⌋₊ := by rw [← h, Nat.ceil_natCast, Nat.floor_natCast]
    rw [hc, ite_eq_left h]
    exact (Finset.sum_Ico_add_eq_sum_Icc (Nat.ceil_le.mpr (by linarith))).symm
  · have hc : ⌈2 * x⌉₊ = ⌊2 * x⌋₊ + 1 := by
      have hle := Nat.ceil_le_floor_add_one (2 * x)
      have hlt : ⌊2 * x⌋₊ < ⌈2 * x⌉₊ := Nat.lt_ceil.mpr
        (lt_of_le_of_ne (Nat.floor_le (mul_nonneg zero_le_two hx)) h)
      omega
    rw [hc, ite_eq_right h, add_zero, Finset.Ico_add_one_right_eq_Icc]

theorem closed_interval_sum_sub_half_open_abs_le
    (x : ℝ) (hx : 0 ≤ x) (f : ℕ → ℝ) :
    |(∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, f n) -
        ∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊, f n| ≤ |f ⌊2 * x⌋₊| := by
  rw [closed_interval_sum_eq_half_open_add_endpoint x hx f, add_sub_cancel_left]
  split_ifs <;> simp only [abs_zero, le_rfl, abs_nonneg]

noncomputable def halfOpenSample (x : ℝ) (f : ℕ → ℂ) : ℕ →₀ ℂ :=
  ∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊, Finsupp.single n (f n)

@[simp] theorem halfOpenSample_apply (x : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    halfOpenSample x f n = if x ≤ (n : ℝ) ∧ (n : ℝ) < 2 * x then f n else 0 := by
  classical
  simp only [halfOpenSample, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

theorem sum_Icc_single_eq_halfOpenSample_add_endpoint
    (x : ℝ) (hx : 0 ≤ x) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n (f n)) =
      halfOpenSample x f +
        if (⌊2 * x⌋₊ : ℝ) = 2 * x then Finsupp.single ⌊2 * x⌋₊ (f ⌊2 * x⌋₊) else 0 :=
  closed_interval_sum_eq_half_open_add_endpoint x hx (fun n => Finsupp.single n (f n))

theorem norm_fullDiscrepancy_closed_sub_halfOpen_le
    (x : ℝ) (hx : 0 ≤ x) (f : ℕ → ℂ) (q a : ℕ) (hq : 0 < q) :
    ‖fullDiscrepancy
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n (f n)) q a -
      fullDiscrepancy (halfOpenSample x f) q a‖ ≤
        2 * ‖f ⌊2 * x⌋₊‖ := by
  classical
  simp only [halfOpenSample, fullDiscrepancy_sample]
  rw [closed_interval_sum_eq_half_open_add_endpoint x hx, add_sub_cancel_left]
  by_cases hend : (⌊2 * x⌋₊ : ℝ) = 2 * x
  · rw [ite_eq_left hend]
    have h := norm_fullDiscrepancy_sample_le_two_sum_norm
      {⌊2 * x⌋₊} f q a hq
    rw [fullDiscrepancy_sample] at h
    simpa only [Finset.sum_singleton] using h
  · rw [ite_eq_right hend, norm_zero]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)

theorem norm_fullDiscrepancy_halfOpen_le
    (x : ℝ) (hx : 0 ≤ x) (f : ℕ → ℂ) (q a : ℕ) (hq : 0 < q) :
    ‖fullDiscrepancy (halfOpenSample x f) q a‖ ≤
      ‖fullDiscrepancy
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n (f n)) q a‖ +
        2 * ‖f ⌊2 * x⌋₊‖ :=
  (norm_le_norm_add_norm_sub _ _).trans
    (add_le_add (le_refl _) (norm_fullDiscrepancy_closed_sub_halfOpen_le x hx f q a hq))

theorem halfOpenSample_divisor_weight_log_transfer
    (θ : ℝ) (hθ : θ < 1) (J C : ℕ) (f : ℝ → ℕ → ℂ)
    (hbound : ∀ᶠ x : ℝ in atTop, ‖f x ⌊2 * x⌋₊‖ ≤ (C : ℝ)) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ → ∀ a : ℕ → ℕ,
        (∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
          ‖fullDiscrepancy (halfOpenSample x (f x)) q (a q)‖) ≤
          (∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
            ‖fullDiscrepancy
              (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n (f x n))
              q (a q)‖) + x / (Real.log x) ^ A := by
  classical
  filter_upwards [hbound,
    fixed_shift_divisor_moment_eventually
      θ hθ J C A,
    eventually_ge_atTop (2 : ℝ)] with x hfx hmoment hx
  intro S hS a
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 2).trans hx
  have hpoint (q : ℕ) (hq : q ∈ S) :
      ‖fullDiscrepancy (halfOpenSample x (f x)) q (a q)‖ ≤
        ‖fullDiscrepancy
          (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n (f x n))
          q (a q)‖ + 4 * (C : ℝ) := by
    refine (norm_fullDiscrepancy_halfOpen_le x hx0 (f x) q (a q)
      (Finset.mem_Icc.mp (hS hq)).1).trans ?_
    exact add_le_add le_rfl
      (by nlinarith only [hfx, (show (0 : ℝ) ≤ C from Nat.cast_nonneg C)])
  calc
    _ ≤ ∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
        (‖fullDiscrepancy
          (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n (f x n))
          q (a q)‖ + 4 * (C : ℝ)) :=
      Finset.sum_le_sum fun q hq =>
        mul_le_mul_of_nonneg_left (hpoint q hq) (pow_nonneg (Nat.cast_nonneg _) _)
    _ = (∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
        ‖fullDiscrepancy
          (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n (f x n))
          q (a q)‖) + 4 * (C : ℝ) * ∑ q ∈ S, (q.divisors.card : ℝ) ^ J := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    _ ≤ (∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
        ‖fullDiscrepancy
          (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n (f x n))
          q (a q)‖) + 4 * (C : ℝ) *
        ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, (q.divisors.card : ℝ) ^ J := by
      have hsum : (∑ q ∈ S, (q.divisors.card : ℝ) ^ J) ≤
          ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, (q.divisors.card : ℝ) ^ J :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun q _ _ => by positivity)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ ≤ (∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
        ‖fullDiscrepancy
          (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n (f x n))
          q (a q)‖) + 4 * (C : ℝ) *
        ((⌊x ^ θ⌋₊ : ℝ) * (1 + Real.log (⌊x ^ θ⌋₊ : ℝ)) ^ (2 ^ J - 1)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_card_divisors_pow_le_mul_log_pow J ⌊x ^ θ⌋₊)
        (by positivity))
    _ = (∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
        ‖fullDiscrepancy
          (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n (f x n))
          q (a q)‖) +
        4 * (C : ℝ) * (⌊x ^ θ⌋₊ : ℝ) *
          (1 + Real.log (⌊x ^ θ⌋₊ : ℝ)) ^ (2 ^ J - 1) := by ring
    _ ≤ _ := add_le_add le_rfl hmoment

theorem literal_minorant_endpoint_norm_le :
    ∀ᶠ x : ℝ in atTop,
      ‖(((if (⌊2 * x⌋₊).Prime then (1 : ℝ) else 0) -
        exceptionalPrimeDefect x 0 ⌊2 * x⌋₊ -
        exceptionalPrimeDefect x 1 ⌊2 * x⌋₊ : ℝ) : ℂ)‖ ≤ 6251 := by
  classical
  filter_upwards [eventually_literal_minorant_pointwise,
    eventually_ge_atTop (2 : ℝ)] with x hpoint hx
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 2).trans hx
  have hlo : x ≤ (⌊2 * x⌋₊ : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (2 * x)
    linarith
  have hhi : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    (hpoint ⌊2 * x⌋₊ hlo hhi).2.2.2

open Classical in
theorem literal_minorant_true_mass :
    let kappa : ℝ := exceptionalMassCoefficient 0 + exceptionalMassCoefficient 1
    0 ≤ kappa ∧
      kappa ≤ (146365385252734375 : ℝ) / 15379362287924882625792 ∧
      (146365385252734375 : ℝ) / 15379362287924882625792 < (1 : ℝ) / 50000 ∧
      Tendsto
        (fun x : ℝ => Real.log x / x *
          (∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊,
            ((if n.Prime then (1 : ℝ) else 0) -
              exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n)))
        atTop (nhds (1 - kappa)) ∧
      Tendsto
        (fun x : ℝ => Real.log x / x *
          (∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊,
            (exceptionalPrimeDefect x 0 n + exceptionalPrimeDefect x 1 n)))
        atTop (nhds kappa) := by
  intro kappa
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 from zero_lt_one)).tendsto_div_nhds_zero
  have transfer (f : ℝ → ℕ → ℝ) (C m : ℝ)
      (hf : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ,
        x ≤ (n : ℝ) → (n : ℝ) ≤ 2 * x → |f x n| ≤ C)
      (hm : Tendsto
        (fun x : ℝ => Real.log x / x *
          (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, f x n)) atTop (nhds m)) :
      Tendsto
        (fun x : ℝ => Real.log x / x *
          (∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊, f x n)) atTop (nhds m) := by
    have hmajorant : Tendsto (fun x : ℝ => Real.log x / x * C) atTop (nhds 0) := by
      simpa only [zero_mul] using hlog.mul_const C
    have herror : Tendsto
        (fun x : ℝ => Real.log x / x *
          ((∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊, f x n) -
            ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, f x n)) atTop (nhds 0) := by
      apply squeeze_zero_norm' _ hmajorant
      filter_upwards [hf, eventually_gt_atTop (1 : ℝ)] with x hfx hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hlo : x ≤ (⌊2 * x⌋₊ : ℝ) := by
        have hfloor := Nat.lt_floor_add_one (2 * x)
        linarith only [hfloor, hx]
      have hhi : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
      have hbound :=
        (closed_interval_sum_sub_half_open_abs_le x hx0.le (f x)).trans
          (hfx _ hlo hhi)
      have hcoef : 0 ≤ Real.log x / x := div_nonneg (Real.log_nonneg hx.le) hx0.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoef, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hbound hcoef
    simpa only [← mul_add, sub_add_cancel, zero_add] using herror.add hm
  obtain ⟨hkappa, hupper, hstrict, hrho⟩ := literal_minorant_closed_true_mass
  refine ⟨hkappa, hupper, hstrict, ?_, ?_⟩
  · apply transfer _ 6251 (1 - kappa) _ hrho
    filter_upwards [eventually_literal_minorant_pointwise] with x hx n hlo hhi
    exact (hx n hlo hhi).2.2.2
  · have hclosed : Tendsto
        (fun x : ℝ => Real.log x / x *
          (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            (exceptionalPrimeDefect x 0 n + exceptionalPrimeDefect x 1 n)))
        atTop (nhds kappa) := by
      simpa only [Finset.sum_add_distrib, mul_add] using
        (exceptionalPrimeDefect_dyadic_mass_tendsto 0).add
          (exceptionalPrimeDefect_dyadic_mass_tendsto 1)
    apply transfer _ 6251 kappa _ hclosed
    filter_upwards [eventually_literal_minorant_pointwise] with x hx n hlo hhi
    have hpoint := hx n hlo hhi
    by_cases hp : n.Prime
    · have hprime := hpoint.1 hp
      simp only [hp, ite_true] at hprime
      have hzero : exceptionalPrimeDefect x 0 n + exceptionalPrimeDefect x 1 n = 0 := by
        linarith only [hprime]
      rw [hzero]
      norm_num
    · simpa only [hp, ite_false, sub_eq_add_neg, zero_add, ← neg_add, abs_neg] using
        hpoint.2.2.2

open Classical in
theorem literal_minorant_source_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (j : ℕ) (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hlevel : (1 / 2 : ℝ) + 2 * sieveOmega < 59519 / 100000)
    (hsmooth : (1 / 4 : ℝ) + 7 * sieveOmega + 2 * δ < 1058 / 3125)
    (hthree : (1 / 18 : ℝ) + 28 * sieveOmega / 9 + 2 * δ / 9 < 19 / 200)
    (hsource :
      (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * ((1 / 2 : ℝ) - 40481 / 100000) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * ((1 / 2 : ℝ) - 40481 / 100000) < 1 ∧
        68 * sieveOmega + 14 * δ < 1) ∨
      (j = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * ((1 / 2 : ℝ) - 40481 / 100000) < 1 ∧
        64 * sieveOmega + 20 * δ + 2 * ((1 / 2 : ℝ) - 40481 / 100000) < 1))
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let ρx : ℕ →₀ ℂ :=
          halfOpenSample x (fun n =>
            (((if n.Prime then (1 : ℝ) else 0) -
              exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n : ℝ) : ℂ))
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness Y j q))
        (∑ q ∈ Q, ‖PrimeGap186.fullDiscrepancy ρx q a‖) ≤
          K * x / (Real.log x) ^ A := by
  let f : ℝ → ℕ → ℂ := fun x n =>
    (((if n.Prime then (1 : ℝ) else 0) -
      exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n : ℝ) : ℂ)
  let θ : ℝ := (1 + (1 / 2 + 2 * sieveOmega)) / 2
  have hθ : θ < 1 := by dsimp only [θ]; linarith only [hlevel]
  have hgap : 0 < θ - (1 / 2 + 2 * sieveOmega) := by
    dsimp only [θ]
    linarith only [hlevel]
  have hcut : ∀ᶠ x : ℝ in atTop,
      x ^ (1 / 2 + 2 * sieveOmega) * L0 x ≤ x ^ θ := by
    have hsmall := (tendsto_order.mp hL0sub).2 _ hgap
    filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with x hsmallx hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hL : L0 x ≤ x ^ (θ - (1 / 2 + 2 * sieveOmega)) := by
      apply (Real.log_le_log_iff (hL0 x) (Real.rpow_pos_of_pos hx0 _)).mp
      rw [Real.log_rpow hx0]
      exact ((div_lt_iff₀ (Real.log_pos hx)).mp hsmallx).le
    calc
      _ ≤ x ^ (1 / 2 + 2 * sieveOmega) * x ^ (θ - (1 / 2 + 2 * sieveOmega)) :=
        mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hx0.le _)
      _ = x ^ θ := by rw [← Real.rpow_add hx0]; congr 1; ring
  intro A hA
  obtain ⟨K, X, hK, hX, hclosed⟩ :=
    literal_minorant_closed_source_coherent_log_saving_of_deligne hDeligne
      j sieveOmega δ hω hδ hlevel hsmooth hthree hsource L0 hL0 hL0sub A hA
  obtain ⟨Xe, hXe⟩ := Filter.eventually_atTop.mp
    (halfOpenSample_divisor_weight_log_transfer θ hθ 0 6251 f
      (by simpa only [f, Nat.cast_ofNat] using literal_minorant_endpoint_norm_le) A)
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp hcut
  refine ⟨K + 1, max X (max Xe Xc), by positivity,
    hX.trans_le (le_max_left _ _), ?_⟩
  intro x hx Y hY I hI a ha ρx Q
  have hxx : X ≤ x := (le_max_left _ _).trans hx
  have hxe : Xe ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxc : Xc ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hQ : Q ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ := by
    intro q hq
    have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.trans (Nat.floor_mono (hXc x hxc))⟩
  have he := hXe x hxe Q hQ (fun _ => a)
  simp only [pow_zero, one_mul] at he
  have hc : (∑ q ∈ Q,
      ‖fullDiscrepancy
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n (f x n)) q a‖) ≤
      K * x / (Real.log x) ^ A := by
    simpa only [f] using hclosed x hxx Y hY I hI a ha
  calc
    _ ≤ _ := he
    _ ≤ K * x / (Real.log x) ^ A + x / (Real.log x) ^ A :=
      (add_le_add) hc le_rfl
    _ = _ := by ring

open Classical in
theorem literal_minorant_ordinary_bv_divisor_weight_log_saving
    (η : ℝ) (hη : 0 < η) (J : ℕ) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ a : ℕ → ℕ,
        (∀ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 - η)⌋₊, Nat.Coprime (a q) q) →
        let ρx : ℕ →₀ ℂ :=
          halfOpenSample x (fun n =>
            (((if n.Prime then (1 : ℝ) else 0) -
              exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n : ℝ) : ℂ))
        (∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 - η)⌋₊,
          (q.divisors.card : ℝ) ^ J *
            ‖fullDiscrepancy ρx q (a q)‖) ≤
          K * x / (Real.log x) ^ A := by
  let f : ℝ → ℕ → ℂ := fun x n =>
    (((if n.Prime then (1 : ℝ) else 0) -
      exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n : ℝ) : ℂ)
  intro A hA
  obtain ⟨K, X, hK, hX, hclosed⟩ :=
    literal_minorant_closed_ordinary_bv_divisor_weight_log_saving η hη J A hA
  obtain ⟨Xe, hXe⟩ := Filter.eventually_atTop.mp
    (halfOpenSample_divisor_weight_log_transfer
      (1 / 2 - η) (by linarith only [hη]) J 6251 f
      (by simpa only [f, Nat.cast_ofNat] using literal_minorant_endpoint_norm_le) A)
  refine ⟨K + 1, max X Xe, by positivity, hX.trans_le (le_max_left _ _), ?_⟩
  intro x hx a ha ρx
  have he := hXe x ((le_max_right _ _).trans hx)
    (Finset.Icc 1 ⌊x ^ (1 / 2 - η)⌋₊) (Finset.Subset.refl _) a
  have hc := hclosed x ((le_max_left _ _).trans hx) a ha
  change (∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 - η)⌋₊,
    (q.divisors.card : ℝ) ^ J *
      ‖fullDiscrepancy
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n (f x n)) q (a q)‖) ≤
      K * x / (Real.log x) ^ A at hc
  calc
    _ ≤ _ := he
    _ ≤ K * x / (Real.log x) ^ A + x / (Real.log x) ^ A :=
      (add_le_add) hc le_rfl
    _ = _ := by ring

open Classical in
theorem literal_minorant_terminal_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / (10 : ℝ) ^ 6)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let ρx : ℕ →₀ ℂ :=
          halfOpenSample x (fun n =>
            (((if n.Prime then (1 : ℝ) else 0) -
              exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n : ℝ) : ℂ))
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ ((5253 : ℝ) / 10000) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness Y 3 q))
        (∑ q ∈ Q, ‖fullDiscrepancy ρx q a‖) ≤
          K * x / (Real.log x) ^ A := by
  have h := literal_minorant_source_coherent_log_saving_of_deligne hDeligne
    3 (253 / 20000) δ (by norm_num) hδ (by norm_num)
    (by linarith only [hδsmall]) (by linarith only [hδsmall])
    (Or.inr (Or.inr ⟨rfl, by linarith only [hδsmall],
      by linarith only [hδsmall], by linarith only [hδsmall]⟩)) L0 hL0 hL0sub
  norm_num only at h ⊢
  exact h

end

section
open Finset

def auxiliaryPrimeState (i : Fin 40) (s : Bool × Option (Fin 39)) :
    Finset (Fin 40) :=
  (if s.1 then {i} else ∅) ∪ s.2.toFinset.map i.succAboveEmb

noncomputable def selbergPrimePsi
    (p : ℕ) (h : Fin 40 → ℕ) (j : Fin 40) (n : ℕ) : ℝ :=
  (1 - (p : ℝ) * (if p ∣ n + h j then 1 else 0)) / ((p : ℝ) - 1)

noncomputable def auxiliaryCategoricalGram
    (p : ℕ) (h : Fin 40 → ℕ) (i : Fin 40)
    (s t : Bool × Option (Fin 39)) : ℝ :=
  (1 / (p : ℝ)) * ∑ n ∈ Finset.range p,
    (∏ j ∈ auxiliaryPrimeState i s, selbergPrimePsi p h j n) *
      (∏ j ∈ auxiliaryPrimeState i t, selbergPrimePsi p h j n)

noncomputable def auxiliaryIndependentGram
    (p : ℕ) (i : Fin 40) (s t : Bool × Option (Fin 39)) : ℝ :=
  let ψ : Bool → ℝ :=
    fun b => (1 - (p : ℝ) * (if b then 1 else 0)) / ((p : ℝ) - 1)
  ∑ ω : Fin 40 → Bool,
    (∏ j : Fin 40, if ω j then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)) *
      (∏ j ∈ auxiliaryPrimeState i s, ψ (ω j)) *
        (∏ j ∈ auxiliaryPrimeState i t, ψ (ω j))

theorem difference_prime_dvd_presieving (H : Finset ℕ) (x : ℝ)
    {a b p : ℕ} (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
    (hp : p.Prime) (hpd : p ∣ Nat.dist a b) : p ∣ presievingModulus H x := by
  classical
  unfold presievingModulus
  apply Finset.dvd_prod_of_mem (fun q : ℕ => q)
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr ⟨b, hb,
    Nat.mem_primeFactors.mpr ⟨hp, hpd, fun hzero => hab (Nat.eq_of_dist_eq_zero hzero)⟩⟩⟩

theorem auxiliaryPrimeState_false_none (i : Fin 40) :
    auxiliaryPrimeState i (false, none) = ∅ := by
  simp [auxiliaryPrimeState]

theorem auxiliaryPrimeState_true_none (i : Fin 40) :
    auxiliaryPrimeState i (true, none) = {i} := by
  simp [auxiliaryPrimeState]

theorem auxiliaryPrimeState_false_some (i : Fin 40) (j : Fin 39) :
    auxiliaryPrimeState i (false, some j) = {i.succAbove j} := by
  simp [auxiliaryPrimeState]

theorem auxiliaryPrimeState_true_some (i : Fin 40) (j : Fin 39) :
    auxiliaryPrimeState i (true, some j) = {i, i.succAbove j} := by
  simp [auxiliaryPrimeState]

theorem auxiliaryPrimeState_injective (i : Fin 40) :
    Function.Injective (auxiliaryPrimeState i) := by
  classical
  have hmem (s : Bool × Option (Fin 39)) :
      i ∈ auxiliaryPrimeState i s ↔ s.1 := by
    rcases s with ⟨b, o⟩
    cases b <;> cases o <;> simp [auxiliaryPrimeState]
  have herase (s : Bool × Option (Fin 39)) :
      (auxiliaryPrimeState i s).erase i = s.2.toFinset.map i.succAboveEmb := by
    rcases s with ⟨b, o⟩
    cases b <;> cases o <;> simp [auxiliaryPrimeState]
  intro s t hst
  have hb : s.1 = t.1 := by
    apply Bool.eq_iff_iff.mpr
    rw [← hmem s, ← hmem t, hst]
  have ho : s.2.toFinset = t.2.toFinset := by
    apply Finset.map_injective i.succAboveEmb
    rw [← herase s, ← herase t, hst]
  apply Prod.ext hb
  cases hs : s.2 <;> cases ht : t.2 <;> simp_all

theorem auxiliaryPrimeState_image (i : Fin 40) :
    Finset.univ.image (auxiliaryPrimeState i) =
      ({∅, {i}} : Finset (Finset (Fin 40))) ∪
        ((Finset.univ.erase i).image fun j => {j}) ∪
        ((Finset.univ.erase i).image fun j => {i, j}) := by
  classical
  ext S
  constructor
  · intro hS
    obtain ⟨⟨b, o⟩, _, rfl⟩ := Finset.mem_image.mp hS
    cases b with
    | false =>
      cases o with
      | none => simp [auxiliaryPrimeState_false_none]
      | some j =>
        rw [auxiliaryPrimeState_false_some]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i.succAbove j, by simp, rfl⟩))
    | true =>
      cases o with
      | none => simp [auxiliaryPrimeState_true_none]
      | some j =>
        rw [auxiliaryPrimeState_true_some]
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i.succAbove j, by simp, rfl⟩)
  · intro hS
    rcases Finset.mem_union.mp hS with hS | hS
    · rcases Finset.mem_union.mp hS with hS | hS
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl
        · exact Finset.mem_image.mpr ⟨(false, none), Finset.mem_univ _,
            auxiliaryPrimeState_false_none i⟩
        · exact Finset.mem_image.mpr ⟨(true, none), Finset.mem_univ _,
            auxiliaryPrimeState_true_none i⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
        refine Finset.mem_image.mpr ⟨(false, some k), Finset.mem_univ _, ?_⟩
        rw [auxiliaryPrimeState_false_some, hk]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
      refine Finset.mem_image.mpr ⟨(true, some k), Finset.mem_univ _, ?_⟩
      rw [auxiliaryPrimeState_true_some, hk]

theorem auxiliaryPrimeState_card_states (i : Fin 40) :
    (Finset.univ.image (auxiliaryPrimeState i)).card = 80 := by
  classical
  rw [Finset.card_image_of_injective _ (auxiliaryPrimeState_injective i)]
  simp

theorem auxiliaryIndependentGram_mass (p : ℕ) (i : Fin 40) (hp : p.Prime)
    (hD : ∀ s t : Bool × Option (Fin 39),
      auxiliaryIndependentGram p i s t =
        if s = t then 1 / ((p : ℝ) - 1) ^ (auxiliaryPrimeState i s).card else 0) :
    let a : ℝ := (p : ℝ) - 1
    let d : ℝ := ∑ s : Bool × Option (Fin 39),
      ∑ t : Bool × Option (Fin 39), auxiliaryIndependentGram p i s t
    d = (1 + 39 / a) * (1 + 1 / a) ∧
      1 ≤ d ∧ d ≤ (1 + 1 / a) ^ 40 := by
  classical
  dsimp only
  let a : ℝ := (p : ℝ) - 1
  have ha1 : 1 ≤ a := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    dsimp [a]
    linarith
  have ha : a ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ha1)
  have hb : 0 ≤ 1 / a := div_nonneg zero_le_one (le_trans zero_le_one ha1)
  have hdiag :
      (∑ s : Bool × Option (Fin 39),
        ∑ t : Bool × Option (Fin 39), auxiliaryIndependentGram p i s t) =
      ∑ s : Bool × Option (Fin 39), 1 / a ^ (auxiliaryPrimeState i s).card := by
    simp only [a, hD, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hmass :
      (∑ s : Bool × Option (Fin 39), 1 / a ^ (auxiliaryPrimeState i s).card) =
        (1 + 39 / a) * (1 + 1 / a) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [auxiliaryPrimeState]
    field_simp [ha]
    ring
  have hd := hdiag.trans hmass
  refine ⟨hd, ?_, ?_⟩
  · rw [hd]
    have h39 : 0 ≤ 39 / a := div_nonneg (by norm_num) (le_trans zero_le_one ha1)
    nlinarith [mul_nonneg h39 hb]
  · rw [hd]
    have hpow : 1 + (39 : ℝ) * (1 / a) ≤ (1 + 1 / a) ^ 39 :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / a) 39
    calc
      (1 + 39 / a) * (1 + 1 / a) =
          (1 + (39 : ℝ) * (1 / a)) * (1 + 1 / a) := by ring
      _ ≤ (1 + 1 / a) ^ 39 * (1 + 1 / a) :=
        mul_le_mul_of_nonneg_right hpow (by linarith)
      _ = (1 + 1 / a) ^ 40 := (pow_succ _ 39).symm

theorem auxiliaryIndependentGram_product (p : ℕ) (i : Fin 40)
    (s t : Bool × Option (Fin 39)) :
    let ψ : Bool → ℝ :=
      fun b => (1 - (p : ℝ) * (if b then 1 else 0)) / ((p : ℝ) - 1)
    auxiliaryIndependentGram p i s t =
      ∏ j : Fin 40, ∑ b : Bool,
        (if b then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)) *
          (if j ∈ auxiliaryPrimeState i s then ψ b else 1) *
            (if j ∈ auxiliaryPrimeState i t then ψ b else 1) := by
  classical
  dsimp only
  rw [Fintype.prod_sum]
  simp only [auxiliaryIndependentGram, Finset.prod_mul_distrib,
    Finset.prod_ite_mem_eq]

theorem auxiliaryIndependentGram_eq (p : ℕ) (i : Fin 40)
    (s t : Bool × Option (Fin 39)) (hp : p.Prime)
    (hinj : Function.Injective (auxiliaryPrimeState i)) :
    auxiliaryIndependentGram p i s t =
      if s = t then 1 / ((p : ℝ) - 1) ^ (auxiliaryPrimeState i s).card else 0 := by
  classical
  let S := auxiliaryPrimeState i s
  let T := auxiliaryPrimeState i t
  let ψ : Bool → ℝ :=
    fun b => (1 - (p : ℝ) * (if b then 1 else 0)) / ((p : ℝ) - 1)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
  have ha : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hmoment (j : Fin 40) :
      (∑ b : Bool,
        (if b then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)) *
          (if j ∈ S then ψ b else 1) * (if j ∈ T then ψ b else 1)) =
        if j ∈ S then (if j ∈ T then 1 / ((p : ℝ) - 1) else 0)
        else (if j ∈ T then 0 else 1) := by
    dsimp only [ψ]
    rw [Fintype.sum_bool]
    by_cases hs : j ∈ S <;> by_cases ht : j ∈ T
    all_goals
      simp only [hs, ht, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, sub_zero]
      field_simp [hp0, ha]
      ring
  calc
    auxiliaryIndependentGram p i s t =
        ∏ j : Fin 40,
          if j ∈ S then (if j ∈ T then 1 / ((p : ℝ) - 1) else 0)
          else (if j ∈ T then 0 else 1) := by
      rw [auxiliaryIndependentGram_product]
      exact Finset.prod_congr rfl fun j _ => hmoment j
    _ = if s = t then 1 / ((p : ℝ) - 1) ^ S.card else 0 := by
      by_cases hst : s = t
      · subst t
        rw [ite_eq_left rfl]
        simp +contextual [S, T]
      · rw [ite_eq_right hst]
        have hST : S ≠ T := fun h => hst (hinj h)
        have hdiff : ∃ j : Fin 40, ¬ (j ∈ S ↔ j ∈ T) := by
          by_contra! h
          exact hST (Finset.ext h)
        obtain ⟨j, hj⟩ := hdiff
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp_all

theorem physical_residues_injective
    {𝓗 : Finset ℕ} {h𝓗_card : 𝓗.card = 40}
    (x : ℝ) (p : ℕ) (hp : p.Prime)
    (hpW : ¬ p ∣ presievingModulus 𝓗 x) :
    Function.Injective (fun j : Fin 40 =>
      (𝓗.orderEmbOfFin h𝓗_card j : ZMod p)) := by
  intro j k heq
  apply (𝓗.orderEmbOfFin h𝓗_card).injective
  by_contra hne
  apply hpW
  apply difference_prime_dvd_presieving 𝓗 x
    (𝓗.orderEmbOfFin_mem h𝓗_card j)
    (𝓗.orderEmbOfFin_mem h𝓗_card k) hne hp
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ p).mp heq
  rw [Nat.dist]
  exact dvd_add hmod.symm.dvd' hmod.dvd'

theorem residue_hit_unique (p : ℕ) (h : Fin 40 → ℕ)
    (hinj : Function.Injective (fun j => (h j : ZMod p)))
    (n : ℕ) (j k : Fin 40) (hj : p ∣ n + h j) (hk : p ∣ n + h k) : j = k := by
  apply hinj
  have hj' : (n : ZMod p) + (h j : ZMod p) = 0 := by
    simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (n + h j) p).mpr hj
  have hk' : (n : ZMod p) + (h k : ZMod p) = 0 := by
    simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (n + h k) p).mpr hk
  exact add_left_cancel (hj'.trans hk'.symm)

theorem single_pole_count (p c : ℕ) (hp : 0 < p) :
    (∑ n ∈ Finset.range p, if p ∣ n + c then (1 : ℝ) else 0) = 1 := by
  classical
  let : NeZero p := ⟨ne_of_gt hp⟩
  let m : ℕ := (-(c : ZMod p)).val
  have hm : m ∈ Finset.range p := Finset.mem_range.mpr (ZMod.val_lt _)
  have hiff (n : ℕ) (hn : n ∈ Finset.range p) : p ∣ n + c ↔ n = m := by
    constructor
    · intro hd
      have heq : (n : ZMod p) = -(c : ZMod p) := by
        apply eq_neg_iff_add_eq_zero.mpr
        simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (n + c) p).mpr hd
      have hv := congrArg ZMod.val heq
      simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)] using hv
    · rintro rfl
      apply (ZMod.natCast_eq_zero_iff (m + c) p).mp
      simp only [Nat.cast_add, m, ZMod.natCast_zmod_val, neg_add_cancel]
  calc
    _ = ∑ n ∈ Finset.range p, if n = m then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun n hn => by simp only [hiff n hn]
    _ = 1 := by simp [hm]

theorem categorical_numerator_identity (p : ℕ) (h : Fin 40 → ℕ)
    (hinj : Function.Injective (fun j => (h j : ZMod p)))
    (S T : Finset (Fin 40)) (n : ℕ) :
    (∏ j ∈ S, (1 - (p : ℝ) * (if p ∣ n + h j then 1 else 0))) *
        (∏ j ∈ T, (1 - (p : ℝ) * (if p ∣ n + h j then 1 else 0))) =
      1 - (p : ℝ) * (∑ j ∈ S ∪ T, if p ∣ n + h j then 1 else 0) +
        (p : ℝ) * ((p : ℝ) - 1) *
          (∑ j ∈ S ∩ T, if p ∣ n + h j then 1 else 0) := by
  classical
  by_cases hex : ∃ j : Fin 40, p ∣ n + h j
  · obtain ⟨j, hj⟩ := hex
    have hiff (k : Fin 40) : p ∣ n + h k ↔ k = j :=
      ⟨fun hk => residue_hit_unique p h hinj n k j hk hj, fun hk => hk ▸ hj⟩
    simp_rw [hiff, mul_ite, mul_one, mul_zero, sub_ite, sub_zero]
    by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [hs, ht]
    ring
  · simp [not_exists.mp hex]

theorem auxiliaryCategoricalGram_eq (p : ℕ) (h : Fin 40 → ℕ) (i : Fin 40)
    (s t : Bool × Option (Fin 39)) (hp : p.Prime)
    (hinj : Function.Injective (fun j => (h j : ZMod p))) :
    let a : ℝ := (p : ℝ) - 1
    let S := auxiliaryPrimeState i s
    let T := auxiliaryPrimeState i t
    auxiliaryCategoricalGram p h i s t =
      (1 - ((S ∪ T).card : ℝ) + a * ((S ∩ T).card : ℝ)) /
        a ^ (S.card + T.card) := by
  classical
  let a : ℝ := (p : ℝ) - 1
  let S := auxiliaryPrimeState i s
  let T := auxiliaryPrimeState i t
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
  have ha : a ≠ 0 := sub_ne_zero.mpr hp1
  have hterm (n : ℕ) :
      (∏ j ∈ S, selbergPrimePsi p h j n) *
          (∏ j ∈ T, selbergPrimePsi p h j n) =
        (1 - (p : ℝ) * (∑ j ∈ S ∪ T, if p ∣ n + h j then 1 else 0) +
          (p : ℝ) * a * (∑ j ∈ S ∩ T, if p ∣ n + h j then 1 else 0)) /
            a ^ (S.card + T.card) := by
    simp only [selbergPrimePsi, Finset.prod_div_distrib, Finset.prod_const,
      div_mul_div_comm, ← pow_add]
    exact congrArg (fun z : ℝ => z / a ^ (S.card + T.card))
      (categorical_numerator_identity p h hinj S T n)
  have hmass (R : Finset (Fin 40)) :
      (∑ n ∈ Finset.range p, ∑ j ∈ R, if p ∣ n + h j then (1 : ℝ) else 0) =
        (R.card : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [single_pole_count p _ hp.pos]
    simp
  change (1 / (p : ℝ)) * (∑ n ∈ Finset.range p,
      (∏ j ∈ S, selbergPrimePsi p h j n) * (∏ j ∈ T, selbergPrimePsi p h j n)) =
    (1 - ((S ∪ T).card : ℝ) + a * ((S ∩ T).card : ℝ)) / a ^ (S.card + T.card)
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hmass (S ∪ T), hmass (S ∩ T)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  field_simp [hp0, ha]

theorem selbergPrimePsi_pair (p : ℕ) (h : Fin 40 → ℕ) (hp : p.Prime)
    (hinj : Function.Injective (fun j => (h j : ZMod p)))
    (j k : Fin 40) (hjk : j ≠ k) (n : ℕ) :
    selbergPrimePsi p h j n * selbergPrimePsi p h k n =
      (selbergPrimePsi p h j n + selbergPrimePsi p h k n) / ((p : ℝ) - 1) -
        1 / ((p : ℝ) - 1) ^ 2 := by
  have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
  have ha : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hnot : ¬ (p ∣ n + h j ∧ p ∣ n + h k) :=
    fun hh => hjk (residue_hit_unique p h hinj n j k hh.1 hh.2)
  unfold selbergPrimePsi
  by_cases hj : p ∣ n + h j <;> by_cases hk : p ∣ n + h k
  · exact (hnot ⟨hj, hk⟩).elim
  all_goals
    simp only [hj, hk, ↓reduceIte, mul_one, mul_zero, sub_zero]
    field_simp [ha]
    ring

theorem auxiliary_abs_div_four_le (a z : ℝ) (ha : 0 < a)
    (hz : |z| ≤ 2 * a ^ 2) : |z / a ^ 4| ≤ 2 / a ^ 2 := by
  rw [abs_div, abs_of_pos (pow_pos ha 4),
    div_le_div_iff₀ (pow_pos ha 4) (pow_pos ha 2)]
  nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg a)]

theorem auxiliary_state_formula_error (p : ℕ) (hp : p.Prime)
    (i : Fin 40) (s t : Bool × Option (Fin 39)) :
    let a : ℝ := (p : ℝ) - 1
    let S := auxiliaryPrimeState i s
    let T := auxiliaryPrimeState i t
    |(1 - ((S ∪ T).card : ℝ) + a * ((S ∩ T).card : ℝ)) /
        a ^ (S.card + T.card) - (if s = t then 1 / a ^ S.card else 0)| ≤
      8 / (p : ℝ) ^ 2 := by
  classical
  let a : ℝ := (p : ℝ) - 1
  let S := auxiliaryPrimeState i s
  let T := auxiliaryPrimeState i t
  let e : ℝ := (1 - ((S ∪ T).card : ℝ) + a * ((S ∩ T).card : ℝ)) /
    a ^ (S.card + T.card) - (if s = t then 1 / a ^ S.card else 0)
  change |e| ≤ 8 / (p : ℝ) ^ 2
  have hpcast : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hapos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have haa : a ≤ a ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hapos.le]
  have hcases :
      e = 0 / a ^ 4 ∨ e = -(a ^ 2) / a ^ 4 ∨
        e = (a ^ 2 - a) / a ^ 4 ∨ e = -(2 * a) / a ^ 4 ∨
        e = -((a - 1) ^ 2) / a ^ 4 ∨ e = (a - 2) / a ^ 4 := by
    rcases s with ⟨b, u⟩
    rcases t with ⟨c, v⟩
    dsimp [e, S, T]
    by_cases huv : u = v <;>
      cases b <;> cases c <;> cases u <;> cases v <;>
      simp_all only [Nat.ofNat_le_cast, auxiliaryPrimeState, Bool.false_eq_true, ↓reduceIte,
        Option.toFinset_none, map_empty, union_idempotent, card_empty, CharP.cast_eq_zero,
        sub_zero, inter_self, mul_zero, add_zero, pow_zero, ne_eq, eq_comm, zero_ne_one,
        not_false_eq_true, div_self, sub_self, zero_div, true_or, reduceCtorEq,
        Option.some.injEq, Option.toFinset_some, map_singleton, Fin.succAboveEmb_apply,
        empty_union, card_singleton, Nat.cast_one, mul_one, zero_add, Nat.reduceAdd, pow_one,
        one_div, union_empty, notMem_empty, inter_singleton_of_notMem, Prod.mk.injEq, and_true,
        singleton_union, union_insert, mem_singleton, Fin.ne_succAbove, card_insert_of_notMem,
        Nat.cast_ofNat, inter_insert_of_notMem, inter_empty, insert_union, mem_insert, or_true,
        inter_singleton_of_mem, not_true_eq_false, and_false, Fin.succAbove_inj, and_self,
        or_self, or_false, insert_eq_of_mem, inter_insert_of_mem, insert_empty_eq] <;>
      solve
      | left; field_simp [ne_of_gt hapos]; ring
      | right; left; field_simp [ne_of_gt hapos]; ring
      | right; right; left; field_simp [ne_of_gt hapos]; ring
      | right; right; right; left; field_simp [ne_of_gt hapos]; ring
      | right; right; right; right; left; field_simp [ne_of_gt hapos]; ring
      | right; right; right; right; right; field_simp [ne_of_gt hapos]; ring
  have hsmall : |e| ≤ 2 / a ^ 2 := by
    rcases hcases with h | h | h | h | h | h <;> rw [h] <;>
      apply auxiliary_abs_div_four_le a _ hapos <;>
      rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (a - 1)]
  refine hsmall.trans ?_
  have hp_eq : (p : ℝ) = a + 1 := by dsimp [a]; ring
  apply (div_le_div_iff₀ (pow_pos hapos 2) (sq_pos_of_pos (by linarith))).mpr
  rw [hp_eq]
  nlinarith [sq_nonneg (a - 1)]

open Classical in
theorem selberg40_auxiliary_local_gram
    {𝓗 : Finset ℕ} {h𝓗_card : 𝓗.card = 40}
    (x : ℝ) (i : Fin 40) (p : ℕ)
    (hp : p.Prime) (hpW : ¬ p ∣ presievingModulus 𝓗 x) :
    let h : Fin 40 → ℕ :=
      𝓗.orderEmbOfFin h𝓗_card
    let a : ℝ := (p : ℝ) - 1
    let A : Finset (Finset (Fin 40)) := Finset.univ.image (auxiliaryPrimeState i)
    let d : ℝ := ∑ s : Bool × Option (Fin 39),
      ∑ t : Bool × Option (Fin 39), auxiliaryIndependentGram p i s t
    Function.Injective (auxiliaryPrimeState i) ∧
      A = ({∅, {i}} : Finset (Finset (Fin 40))) ∪
        ((Finset.univ.erase i).image fun j => {j}) ∪
        ((Finset.univ.erase i).image fun j => {i, j}) ∧
      A.card = 80 ∧
      (∀ j : Fin 39, ∀ n : ℕ,
        selbergPrimePsi p h i n * selbergPrimePsi p h (i.succAbove j) n =
          (selbergPrimePsi p h i n + selbergPrimePsi p h (i.succAbove j) n) / a -
            1 / a ^ 2) ∧
      (∀ s t : Bool × Option (Fin 39),
        let S := auxiliaryPrimeState i s
        let T := auxiliaryPrimeState i t
        auxiliaryCategoricalGram p h i s t =
            (1 - ((S ∪ T).card : ℝ) + a * ((S ∩ T).card : ℝ)) /
              a ^ (S.card + T.card) ∧
          auxiliaryIndependentGram p i s t =
            (if s = t then 1 / a ^ S.card else 0) ∧
          |auxiliaryCategoricalGram p h i s t -
            auxiliaryIndependentGram p i s t| ≤ 8 / (p : ℝ) ^ 2) ∧
      (∑ s : Bool × Option (Fin 39), ∑ t : Bool × Option (Fin 39),
        |auxiliaryCategoricalGram p h i s t -
          auxiliaryIndependentGram p i s t|) ≤ 51200 / (p : ℝ) ^ 2 ∧
      d = (1 + 39 / a) * (1 + 1 / a) ∧
      1 ≤ d ∧ d ≤ (1 + 1 / a) ^ 40 := by
  dsimp only
  let h : Fin 40 → ℕ :=
    𝓗.orderEmbOfFin h𝓗_card
  have hres : Function.Injective (fun j => (h j : ZMod p)) :=
    physical_residues_injective (𝓗 := 𝓗) (h𝓗_card := h𝓗_card) x p hp hpW
  have hD := fun s t => auxiliaryIndependentGram_eq p i s t hp
    (auxiliaryPrimeState_injective i)
  have hK := fun s t => auxiliaryCategoricalGram_eq p h i s t hp hres
  have herr (s t : Bool × Option (Fin 39)) :
      |auxiliaryCategoricalGram p h i s t - auxiliaryIndependentGram p i s t| ≤
        8 / (p : ℝ) ^ 2 := by
    rw [hK s t, hD s t]
    exact auxiliary_state_formula_error p hp i s t
  refine ⟨auxiliaryPrimeState_injective i, auxiliaryPrimeState_image i,
    auxiliaryPrimeState_card_states i, ?_, ?_, ?_,
    auxiliaryIndependentGram_mass p i hp hD⟩
  · intro j n
    exact selbergPrimePsi_pair p h hp hres i (i.succAbove j) (Fin.ne_succAbove i j) n
  · intro s t
    exact ⟨hK s t, hD s t, herr s t⟩
  · calc
      _ ≤ ∑ s : Bool × Option (Fin 39), ∑ t : Bool × Option (Fin 39),
          (8 / (p : ℝ) ^ 2) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => herr s t
      _ = 51200 / (p : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
        ring

noncomputable def selbergCoefficient
    {ι : Type*} [Fintype ι] (y : (ι → ℕ) →₀ ℝ) (d : ι → ℕ) : ℝ := by
  classical
  exact (ArithmeticFunction.moebius (∏ i, d i) : ℝ) *
    (∏ i, (d i : ℝ)) *
    y.sum (fun r yr =>
      if ∀ i, d i ∣ r i then yr / (∏ i, ((r i).totient : ℝ)) else 0)

theorem coprime_of_squarefree_fintype_prod
    {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (hd : Squarefree (∏ i, d i)) {i j : ι} (hij : i ≠ j) :
    Nat.Coprime (d i) (d j) := by
  classical
  apply Nat.coprime_of_squarefree_mul
  apply hd.squarefree_of_dvd
  simpa [Finset.prod_pair hij] using
    Finset.prod_dvd_prod_of_subset ({i, j} : Finset ι) Finset.univ d (by simp)

theorem selbergCoefficient_eq_prod
    {ι : Type*} [Fintype ι] (y : (ι → ℕ) →₀ ℝ)
    (hy : ∀ r ∈ y.support, Squarefree (∏ i, r i)) (d : ι → ℕ) :
    selbergCoefficient y d =
      (∏ i, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ)) *
        y.sum (fun r yr =>
          if ∀ i, d i ∣ r i then yr / (∏ i, ((r i).totient : ℝ)) else 0) := by
  classical
  rw [selbergCoefficient, Finsupp.mul_sum, Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro r hr
  by_cases hdr : ∀ i, d i ∣ r i
  · have hd : Squarefree (∏ i, d i) :=
      (hy r hr).squarefree_of_dvd (Finset.prod_dvd_prod_of_dvd d r (fun i _ => hdr i))
    have hmu : (ArithmeticFunction.moebius (∏ i, d i) : ℝ) =
        ∏ i, (ArithmeticFunction.moebius (d i) : ℝ) := by
      exact_mod_cast ArithmeticFunction.IsMultiplicative.map_prod d
        ArithmeticFunction.isMultiplicative_moebius Finset.univ
        (fun i _ j _ hij => coprime_of_squarefree_fintype_prod d hd hij)
    simp only [ite_eq_left hdr, hmu, Finset.prod_mul_distrib]
  · simp only [ite_eq_right hdr, mul_zero]

theorem auxiliary_prime_selection_mem (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : P → Bool) :
    (∏ p : P, if b p then (p : ℕ) else 1) ∈ (∏ p ∈ P, p).divisors := by
  classical
  refine Nat.mem_divisors.mpr ⟨?_, (squarefree_prime_prod P hP).ne_zero⟩
  rw [← Finset.prod_coe_sort P (fun p : ℕ => p)]
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  split_ifs <;> simp

theorem auxiliary_prime_selection_dvd_iff (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : P → Bool) (p : P) :
    (p : ℕ) ∣ (∏ a : P, if b a then (a : ℕ) else 1) ↔ b p = true := by
  classical
  rw [(hP p.val p.property).prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨a, _, ha⟩
    by_cases hb : b a = true
    · rw [ite_eq_left hb] at ha
      have hap : a = p := Subtype.ext
        (((hP a.val a.property).dvd_iff_eq (hP p.val p.property).ne_one).mp ha)
      simpa only [hap] using hb
    · rw [ite_eq_right hb] at ha
      exact False.elim ((hP p.val p.property).ne_one (Nat.dvd_one.mp ha))
  · intro hp
    refine ⟨p, Finset.mem_univ p, ?_⟩
    simp only [hp, ite_true, dvd_refl]

theorem auxiliary_prime_selection_recover (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ℕ) (hr : r ∈ (∏ p ∈ P, p).divisors) :
    (∏ p : P, if decide ((p : ℕ) ∣ r) then (p : ℕ) else 1) = r := by
  classical
  have hq := (squarefree_prime_prod P hP).ne_zero
  calc
    _ = ∏ p ∈ P.filter (fun p => p ∣ r), p := by
      simp only [Finset.prod_filter, decide_eq_true_eq]
      exact Finset.prod_coe_sort P (fun p : ℕ => if p ∣ r then p else 1)
    _ = ∏ p ∈ r.primeFactors, p := by
      rw [← Nat.primeFactors_prod hP,
        Nat.primeFactors_filter_dvd_of_dvd hq (Nat.mem_divisors.mp hr).1]
    _ = r := Nat.prod_primeFactors_of_squarefree
      ((squarefree_prime_prod P hP).squarefree_of_dvd (Nat.mem_divisors.mp hr).1)

theorem auxiliary_root_valid (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (σ : P → Bool × Option (Fin 39)) :
    let q : ℕ := ∏ p ∈ P, p
    let rootA : Fin 1 → ℕ := fun _ => ∏ p : P, if (σ p).1 then (p : ℕ) else 1
    let rootR : Fin 39 → ℕ :=
      fun j => ∏ p : P, if (σ p).2 = some j then (p : ℕ) else 1
    rootA 0 ∈ q.divisors ∧ Squarefree (∏ j, rootR j) ∧
      ∀ j, rootR j ∈ q.divisors := by
  classical
  dsimp only
  refine ⟨auxiliary_prime_selection_mem P hP (fun p => (σ p).1), ?_, ?_⟩
  · have hprod :
        (∏ j : Fin 39, ∏ p : P, if (σ p).2 = some j then (p : ℕ) else 1) =
          ∏ p : P, if (σ p).2.isSome then (p : ℕ) else 1 := by
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro p _
      cases (σ p).2 <;> simp
    rw [hprod]
    exact (squarefree_prime_prod P hP).squarefree_of_dvd
      (Nat.mem_divisors.mp
        (auxiliary_prime_selection_mem P hP (fun p => (σ p).2.isSome))).1
  · intro j
    simpa only [decide_eq_true_eq] using
      auxiliary_prime_selection_mem P hP (fun p => decide ((σ p).2 = some j))

theorem auxiliary_root_injective (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    let rootA : (P → Bool × Option (Fin 39)) → (Fin 1 → ℕ) :=
      fun σ _ => ∏ p : P, if (σ p).1 then (p : ℕ) else 1
    let rootR : (P → Bool × Option (Fin 39)) → (Fin 39 → ℕ) :=
      fun σ j => ∏ p : P, if (σ p).2 = some j then (p : ℕ) else 1
    Function.Injective (fun σ => (rootA σ, rootR σ)) := by
  classical
  intro rootA rootR σ τ hστ
  have hA : rootA σ = rootA τ := congrArg Prod.fst hστ
  have hR : rootR σ = rootR τ := congrArg Prod.snd hστ
  have hRiff (ω : P → Bool × Option (Fin 39)) (p : P) (j : Fin 39) :
      (p : ℕ) ∣ rootR ω j ↔ (ω p).2 = some j := by
    simpa only [rootR, decide_eq_true_eq] using
      auxiliary_prime_selection_dvd_iff P hP
        (fun a => decide ((ω a).2 = some j)) p
  funext p
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    rw [← auxiliary_prime_selection_dvd_iff P hP (fun a => (σ a).1) p,
      ← auxiliary_prime_selection_dvd_iff P hP (fun a => (τ a).1) p]
    change (p : ℕ) ∣ rootA σ 0 ↔ (p : ℕ) ∣ rootA τ 0
    rw [hA]
  · apply Option.ext
    intro j
    rw [← hRiff σ p j, ← hRiff τ p j, hR]

theorem auxiliary_root_configuration (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    let q : ℕ := ∏ p ∈ P, p
    let rootA : (P → Bool × Option (Fin 39)) → (Fin 1 → ℕ) :=
      fun σ _ => ∏ p : P, if (σ p).1 then (p : ℕ) else 1
    let rootR : (P → Bool × Option (Fin 39)) → (Fin 39 → ℕ) :=
      fun σ j => ∏ p : P, if (σ p).2 = some j then (p : ℕ) else 1
    ∀ (s : Fin 1 → ℕ) (r : Fin 39 → ℕ),
      (s 0 ∈ q.divisors ∧ Squarefree (∏ j, r j) ∧ ∀ j, r j ∈ q.divisors) ↔
        ∃! σ : P → Bool × Option (Fin 39), rootA σ = s ∧ rootR σ = r := by
  classical
  intro q rootA rootR s r
  constructor
  · rintro ⟨hs, hsq, hr⟩
    have howner_unique (p : P) (j k : Fin 39)
        (hj : (p : ℕ) ∣ r j) (hk : (p : ℕ) ∣ r k) : j = k := by
      by_contra hjk
      exact (hP p.val p.property).ne_one
        (Nat.eq_one_of_dvd_coprimes
          (coprime_of_squarefree_fintype_prod r hsq hjk) hj hk)
    let owner (p : P) : Option (Fin 39) :=
      if H : ∃ j, (p : ℕ) ∣ r j then some H.choose else none
    have howner (p : P) (j : Fin 39) : owner p = some j ↔ (p : ℕ) ∣ r j := by
      dsimp only [owner]
      split_ifs with H
      · constructor
        · intro heq
          have hj : H.choose = j := Option.some.inj heq
          exact hj ▸ H.choose_spec
        · intro hj
          exact congrArg some (howner_unique p H.choose j H.choose_spec hj)
      · constructor
        · intro heq
          cases heq
        · intro hj
          exact False.elim (H ⟨j, hj⟩)
    let σ (p : P) : Bool × Option (Fin 39) := (decide ((p : ℕ) ∣ s 0), owner p)
    have hA : rootA σ = s := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact auxiliary_prime_selection_recover P hP (s 0) hs
    have hR : rootR σ = r := by
      funext j
      simpa only [rootR, σ, howner, decide_eq_true_eq] using
        auxiliary_prime_selection_recover P hP (r j) (hr j)
    refine ⟨σ, ⟨hA, hR⟩, ?_⟩
    intro τ hτ
    apply auxiliary_root_injective P hP
    exact Prod.ext (hτ.1.trans hA.symm) (hτ.2.trans hR.symm)
  · rintro ⟨σ, ⟨hA, hR⟩, _⟩
    have hv := auxiliary_root_valid P hP σ
    change rootA σ 0 ∈ q.divisors ∧ Squarefree (∏ j, rootR σ j) ∧
      (∀ j, rootR σ j ∈ q.divisors) at hv
    rw [hA, hR] at hv
    exact hv

theorem auxiliary_root_sum {M : Type*} [AddCommMonoid M]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (f : (Fin 1 → ℕ) → (Fin 39 → ℕ) → M) :
    let q : ℕ := ∏ p ∈ P, p
    let rootA : (P → Bool × Option (Fin 39)) → (Fin 1 → ℕ) :=
      fun σ _ => ∏ p : P, if (σ p).1 then (p : ℕ) else 1
    let rootR : (P → Bool × Option (Fin 39)) → (Fin 39 → ℕ) :=
      fun σ j => ∏ p : P, if (σ p).2 = some j then (p : ℕ) else 1
    (∑ σ : P → Bool × Option (Fin 39), f (rootA σ) (rootR σ)) =
      ∑ s ∈ Fintype.piFinset (fun _ : Fin 1 => q.divisors),
        ∑ r ∈ (Fintype.piFinset (fun _ : Fin 39 => q.divisors)).filter
          (fun r => Squarefree (∏ j, r j)), f s r := by
  classical
  intro q rootA rootR
  let SA := Fintype.piFinset (fun _ : Fin 1 => q.divisors)
  let SR := (Fintype.piFinset (fun _ : Fin 39 => q.divisors)).filter
    (fun r => Squarefree (∏ j, r j))
  have hmem (s : Fin 1 → ℕ) (r : Fin 39 → ℕ) :
      (s, r) ∈ SA ×ˢ SR ↔
        s 0 ∈ q.divisors ∧ Squarefree (∏ j, r j) ∧ ∀ j, r j ∈ q.divisors := by
    simp only [SA, SR, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_filter,
      Fin.forall_fin_one, and_left_comm, and_comm]
  calc
    _ = ∑ sr ∈ SA ×ˢ SR, f sr.1 sr.2 := by
      refine Finset.sum_bij (fun σ _ => (rootA σ, rootR σ)) ?_ ?_ ?_ ?_
      · intro σ _
        exact (hmem _ _).mpr (auxiliary_root_valid P hP σ)
      · intro σ _ τ _ hστ
        exact auxiliary_root_injective P hP hστ
      · rintro ⟨s, r⟩ hsr
        obtain ⟨σ, hσ, _⟩ :=
          (auxiliary_root_configuration P hP s r).mp ((hmem s r).mp hsr)
        exact ⟨σ, Finset.mem_univ _, Prod.ext hσ.1 hσ.2⟩
      · intro σ _
        rfl
    _ = _ := Finset.sum_product SA SR (fun sr => f sr.1 sr.2)

theorem totient_eq_primeFactors_prod (n : ℕ) (hn : Squarefree n) :
    (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
  have hnat : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    apply mul_right_cancel₀ hn.ne_zero
    simpa only [Nat.prod_primeFactors_of_squarefree hn, mul_comm] using
      Nat.totient_mul_prod_primeFactors n
  rw [hnat, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
    (Nat.prime_of_mem_primeFactors hp).ne_zero), Nat.cast_one]

theorem selberg_scalar_pointwise_expansion (r t : ℕ) (hr : Squarefree r) :
    (∑ d ∈ r.divisors,
      if d ∣ t then (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) else 0) /
        (r.totient : ℝ) =
      ∏ p ∈ r.primeFactors,
        (1 - (p : ℝ) * (if p ∣ t then 1 else 0)) / ((p : ℝ) - 1) := by
  classical
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d ∣ t then (d : ℝ) else 0, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · simp [f]
    · intro m n hmn
      change (if m * n ∣ t then ((m * n : ℕ) : ℝ) else 0) =
        (if m ∣ t then (m : ℝ) else 0) * (if n ∣ t then (n : ℝ) else 0)
      have hdiv : m * n ∣ t ↔ m ∣ t ∧ n ∣ t :=
        ⟨fun h => ⟨dvd_trans (dvd_mul_right m n) h,
          dvd_trans (dvd_mul_left n m) h⟩,
          fun h => hmn.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases hm : m ∣ t <;> by_cases hn : n ∣ t <;>
        simp [hdiv, hm, hn, Nat.cast_mul]
  rw [Finset.prod_div_distrib, totient_eq_primeFactors_prod r hr]
  congr 1
  calc
    (∑ d ∈ r.divisors,
        if d ∣ t then (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) else 0) =
        ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) * f d := by
      simp [f, mul_ite]
    _ = ∏ p ∈ r.primeFactors, (1 - f p) :=
      (ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
        f hf hr.ne_zero).symm
    _ = ∏ p ∈ r.primeFactors, (1 - (p : ℝ) * (if p ∣ t then 1 else 0)) := by
      simp [f, mul_ite]

theorem selberg_pointwise_expansion
    {ι : Type*} [Fintype ι] [DecidableEq ι] (y : (ι → ℕ) →₀ ℝ) (t : ι → ℕ)
    (hy : ∀ r ∈ y.support, Squarefree (∏ j, r j)) :
    let D := y.support.biUnion
      (fun r => Fintype.piFinset (fun j => (r j).divisors))
    (∑ d ∈ D, if ∀ j, d j ∣ t j then selbergCoefficient y d else 0) =
      ∑ r ∈ y.support, y r * ∏ j, ∏ p ∈ (r j).primeFactors,
        (1 - (p : ℝ) * (if p ∣ t j then 1 else 0)) / ((p : ℝ) - 1) := by
  classical
  intro D
  have hmuProd (d : ι → ℕ) (hd : Squarefree (∏ j, d j)) :
      (ArithmeticFunction.moebius (∏ j, d j) : ℝ) =
        ∏ j, (ArithmeticFunction.moebius (d j) : ℝ) := by
    exact_mod_cast ArithmeticFunction.IsMultiplicative.map_prod d
      ArithmeticFunction.isMultiplicative_moebius Finset.univ
      (fun i _ j _ hij => coprime_of_squarefree_fintype_prod d hd hij)
  have hbox (r : ι → ℕ) (hr : Squarefree (∏ j, r j)) :
      (∑ d ∈ Fintype.piFinset (fun j => (r j).divisors),
        if ∀ j, d j ∣ t j then
          (ArithmeticFunction.moebius (∏ j, d j) : ℝ) * ∏ j, (d j : ℝ) else 0) /
          (∏ j, ((r j).totient : ℝ)) =
        ∏ j, ∏ p ∈ (r j).primeFactors,
          (1 - (p : ℝ) * (if p ∣ t j then 1 else 0)) / ((p : ℝ) - 1) := by
    calc
      _ = (∏ j, ∑ d ∈ (r j).divisors,
          if d ∣ t j then (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) else 0) /
            (∏ j, ((r j).totient : ℝ)) := by
        congr 1
        calc
          _ = ∑ d ∈ Fintype.piFinset (fun j => (r j).divisors),
              ∏ j, if d j ∣ t j then
                (ArithmeticFunction.moebius (d j) : ℝ) * (d j : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro d hd
            have hdr : ∀ j, d j ∣ r j := fun j =>
              Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hd j)
            rw [hmuProd d (hr.squarefree_of_dvd (Finset.prod_dvd_prod_of_dvd d r
              (fun j _ => hdr j))), Fintype.prod_ite_zero, Finset.prod_mul_distrib]
          _ = _ := (Finset.prod_univ_sum (fun j => (r j).divisors)
            (fun j d => if d ∣ t j then
              (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) else 0)).symm
      _ = ∏ j, (∑ d ∈ (r j).divisors,
          if d ∣ t j then (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) else 0) /
            ((r j).totient : ℝ) := by rw [Finset.prod_div_distrib]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        exact selberg_scalar_pointwise_expansion (r j) (t j)
          (hr.squarefree_of_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ j)))
  calc
    _ = ∑ d ∈ D, ∑ r ∈ y.support,
        (if (∀ j, d j ∣ t j) ∧ (∀ j, d j ∣ r j) then
          (ArithmeticFunction.moebius (∏ j, d j) : ℝ) * ∏ j, (d j : ℝ) else 0) *
            (y r / (∏ j, ((r j).totient : ℝ))) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [selbergCoefficient, Finsupp.sum]
      by_cases hdt : ∀ j, d j ∣ t j
      · simp [hdt, Finset.mul_sum, mul_ite, ite_mul]
      · simp [hdt]
    _ = ∑ r ∈ y.support, ∑ d ∈ D,
        (if (∀ j, d j ∣ t j) ∧ (∀ j, d j ∣ r j) then
          (ArithmeticFunction.moebius (∏ j, d j) : ℝ) * ∏ j, (d j : ℝ) else 0) *
            (y r / (∏ j, ((r j).totient : ℝ))) := Finset.sum_comm
    _ = ∑ r ∈ y.support, y r *
        ((∑ d ∈ Fintype.piFinset (fun j => (r j).divisors),
          if ∀ j, d j ∣ t j then
            (ArithmeticFunction.moebius (∏ j, d j) : ℝ) * ∏ j, (d j : ℝ) else 0) /
              (∏ j, ((r j).totient : ℝ))) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_mul]
      have hset : D.filter (fun d => ∀ j, d j ∣ r j) =
          Fintype.piFinset (fun j => (r j).divisors) := by
        ext d
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
        constructor
        · rintro ⟨_, hdr⟩ j
          exact ⟨hdr j, ((hy r hr).squarefree_of_dvd
            (Finset.dvd_prod_of_mem r (Finset.mem_univ j))).ne_zero⟩
        · intro hdr
          refine ⟨Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩, fun j => (hdr j).1⟩
          exact Fintype.mem_piFinset.mpr fun j => Nat.mem_divisors.mpr (hdr j)
      have hrestrict :
          (∑ d ∈ D, if (∀ j, d j ∣ t j) ∧ (∀ j, d j ∣ r j) then
            (ArithmeticFunction.moebius (∏ j, d j) : ℝ) * ∏ j, (d j : ℝ) else 0) =
          ∑ d ∈ Fintype.piFinset (fun j => (r j).divisors),
            if ∀ j, d j ∣ t j then
              (ArithmeticFunction.moebius (∏ j, d j) : ℝ) * ∏ j, (d j : ℝ) else 0 := by
        rw [← hset, Finset.sum_filter]
        simp only [← ite_and, and_comm]
      rw [hrestrict]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hbox r (hy r hr)]

theorem auxiliary_prime_selection_product (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : P → Bool) (f : ℕ → ℝ) :
    (∏ r ∈ (∏ p : P, if b p then (p : ℕ) else 1).primeFactors, f r) =
      ∏ p : P, if b p then f (p : ℕ) else 1 := by
  classical
  let n : ℕ := ∏ p : P, if b p then (p : ℕ) else 1
  have hn := Nat.mem_divisors.mp (auxiliary_prime_selection_mem P hP b)
  have hfilter := Nat.primeFactors_filter_dvd_of_dvd
    (squarefree_prime_prod P hP).ne_zero hn.1
  rw [Nat.primeFactors_prod hP] at hfilter
  change (∏ r ∈ n.primeFactors, f r) = _
  calc
    _ = ∏ r ∈ P, if r ∣ n then f r else 1 := by
      rw [← hfilter, Finset.prod_filter]
    _ = ∏ p : P, if b p then f (p : ℕ) else 1 := by
      rw [← Finset.prod_coe_sort P (fun r : ℕ => if r ∣ n then f r else 1)]
      apply Finset.prod_congr rfl
      intro p _
      change (if (p : ℕ) ∣ (∏ a : P, if b a then (a : ℕ) else 1)
        then f (p : ℕ) else 1) = _
      simp only [auxiliary_prime_selection_dvd_iff P hP b p]

theorem auxiliary_root_totient (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (i : Fin 40) (σ : P → Bool × Option (Fin 39)) :
    let rootA : Fin 1 → ℕ := fun _ => ∏ p : P, if (σ p).1 then (p : ℕ) else 1
    let rootR : Fin 39 → ℕ :=
      fun j => ∏ p : P, if (σ p).2 = some j then (p : ℕ) else 1
    ((rootA 0).totient : ℝ) * (∏ j, ((rootR j).totient : ℝ)) =
      ∏ p : P, ((p : ℝ) - 1) ^ (auxiliaryPrimeState i (σ p)).card := by
  classical
  dsimp only
  have hphi (b : P → Bool) :
      ((∏ p : P, if b p then (p : ℕ) else 1).totient : ℝ) =
        ∏ p : P, if b p then (p : ℝ) - 1 else 1 := by
    have hn := (squarefree_prime_prod P hP).squarefree_of_dvd
      (Nat.mem_divisors.mp (auxiliary_prime_selection_mem P hP b)).1
    rw [totient_eq_primeFactors_prod _ hn]
    exact auxiliary_prime_selection_product P hP b (fun p => (p : ℝ) - 1)
  have hR (j : Fin 39) :
      ((∏ p : P, if (σ p).2 = some j then (p : ℕ) else 1).totient : ℝ) =
        ∏ p : P, if (σ p).2 = some j then (p : ℝ) - 1 else 1 := by
    simpa only [decide_eq_true_eq] using hphi (fun p => decide ((σ p).2 = some j))
  rw [hphi (fun p => (σ p).1)]
  simp_rw [hR]
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rcases σ p with ⟨b, o⟩
  cases b <;> cases o <;> simp [auxiliaryPrimeState, pow_two]

theorem auxiliary_independent_tensor (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (i : Fin 40)
    (amplitude : (P → Bool × Option (Fin 39)) → ℝ) :
    let rootA : (P → Bool × Option (Fin 39)) → (Fin 1 → ℕ) :=
      fun σ _ => ∏ p : P, if (σ p).1 then (p : ℕ) else 1
    let rootR : (P → Bool × Option (Fin 39)) → (Fin 39 → ℕ) :=
      fun σ j => ∏ p : P, if (σ p).2 = some j then (p : ℕ) else 1
    (∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
      amplitude σ * amplitude τ *
        ∏ p : P, auxiliaryIndependentGram (p : ℕ) i (σ p) (τ p)) =
      ∑ σ : P → Bool × Option (Fin 39),
        amplitude σ ^ 2 /
          (((rootA σ 0).totient : ℝ) * ∏ j, ((rootR σ j).totient : ℝ)) := by
  classical
  intro rootA rootR
  let Φ (σ : P → Bool × Option (Fin 39)) : ℝ :=
    ((rootA σ 0).totient : ℝ) * ∏ j, ((rootR σ j).totient : ℝ)
  have hprod (σ τ : P → Bool × Option (Fin 39)) :
      (∏ p : P, auxiliaryIndependentGram (p : ℕ) i (σ p) (τ p)) =
        if σ = τ then 1 / Φ σ else 0 := by
    have hlocal (p : P) := auxiliaryIndependentGram_eq (p : ℕ) i (σ p) (τ p)
      (hP p.val p.property) (auxiliaryPrimeState_injective i)
    simp only [hlocal, Fintype.prod_ite_zero, ← funext_iff]
    congr 1
    rw [show Φ σ = ∏ p : P, ((p : ℝ) - 1) ^ (auxiliaryPrimeState i (σ p)).card from
      auxiliary_root_totient P hP i σ]
    simp only [one_div, Finset.prod_inv_distrib]
  simp_rw [hprod, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Φ, pow_two, div_eq_mul_inv, one_mul]

theorem auxiliary_independent_harmonic (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (i : Fin 40)
    (u : (Fin 1 → ℕ) →₀ ℝ) (z : (Fin 39 → ℕ) →₀ ℝ)
    (hu : ∀ s ∈ u.support, s 0 ∈ (∏ p ∈ P, p).divisors)
    (hz : ∀ r ∈ z.support, Squarefree (∏ j, r j) ∧
      ∀ j, r j ∈ (∏ p ∈ P, p).divisors) :
    let rootA : (P → Bool × Option (Fin 39)) → (Fin 1 → ℕ) :=
      fun σ _ => ∏ p : P, if (σ p).1 then (p : ℕ) else 1
    let rootR : (P → Bool × Option (Fin 39)) → (Fin 39 → ℕ) :=
      fun σ j => ∏ p : P, if (σ p).2 = some j then (p : ℕ) else 1
    (∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
      (u (rootA σ) * z (rootR σ)) * (u (rootA τ) * z (rootR τ)) *
        ∏ p : P, auxiliaryIndependentGram (p : ℕ) i (σ p) (τ p)) =
      u.sum (fun s us => us ^ 2 / ((s 0).totient : ℝ)) *
        z.sum (fun r zr => zr ^ 2 / (∏ j, ((r j).totient : ℝ))) := by
  classical
  intro rootA rootR
  let q : ℕ := ∏ p ∈ P, p
  let SA := Fintype.piFinset (fun _ : Fin 1 => q.divisors)
  let SR := (Fintype.piFinset (fun _ : Fin 39 => q.divisors)).filter
    (fun r => Squarefree (∏ j, r j))
  have hSA : u.support ⊆ SA := by
    intro s hs
    simpa only [SA, Fintype.mem_piFinset, Fin.forall_fin_one] using hu s hs
  have hSR : z.support ⊆ SR := by
    intro r hr
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (hz r hr).2, (hz r hr).1⟩
  have huSum :
      (∑ s ∈ SA, u s ^ 2 / ((s 0).totient : ℝ)) =
        u.sum (fun s us => us ^ 2 / ((s 0).totient : ℝ)) :=
    (Finsupp.sum_of_support_subset u hSA
      (fun s us => us ^ 2 / ((s 0).totient : ℝ)) (fun _ _ => by simp)).symm
  have hzSum :
      (∑ r ∈ SR, z r ^ 2 / (∏ j, ((r j).totient : ℝ))) =
        z.sum (fun r zr => zr ^ 2 / (∏ j, ((r j).totient : ℝ))) :=
    (Finsupp.sum_of_support_subset z hSR
      (fun r zr => zr ^ 2 / (∏ j, ((r j).totient : ℝ))) (fun _ _ => by simp)).symm
  rw [auxiliary_independent_tensor P hP i]
  calc
    _ = ∑ s ∈ SA, ∑ r ∈ SR,
        (u s * z r) ^ 2 /
          (((s 0).totient : ℝ) * ∏ j, ((r j).totient : ℝ)) :=
      auxiliary_root_sum P hP (fun s r =>
        (u s * z r) ^ 2 / (((s 0).totient : ℝ) * ∏ j, ((r j).totient : ℝ)))
    _ = (∑ s ∈ SA, u s ^ 2 / ((s 0).totient : ℝ)) *
        (∑ r ∈ SR, z r ^ 2 / (∏ j, ((r j).totient : ℝ))) := by
      simp only [mul_pow, div_mul_div_comm, Finset.sum_mul_sum]
    _ = _ := by rw [huSum, hzSum]

theorem sum_range_eq_sum_zmod (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    (∑ n ∈ Finset.range q, f (n : ZMod q)) = ∑ n : ZMod q, f n := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    rw [← Fin.sum_univ_eq_sum_range]
    change (∑ n : ZMod (q + 1), f (n.val : ZMod (q + 1))) = _
    simp only [ZMod.natCast_zmod_val]

theorem prime_product_average (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (f : ∀ p : P, ZMod (p : ℕ) → ℝ) :
    let q : ℕ := ∏ p ∈ P, p
    (1 / (q : ℝ)) * ∑ n ∈ Finset.range q, ∏ p : P, f p (n : ZMod (p : ℕ)) =
      ∏ p : P, (1 / ((p : ℕ) : ℝ)) *
        ∑ n ∈ Finset.range (p : ℕ), f p (n : ZMod (p : ℕ)) := by
  classical
  dsimp only
  let q : ℕ := ∏ p : P, (p : ℕ)
  have hq_eq : q = ∏ p ∈ P, p := by
    dsimp only [q]
    exact Finset.prod_coe_sort P (fun p : ℕ => p)
  rw [← hq_eq]
  have hp_pos (p : P) : 0 < (p : ℕ) := (hP p p.property).pos
  have hq : 0 < q := by
    dsimp only [q]
    exact Finset.prod_pos (fun p _ => hp_pos p)
  let : NeZero q := ⟨ne_of_gt hq⟩
  let : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨ne_of_gt (hp_pos p)⟩
  have hc : Pairwise (fun p r : P => Nat.Coprime (p : ℕ) (r : ℕ)) := by
    intro p r hpr
    apply (Nat.coprime_primes (hP p p.property) (hP r r.property)).mpr
    exact fun h => hpr (Subtype.ext h)
  let E : ZMod q ≃+* (∀ p : P, ZMod (p : ℕ)) :=
    ZMod.prodEquivPi (fun p : P => (p : ℕ)) hc
  have hE (n : ℕ) (p : P) : E (n : ZMod q) p = (n : ZMod (p : ℕ)) := by
    dsimp only [E]
    rw [ZMod.prodEquivPi_apply]
    exact map_natCast _ n
  have hsum : (∑ n ∈ Finset.range q, ∏ p : P, f p (n : ZMod (p : ℕ))) =
      ∏ p : P, ∑ n : ZMod (p : ℕ), f p n := by
    calc
      _ = ∑ n ∈ Finset.range q, ∏ p : P, f p (E (n : ZMod q) p) := by
        simp only [hE]
      _ = ∑ n : ZMod q, ∏ p : P, f p (E n p) :=
        sum_range_eq_sum_zmod q (fun n : ZMod q => ∏ p : P, f p (E n p))
      _ = ∑ n : ∀ p : P, ZMod (p : ℕ), ∏ p : P, f p (n p) :=
        E.toEquiv.sum_comp (fun n : ∀ p : P, ZMod (p : ℕ) => ∏ p : P, f p (n p))
      _ = ∏ p : P, ∑ n : ZMod (p : ℕ), f p n := (Fintype.prod_sum f).symm
  rw [hsum]
  simp_rw [sum_range_eq_sum_zmod]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [q, one_div, Finset.prod_inv_distrib, Nat.cast_prod]

theorem auxiliary_categorical_product_average (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (h : Fin 40 → ℕ) (i : Fin 40)
    (σ τ : P → Bool × Option (Fin 39)) :
    let q : ℕ := ∏ p ∈ P, p
    (1 / (q : ℝ)) * ∑ n ∈ Finset.range q, ∏ p : P,
      (∏ j ∈ auxiliaryPrimeState i (σ p), selbergPrimePsi (p : ℕ) h j n) *
        (∏ j ∈ auxiliaryPrimeState i (τ p), selbergPrimePsi (p : ℕ) h j n) =
      ∏ p : P, auxiliaryCategoricalGram (p : ℕ) h i (σ p) (τ p) := by
  classical
  let f : ∀ p : P, ZMod (p : ℕ) → ℝ := fun p t =>
    (∏ j ∈ auxiliaryPrimeState i (σ p), selbergPrimePsi (p : ℕ) h j t.val) *
      (∏ j ∈ auxiliaryPrimeState i (τ p), selbergPrimePsi (p : ℕ) h j t.val)
  have hpsi (p : P) (n : ℕ) (j : Fin 40) :
      selbergPrimePsi (p : ℕ) h j (n : ZMod (p : ℕ)).val =
        selbergPrimePsi (p : ℕ) h j n := by
    simp only [selbergPrimePsi, ZMod.val_natCast, Nat.dvd_iff_mod_eq_zero,
      Nat.add_mod, Nat.mod_mod]
  simpa only [f, hpsi, auxiliaryCategoricalGram] using prime_product_average P hP f

theorem auxiliary_affine_bijective (q W : ℕ)
    (hcop : Nat.Coprime q W) (b : ℕ) :
    Function.Bijective (fun t : ZMod q => (b : ZMod q) + (W : ZMod q) * t) :=
  ((ZMod.unitOfCoprime W hcop.symm).mulLeft.trans
    (Equiv.addLeft (b : ZMod q))).bijective

theorem auxiliary_affine_period_average (q W : ℕ) (hq : 0 < q)
    (hcop : Nat.Coprime q W) (V : ℕ → ℝ) (hV : Function.Periodic V q) (b : ℕ) :
    (1 / (q : ℝ)) * ∑ n ∈ Finset.range q, (V (b + W * n)) ^ 2 =
      (1 / (q : ℝ)) * ∑ n ∈ Finset.range q, (V n) ^ 2 := by
  classical
  let : NeZero q := ⟨ne_of_gt hq⟩
  have hs := (auxiliary_affine_bijective q W hcop b).sum_comp
    (fun t : ZMod q => (V t.val) ^ 2)
  rw [← sum_range_eq_sum_zmod q, ← sum_range_eq_sum_zmod q] at hs
  apply congrArg (fun s : ℝ => (1 / (q : ℝ)) * s)
  simpa only [← Nat.cast_add, ← Nat.cast_mul, ZMod.val_natCast,
    hV.map_mod_nat] using hs

theorem auxiliaryPrimeState_prod {M : Type*} [CommMonoid M]
    (i : Fin 40) (b : Bool) (o : Option (Fin 39)) (f : Fin 40 → M) :
    (if b then f i else 1) *
        (∏ j : Fin 39, if o = some j then f (i.succAbove j) else 1) =
      ∏ j ∈ auxiliaryPrimeState i (b, o), f j := by
  classical
  cases b <;> cases o <;> simp [auxiliaryPrimeState, Finset.prod_ite_eq]

open Classical in
theorem auxiliary_pointwise_expansion
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h : Fin 40 → ℕ) (i : Fin 40)
    (u : (Fin 1 → ℕ) →₀ ℝ) (z : (Fin 39 → ℕ) →₀ ℝ)
    (hu : ∀ s ∈ u.support, s 0 ∈ (∏ p ∈ P, p).divisors)
    (hz : ∀ r ∈ z.support,
      Squarefree (∏ j, r j) ∧ ∀ j, r j ∈ (∏ p ∈ P, p).divisors) :
    let rootA : (P → Bool × Option (Fin 39)) → (Fin 1 → ℕ) :=
      fun σ _ => ∏ p : P, if (σ p).1 then (p : ℕ) else 1
    let rootR : (P → Bool × Option (Fin 39)) → (Fin 39 → ℕ) :=
      fun σ j => ∏ p : P, if (σ p).2 = some j then (p : ℕ) else 1
    let Du := u.support.biUnion
      (fun s => Fintype.piFinset (fun j => (s j).divisors))
    let Dz := z.support.biUnion
      (fun r => Fintype.piFinset (fun j => (r j).divisors))
    let L : ℕ → ℝ := fun t =>
      ∑ e ∈ Du, if e 0 ∣ t then selbergCoefficient u e else 0
    let C : ℕ → ℝ := fun n =>
      ∑ d ∈ Dz, if ∀ j, d j ∣ n + h (i.succAbove j) then
        selbergCoefficient z d else 0
    let V : ℕ → ℝ := fun n => L (n + h i) * C n
    let amplitude : (P → Bool × Option (Fin 39)) → ℝ :=
      fun σ => u (rootA σ) * z (rootR σ)
    ∀ n : ℕ,
      V n = ∑ σ : P → Bool × Option (Fin 39),
        amplitude σ * ∏ p : P, ∏ j ∈ auxiliaryPrimeState i (σ p),
          selbergPrimePsi (p : ℕ) h j n := by
  intro rootA rootR Du Dz L C V amplitude n
  let q : ℕ := ∏ p ∈ P, p
  let SA := Fintype.piFinset (fun _ : Fin 1 => q.divisors)
  let SR := (Fintype.piFinset (fun _ : Fin 39 => q.divisors)).filter
    (fun r => Squarefree (∏ j, r j))
  let FA (s : Fin 1 → ℕ) : ℝ :=
    u s * ∏ p ∈ (s 0).primeFactors, selbergPrimePsi p h i n
  let FR (r : Fin 39 → ℕ) : ℝ :=
    z r * ∏ j, ∏ p ∈ (r j).primeFactors, selbergPrimePsi p h (i.succAbove j) n
  have huSq : ∀ s ∈ u.support, Squarefree (∏ j, s j) := by
    intro s hs
    simpa only [Fin.prod_univ_one] using
      (squarefree_prime_prod P hP).squarefree_of_dvd
        (Nat.mem_divisors.mp (hu s hs)).1
  have hL : L (n + h i) = ∑ s ∈ u.support, FA s := by
    simpa only [L, Du, FA, Fin.forall_fin_one, Fin.prod_univ_one, selbergPrimePsi] using
      selberg_pointwise_expansion u (fun _ => n + h i) huSq
  have hC : C n = ∑ r ∈ z.support, FR r := by
    have he := selberg_pointwise_expansion z (fun j => n + h (i.succAbove j))
      (fun r hr => (hz r hr).1)
    refine Eq.trans ?_ he
    apply Finset.sum_congr rfl
    intro d _
    by_cases hdt : ∀ j : Fin 39, d j ∣ n + h (i.succAbove j) <;> simp [hdt]
  have huSA : u.support ⊆ SA := by
    intro s hs
    simpa only [SA, Fintype.mem_piFinset, Fin.forall_fin_one] using hu s hs
  have hzSR : z.support ⊆ SR := by
    intro r hr
    exact Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (hz r hr).2, (hz r hr).1⟩
  have hsumA : (∑ s ∈ u.support, FA s) = ∑ s ∈ SA, FA s := by
    apply Finset.sum_subset huSA
    intro s _ hs
    simp only [FA, Finsupp.notMem_support_iff.mp hs, zero_mul]
  have hsumR : (∑ r ∈ z.support, FR r) = ∑ r ∈ SR, FR r := by
    apply Finset.sum_subset hzSR
    intro r _ hr
    simp only [FR, Finsupp.notMem_support_iff.mp hr, zero_mul]
  have hAprod (σ : P → Bool × Option (Fin 39)) :
      (∏ p ∈ (rootA σ 0).primeFactors, selbergPrimePsi p h i n) =
        ∏ p : P, if (σ p).1 then selbergPrimePsi (p : ℕ) h i n else 1 :=
    auxiliary_prime_selection_product P hP (fun p => (σ p).1)
      (fun p => selbergPrimePsi p h i n)
  have hRprod (σ : P → Bool × Option (Fin 39)) :
      (∏ j : Fin 39, ∏ p ∈ (rootR σ j).primeFactors,
        selbergPrimePsi p h (i.succAbove j) n) =
        ∏ p : P, ∏ j : Fin 39,
          if (σ p).2 = some j then selbergPrimePsi (p : ℕ) h (i.succAbove j) n
          else 1 := by
    calc
      _ = ∏ j : Fin 39, ∏ p : P,
          if (σ p).2 = some j then selbergPrimePsi (p : ℕ) h (i.succAbove j) n
          else 1 := by
        apply Finset.prod_congr rfl
        intro j _
        simpa only [decide_eq_true_eq] using
          auxiliary_prime_selection_product P hP
            (fun p => decide ((σ p).2 = some j))
            (fun p => selbergPrimePsi p h (i.succAbove j) n)
      _ = _ := Finset.prod_comm
  have hconfigured (σ : P → Bool × Option (Fin 39)) :
      FA (rootA σ) * FR (rootR σ) =
        amplitude σ * ∏ p : P, ∏ j ∈ auxiliaryPrimeState i (σ p),
          selbergPrimePsi (p : ℕ) h j n := by
    dsimp only [FA, FR, amplitude]
    rw [hAprod, hRprod]
    calc
      _ = (u (rootA σ) * z (rootR σ)) * ∏ p : P,
          (if (σ p).1 then selbergPrimePsi (p : ℕ) h i n else 1) *
            (∏ j : Fin 39, if (σ p).2 = some j then
              selbergPrimePsi (p : ℕ) h (i.succAbove j) n else 1) := by
        rw [Finset.prod_mul_distrib]
        ring
      _ = _ := by
        congr 1
        apply Finset.prod_congr rfl
        intro p _
        exact auxiliaryPrimeState_prod i (σ p).1 (σ p).2
          (fun j => selbergPrimePsi (p : ℕ) h j n)
  calc
    V n = (∑ s ∈ u.support, FA s) * (∑ r ∈ z.support, FR r) := by
      change L (n + h i) * C n = _
      rw [hL, hC]
    _ = (∑ s ∈ SA, FA s) * (∑ r ∈ SR, FR r) := by rw [hsumA, hsumR]
    _ = ∑ s ∈ SA, ∑ r ∈ SR, FA s * FR r := by rw [Finset.sum_mul_sum]
    _ = ∑ σ : P → Bool × Option (Fin 39), FA (rootA σ) * FR (rootR σ) :=
      (auxiliary_root_sum P hP (fun s r => FA s * FR r)).symm
    _ = _ := Finset.sum_congr rfl fun σ _ => hconfigured σ

theorem selberg_sum_periodic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (y : (ι → ℕ) →₀ ℝ) (h : ι → ℕ)
    (hy : ∀ r ∈ y.support, ∀ j, r j ∣ q) :
    let D := y.support.biUnion
      (fun r => Fintype.piFinset (fun j => (r j).divisors))
    Function.Periodic
      (fun n => ∑ d ∈ D, if ∀ j, d j ∣ n + h j then selbergCoefficient y d else 0) q := by
  classical
  intro D n
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨r, hr, hdr⟩ := Finset.mem_biUnion.mp hd
  have hdq (j : ι) : d j ∣ q :=
    (Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hdr j)).trans (hy r hr j)
  have hiff : (∀ j, d j ∣ n + q + h j) ↔ (∀ j, d j ∣ n + h j) := by
    exact forall_congr' fun j => by
      rw [Nat.add_right_comm]
      exact (Nat.dvd_add_iff_left (hdq j)).symm
  simp only [hiff]

theorem auxiliary_categorical_tensor (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (h : Fin 40 → ℕ) (i : Fin 40)
    (amplitude : (P → Bool × Option (Fin 39)) → ℝ) (V : ℕ → ℝ)
    (hexp : ∀ n, V n = ∑ σ : P → Bool × Option (Fin 39),
      amplitude σ * ∏ p : P, ∏ j ∈ auxiliaryPrimeState i (σ p),
        selbergPrimePsi (p : ℕ) h j n) :
    let q : ℕ := ∏ p ∈ P, p
    (1 / (q : ℝ)) * ∑ n ∈ Finset.range q, V n ^ 2 =
      ∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
        amplitude σ * amplitude τ *
          ∏ p : P, auxiliaryCategoricalGram (p : ℕ) h i (σ p) (τ p) := by
  classical
  intro q
  have hpoint (n : ℕ) :
      V n ^ 2 = ∑ σ : P → Bool × Option (Fin 39),
        ∑ τ : P → Bool × Option (Fin 39), amplitude σ * amplitude τ *
          ∏ p : P,
            (∏ j ∈ auxiliaryPrimeState i (σ p), selbergPrimePsi (p : ℕ) h j n) *
              (∏ j ∈ auxiliaryPrimeState i (τ p), selbergPrimePsi (p : ℕ) h j n) := by
    simp only [hexp n, pow_two, Finset.sum_mul_sum, Finset.prod_mul_distrib,
      mul_assoc, mul_left_comm]
  simp_rw [hpoint]
  calc
    _ = ∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
        amplitude σ * amplitude τ * ((1 / (q : ℝ)) *
          ∑ n ∈ Finset.range q, ∏ p : P,
            (∏ j ∈ auxiliaryPrimeState i (σ p), selbergPrimePsi (p : ℕ) h j n) *
              (∏ j ∈ auxiliaryPrimeState i (τ p), selbergPrimePsi (p : ℕ) h j n)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      simp only [q, auxiliary_categorical_product_average P hP h i]

open Classical in
theorem selberg40_auxiliary_exact_period_bridge
    {𝓗 : Finset ℕ} {h𝓗_card : 𝓗.card = 40}
    (i : Fin 40) (x κ : ℝ) (hx : 1 < x) (hκ : 0 < κ) :
    let ρ : ℝ := 2624989 / 10000000
    let h : Fin 40 → ℕ :=
      𝓗.orderEmbOfFin h𝓗_card
    let W := presievingModulus 𝓗 x
    let R := x ^ ρ
    let P := fragmentPrimes W R κ
    let q : ℕ := ∏ p ∈ P, p
    let rootA : (P → Bool × Option (Fin 39)) → (Fin 1 → ℕ) :=
      fun σ _ => ∏ p : P, if (σ p).1 then (p : ℕ) else 1
    let rootR : (P → Bool × Option (Fin 39)) → (Fin 39 → ℕ) :=
      fun σ j => ∏ p : P, if (σ p).2 = some j then (p : ℕ) else 1
    ∀ (u : (Fin 1 → ℕ) →₀ ℝ) (z : (Fin 39 → ℕ) →₀ ℝ),
      (∀ s ∈ u.support, s 0 ∈ q.divisors) →
      (∀ r ∈ z.support, Squarefree (∏ j, r j) ∧ ∀ j, r j ∈ q.divisors) →
      let Du := u.support.biUnion
        (fun s => Fintype.piFinset (fun j => (s j).divisors))
      let Dz := z.support.biUnion
        (fun r => Fintype.piFinset (fun j => (r j).divisors))
      let L : ℕ → ℝ := fun t =>
        ∑ e ∈ Du, if e 0 ∣ t then selbergCoefficient u e else 0
      let C : ℕ → ℝ := fun n =>
        ∑ d ∈ Dz, if ∀ j, d j ∣ n + h (i.succAbove j) then
          selbergCoefficient z d else 0
      let V : ℕ → ℝ := fun n => L (n + h i) * C n
      let amplitude : (P → Bool × Option (Fin 39)) → ℝ :=
        fun σ => u (rootA σ) * z (rootR σ)
      let mean : ℝ := (1 / (q : ℝ)) * ∑ n ∈ Finset.range q, V n ^ 2
      let tensorK : ℝ := ∑ σ : P → Bool × Option (Fin 39),
        ∑ τ : P → Bool × Option (Fin 39),
          amplitude σ * amplitude τ *
            ∏ p : P, auxiliaryCategoricalGram (p : ℕ) h i (σ p) (τ p)
      let tensorD : ℝ := ∑ σ : P → Bool × Option (Fin 39),
        ∑ τ : P → Bool × Option (Fin 39),
          amplitude σ * amplitude τ *
            ∏ p : P, auxiliaryIndependentGram (p : ℕ) i (σ p) (τ p)
      let harmonic : ℝ :=
        u.sum (fun s us => us ^ 2 / ((s 0).totient : ℝ)) *
          z.sum (fun r zr => zr ^ 2 / (∏ j, ((r j).totient : ℝ)))
      0 < q ∧ Nat.Coprime q W ∧
        (∀ (s : Fin 1 → ℕ) (r : Fin 39 → ℕ),
          (s 0 ∈ q.divisors ∧ Squarefree (∏ j, r j) ∧
            ∀ j, r j ∈ q.divisors) ↔
          ∃! σ : P → Bool × Option (Fin 39), rootA σ = s ∧ rootR σ = r) ∧
        (∀ n : ℕ,
          V n = ∑ σ : P → Bool × Option (Fin 39),
            amplitude σ * ∏ p : P, ∏ j ∈ auxiliaryPrimeState i (σ p),
              selbergPrimePsi (p : ℕ) h j n) ∧
        mean = tensorK ∧ tensorD = harmonic ∧
        (∀ n : ℕ, L (n + q) = L n) ∧
        (∀ n : ℕ, C (n + q) = C n) ∧
        (∀ b : ℕ,
          Function.Bijective (fun t : ZMod q => (b : ZMod q) + (W : ZMod q) * t)) ∧
        (∀ b : ℕ,
          (1 / (q : ℝ)) * (∑ n ∈ Finset.range q, V (b + W * n) ^ 2) = mean) := by
  refine (fun (_ : 1 < x) (_ : 0 < κ) => ?_) hx hκ
  classical
  intro ρ h W R P q rootA rootR u z hu hz Du Dz L C V amplitude mean tensorK tensorD harmonic
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime :=
    Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hpW (p : ℕ) (hp : p ∈ P) : ¬ p ∣ W := (Finset.mem_filter.mp hp).2
  have hq : 0 < q := Finset.prod_pos fun p hp => (hP p hp).pos
  have hcop : Nat.Coprime q W :=
    Nat.Coprime.prod_left fun p hp => (hP p hp).coprime_iff_not_dvd.mpr (hpW p hp)
  have hexp : ∀ n : ℕ,
      V n = ∑ σ : P → Bool × Option (Fin 39),
        amplitude σ * ∏ p : P, ∏ j ∈ auxiliaryPrimeState i (σ p),
          selbergPrimePsi (p : ℕ) h j n :=
    auxiliary_pointwise_expansion P hP h i u z hu hz
  have huq : ∀ s ∈ u.support, ∀ j : Fin 1, s j ∣ q := by
    intro s hs j
    have hj : j = 0 := Subsingleton.elim _ _
    simpa only [hj] using (Nat.mem_divisors.mp (hu s hs)).1
  have hzq : ∀ r ∈ z.support, ∀ j : Fin 39, r j ∣ q :=
    fun r hr j => (Nat.mem_divisors.mp ((hz r hr).2 j)).1
  have hL : Function.Periodic L q := by
    simpa only [L, Du, Nat.add_zero, Fin.forall_fin_one] using
      selberg_sum_periodic q u (fun _ : Fin 1 => 0) huq
  have hC : Function.Periodic C q := by
    have hperiod := selberg_sum_periodic q z (fun j => h (i.succAbove j)) hzq
    intro n
    refine Eq.trans ?_ (Eq.trans (hperiod n) ?_)
    · apply Finset.sum_congr rfl
      intro d _
      by_cases hdt : ∀ j : Fin 39, d j ∣ n + q + h (i.succAbove j) <;> simp [hdt]
    · apply Finset.sum_congr rfl
      intro d _
      by_cases hdt : ∀ j : Fin 39, d j ∣ n + h (i.succAbove j) <;> simp [hdt]
  have hV : Function.Periodic V q := (hL.add_const (h i)).mul hC
  refine ⟨hq, hcop, auxiliary_root_configuration P hP, hexp, ?_, ?_, hL, hC, ?_, ?_⟩
  · exact auxiliary_categorical_tensor P hP h i amplitude V hexp
  · exact auxiliary_independent_harmonic P hP i u z hu hz
  · intro b
    exact auxiliary_affine_bijective q W hcop b
  · intro b
    exact auxiliary_affine_period_average q W hq hcop V hV b

end

section
open Real Finset Filter Asymptotics Topology

open ArithmeticFunction hiding log

theorem auxiliary_abs_prod_sub_prod_le {ι : Type*} (S : Finset ι)
    (k d : ι → ℝ) (hd : ∀ p ∈ S, 0 ≤ d p) :
    |(∏ p ∈ S, k p) - ∏ p ∈ S, d p| ≤
      (∏ p ∈ S, (d p + |k p - d p|)) - ∏ p ∈ S, d p := by
  classical
  revert hd
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
      intro hd
      have hda : 0 ≤ d a := hd a (Finset.mem_insert_self a S)
      have hdS : ∀ p ∈ S, 0 ≤ d p :=
        fun p hp => hd p (Finset.mem_insert_of_mem hp)
      have hk : |∏ p ∈ S, k p| ≤ ∏ p ∈ S, (d p + |k p - d p|) := by
        rw [Finset.abs_prod]
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
        intro p hp
        calc
          |k p| = |k p - d p + d p| := by rw [sub_add_cancel]
          _ ≤ |k p - d p| + |d p| := abs_add_le _ _
          _ = d p + |k p - d p| := by rw [abs_of_nonneg (hdS p hp), add_comm]
      simp only [Finset.prod_insert ha]
      calc
        |k a * (∏ p ∈ S, k p) - d a * ∏ p ∈ S, d p| =
            |(k a - d a) * (∏ p ∈ S, k p) +
              d a * ((∏ p ∈ S, k p) - ∏ p ∈ S, d p)| := by
          congr 1
          ring
        _ ≤ |(k a - d a) * (∏ p ∈ S, k p)| +
            |d a * ((∏ p ∈ S, k p) - ∏ p ∈ S, d p)| := abs_add_le _ _
        _ = |k a - d a| * |∏ p ∈ S, k p| +
            d a * |(∏ p ∈ S, k p) - ∏ p ∈ S, d p| := by
          simp only [abs_mul, abs_of_nonneg hda]
        _ ≤ |k a - d a| * (∏ p ∈ S, (d p + |k p - d p|)) +
            d a * ((∏ p ∈ S, (d p + |k p - d p|)) - ∏ p ∈ S, d p) :=
          (add_le_add) (mul_le_mul_of_nonneg_left hk (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (ih hdS) hda)
        _ = (d a + |k a - d a|) * (∏ p ∈ S, (d p + |k p - d p|)) -
            d a * ∏ p ∈ S, d p := by ring

theorem auxiliary_tensor_perturbation {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    (K D : ι → α → α → ℝ) (e : ι → ℝ)
    (hD : ∀ p s t, 0 ≤ D p s t) (he : ∀ p, 0 ≤ e p)
    (hd : ∀ p, 1 ≤ ∑ s : α, ∑ t : α, D p s t)
    (hδ : ∀ p, (∑ s : α, ∑ t : α, |K p s t - D p s t|) ≤ e p) :
    (∑ σ : ι → α, ∑ τ : ι → α,
      |(∏ p, K p (σ p) (τ p)) - ∏ p, D p (σ p) (τ p)|) ≤
      (∏ p, ∑ s : α, ∑ t : α, D p s t) * (Real.exp (∑ p, e p) - 1) := by
  classical
  let d : ι → ℝ := fun p => ∑ s : α, ∑ t : α, D p s t
  let δ : ι → ℝ := fun p => ∑ s : α, ∑ t : α, |K p s t - D p s t|
  have hd₀ (p : ι) : 0 ≤ d p := zero_le_one.trans (hd p)
  have hδ₀ (p : ι) : 0 ≤ δ p :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum (F : ι → α → α → ℝ) :
      (∑ σ : ι → α, ∑ τ : ι → α, ∏ p, F p (σ p) (τ p)) =
        ∏ p, ∑ s : α, ∑ t : α, F p s t := by
    simpa only [← Fintype.prod_sum] using
      (Fintype.prod_sum (fun p s => ∑ t : α, F p s t)).symm
  have hde (p : ι) : d p + δ p ≤ d p * (1 + e p) := by
    calc
      d p + δ p ≤ d p + e p := add_le_add le_rfl (hδ p)
      _ ≤ d p + d p * e p := by
        apply add_le_add le_rfl
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hd p) (he p)
      _ = d p * (1 + e p) := by ring
  calc
    _ ≤ ∑ σ : ι → α, ∑ τ : ι → α,
        ((∏ p, (D p (σ p) (τ p) + |K p (σ p) (τ p) - D p (σ p) (τ p)|)) -
          ∏ p, D p (σ p) (τ p)) := by
      refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
      exact auxiliary_abs_prod_sub_prod_le Finset.univ
        (fun p => K p (σ p) (τ p)) (fun p => D p (σ p) (τ p))
        (fun p _ => hD p (σ p) (τ p))
    _ = (∏ p, (d p + δ p)) - ∏ p, d p := by
      simp_rw [Finset.sum_sub_distrib]
      rw [hsum (fun p s t => D p s t + |K p s t - D p s t|), hsum D]
      congr 1
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [d, δ, Finset.sum_add_distrib]
    _ ≤ (∏ p, d p * (1 + e p)) - ∏ p, d p :=
      sub_le_sub_right
        (Finset.prod_le_prod₀ (fun p _ => add_nonneg (hd₀ p) (hδ₀ p))
          (fun p _ => hde p)) _
    _ = (∏ p, d p) * ((∏ p, (1 + e p)) - 1) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ ≤ (∏ p, d p) * (Real.exp (∑ p, e p) - 1) :=
      mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.prod_one_add_le_exp_sum Finset.univ he) 1)
        (Finset.prod_nonneg fun p _ => hd₀ p)

theorem auxiliary_weighted_tensor_error
    {𝓗 : Finset ℕ} {h𝓗_card : 𝓗.card = 40}
    (x : ℝ) (i : Fin 40) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hpW : ∀ p ∈ P, ¬ p ∣ presievingModulus 𝓗 x)
    (a : (P → Bool × Option (Fin 39)) → ℝ) (A : ℝ)
    (hA : 0 ≤ A) (ha : ∀ σ, |a σ| ≤ A) :
    let h : Fin 40 → ℕ :=
      𝓗.orderEmbOfFin h𝓗_card
    |(∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
        a σ * a τ * ∏ p : P, auxiliaryCategoricalGram (p : ℕ) h i (σ p) (τ p)) -
      (∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
        a σ * a τ * ∏ p : P, auxiliaryIndependentGram (p : ℕ) i (σ p) (τ p))| ≤
      A ^ 2 * (∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1))) ^ 40 *
        (Real.exp (51200 * (∑' p : ℕ,
          if p.Prime ∧ ¬ p ∣ presievingModulus 𝓗 x
          then 1 / (p : ℝ) ^ 2 else 0)) - 1) := by
  classical
  dsimp only
  let h : Fin 40 → ℕ :=
    𝓗.orderEmbOfFin h𝓗_card
  let K : P → (Bool × Option (Fin 39)) → (Bool × Option (Fin 39)) → ℝ :=
    fun p s t => auxiliaryCategoricalGram (p : ℕ) h i s t
  let D : P → (Bool × Option (Fin 39)) → (Bool × Option (Fin 39)) → ℝ :=
    fun p s t => auxiliaryIndependentGram (p : ℕ) i s t
  let e : P → ℝ := fun p => 51200 / ((p : ℕ) : ℝ) ^ 2
  have hlocal (p : P) :
      (∀ s t, 0 ≤ D p s t) ∧
      (∑ s : Bool × Option (Fin 39), ∑ t : Bool × Option (Fin 39),
        |K p s t - D p s t|) ≤ e p ∧
      1 ≤ (∑ s : Bool × Option (Fin 39), ∑ t : Bool × Option (Fin 39), D p s t) ∧
      (∑ s : Bool × Option (Fin 39), ∑ t : Bool × Option (Fin 39), D p s t) ≤
        (1 + 1 / (((p : ℕ) : ℝ) - 1)) ^ 40 := by
    have hm := selberg40_auxiliary_local_gram
      (𝓗 := 𝓗) (h𝓗_card := h𝓗_card) x i p (hP p p.property) (hpW p p.property)
    dsimp only at hm
    refine ⟨?_, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
    intro s t
    change 0 ≤ auxiliaryIndependentGram (p : ℕ) i s t
    rw [(hm.2.2.2.2.1 s t).2.1]
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (hP p p.property).two_le
    have hp1 : 0 < ((p : ℕ) : ℝ) - 1 := by linarith
    split_ifs <;> positivity
  have he (p : P) : 0 ≤ e p := by dsimp only [e]; positivity
  have hT := auxiliary_tensor_perturbation K D e
    (fun p => (hlocal p).1) he
    (fun p => (hlocal p).2.2.1) (fun p => (hlocal p).2.1)
  have hd0 : 0 ≤ ∏ p : P,
      ∑ s : Bool × Option (Fin 39), ∑ t : Bool × Option (Fin 39), D p s t :=
    Finset.prod_nonneg fun p _ => zero_le_one.trans (hlocal p).2.2.1
  have hmass : (∏ p : P,
      ∑ s : Bool × Option (Fin 39), ∑ t : Bool × Option (Fin 39), D p s t) ≤
      (∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1))) ^ 40 := by
    calc
      _ ≤ ∏ p : P, (1 + 1 / (((p : ℕ) : ℝ) - 1)) ^ 40 :=
        Finset.prod_le_prod₀ (fun p _ => zero_le_one.trans (hlocal p).2.2.1)
          (fun p _ => (hlocal p).2.2.2)
      _ = _ := by
        rw [Finset.prod_pow]
        congr 1
        exact Finset.prod_coe_sort P (fun p : ℕ => (1 : ℝ) + 1 / ((p : ℝ) - 1))
  let f : ℕ → ℝ := fun p =>
    if p.Prime ∧ ¬ p ∣ presievingModulus 𝓗 x
    then 1 / (p : ℝ) ^ 2 else 0
  have hf0 (p : ℕ) : 0 ≤ f p := by dsimp only [f]; split_ifs <;> positivity
  have hf : Summable f :=
    Summable.of_nonneg_of_le hf0 (fun p => by
      dsimp only [f]
      split_ifs
      · exact le_rfl
      · positivity) (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have htail : (∑ p : P, e p) ≤ 51200 * ∑' p, f p := by
    calc
      _ = 51200 * ∑ p ∈ P, f p := by
        rw [← Finset.sum_coe_sort P f, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        dsimp only [e, f]
        rw [ite_eq_left ⟨hP p p.property, hpW p p.property⟩]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hf.sum_le_tsum P fun p _ => hf0 p) (by norm_num)
  have hexp : Real.exp (∑ p : P, e p) - 1 ≤
      Real.exp (51200 * ∑' p, f p) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr htail) 1
  have hexp0 : 0 ≤ Real.exp (∑ p : P, e p) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (Finset.sum_nonneg fun p _ => he p))
  have hweighted :
      |(∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
          a σ * a τ * ∏ p : P, K p (σ p) (τ p)) -
        (∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
          a σ * a τ * ∏ p : P, D p (σ p) (τ p))| ≤
        A ^ 2 * (∑ σ : P → Bool × Option (Fin 39),
          ∑ τ : P → Bool × Option (Fin 39),
            |(∏ p : P, K p (σ p) (τ p)) - ∏ p : P, D p (σ p) (τ p)|) := by
    calc
      _ = |∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
          a σ * a τ * ((∏ p : P, K p (σ p) (τ p)) -
            ∏ p : P, D p (σ p) (τ p))| := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ σ : P → Bool × Option (Fin 39),
          |∑ τ : P → Bool × Option (Fin 39),
            a σ * a τ * ((∏ p : P, K p (σ p) (τ p)) -
              ∏ p : P, D p (σ p) (τ p))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
          |a σ * a τ * ((∏ p : P, K p (σ p) (τ p)) -
            ∏ p : P, D p (σ p) (τ p))| := by
        apply Finset.sum_le_sum
        intro σ _
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
          A ^ 2 * |(∏ p : P, K p (σ p) (τ p)) -
            ∏ p : P, D p (σ p) (τ p)| := by
        apply Finset.sum_le_sum
        intro σ _
        apply Finset.sum_le_sum
        intro τ _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        rw [abs_mul, pow_two]
        exact mul_le_mul (ha σ) (ha τ) (abs_nonneg _) hA
      _ = _ := by simp only [Finset.mul_sum]
  have hmass0 : 0 ≤ (∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1))) ^ 40 :=
    le_trans hd0 hmass
  change
    |(∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
        a σ * a τ * ∏ p : P, K p (σ p) (τ p)) -
      (∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
        a σ * a τ * ∏ p : P, D p (σ p) (τ p))| ≤
      A ^ 2 * (∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1))) ^ 40 *
        (Real.exp (51200 * ∑' p, f p) - 1)
  calc
    _ ≤ A ^ 2 * (∑ σ : P → Bool × Option (Fin 39),
        ∑ τ : P → Bool × Option (Fin 39),
          |(∏ p : P, K p (σ p) (τ p)) - ∏ p : P, D p (σ p) (τ p)|) :=
      hweighted
    _ ≤ A ^ 2 * ((∏ p : P,
        ∑ s : Bool × Option (Fin 39), ∑ t : Bool × Option (Fin 39), D p s t) *
          (Real.exp (∑ p : P, e p) - 1)) :=
      mul_le_mul_of_nonneg_left hT (sq_nonneg A)
    _ ≤ A ^ 2 * ((∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1))) ^ 40 *
        (Real.exp (51200 * ∑' p, f p) - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
      exact mul_le_mul hmass hexp hexp0 hmass0
    _ = _ := by ring

theorem auxiliary_exp_sub_one_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ Real.exp 1 * t := by
  have h := Real.abs_exp_sub_one_le (x := t) (by rwa [abs_of_nonneg ht0])
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [abs_of_nonneg ht0] at h
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right htwo ht0))

open Classical in
theorem selberg40_auxiliary_period_comparison
    {𝓗 : Finset ℕ} {h𝓗_card : 𝓗.card = 40}
    (i : Fin 40) (κ M N : ℝ) (hκ : 0 < κ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x : ℝ in Filter.atTop,
        let ρ : ℝ := 2624989 / 10000000
        let h : Fin 40 → ℕ :=
          𝓗.orderEmbOfFin h𝓗_card
        let W := presievingModulus 𝓗 x
        let R := x ^ ρ
        let B := fragmentNormalization W R
        let P := fragmentPrimes W R κ
        let q : ℕ := ∏ p ∈ P, p
        let mass := harmonicFragmentMass W R κ
        let tail : ℝ := ∑' p : ℕ,
          if Nat.Prime p ∧ ¬ p ∣ W then 1 / (p : ℝ) ^ 2 else 0
        0 < B ∧
          ∀ (u : (Fin 1 → ℕ) →₀ ℝ) (z : (Fin 39 → ℕ) →₀ ℝ),
            (∀ s ∈ u.support, s 0 ∈ q.divisors) →
            (∀ r ∈ z.support, Squarefree (∏ j, r j) ∧ ∀ j, r j ∈ q.divisors) →
            (∀ s, |u s| ≤ N / B) →
            (∀ r, |z r| ≤ M / B ^ 39) →
            let Du := u.support.biUnion
              (fun s => Fintype.piFinset (fun j => (s j).divisors))
            let Dz := z.support.biUnion
              (fun r => Fintype.piFinset (fun j => (r j).divisors))
            let L : ℕ → ℝ := fun t =>
              ∑ e ∈ Du, if e 0 ∣ t then selbergCoefficient u e else 0
            let C : ℕ → ℝ := fun n =>
              ∑ d ∈ Dz, if ∀ j, d j ∣ n + h (i.succAbove j) then
                selbergCoefficient z d else 0
            let harmonic : ℝ :=
              u.sum (fun s us => us ^ 2 / ((s 0).totient : ℝ)) *
                z.sum (fun r zr => zr ^ 2 / (∏ j, ((r j).totient : ℝ)))
            ∀ b : ℕ,
              let error : ℝ :=
                |(1 / (q : ℝ)) * (∑ n ∈ Finset.range q,
                  (L (b + W * n + h i) * C (b + W * n)) ^ 2) - harmonic|
              error ≤ M ^ 2 * N ^ 2 / B ^ 80 * mass ^ 40 *
                  (Real.exp (51200 * tail) - 1) ∧
                error ≤ (51200 * Real.exp 1) *
                    (M ^ 2 * N ^ 2 / B ^ 80 * mass ^ 40) * tail ∧
                error ≤ ε / B ^ 40 := by
  intro ε hε
  let ρ : ℝ := 2624989 / 10000000
  have hρ : 0 < ρ := by norm_num [ρ]
  have hm := harmonic_fragment_normalizer_tendsto 𝓗 ρ κ hρ hκ
  have ht := presieved_prime_square_tail_tendsto 𝓗
  have htSmall : Tendsto
      (fun x : ℝ => 51200 * (∑' p : ℕ,
        if Nat.Prime p ∧ ¬ p ∣ presievingModulus 𝓗 x
        then 1 / (p : ℝ) ^ 2 else 0)) atTop (nhds 0) := by
    simpa only [mul_zero] using ht.const_mul (51200 : ℝ)
  have heSmall : Tendsto
      (fun x : ℝ => (51200 * Real.exp 1) * (M ^ 2 * N ^ 2) *
        (harmonicFragmentMass (presievingModulus 𝓗 x) (x ^ ρ) κ /
          fragmentNormalization (presievingModulus 𝓗 x) (x ^ ρ)) ^ 40 *
        (∑' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ presievingModulus 𝓗 x
          then 1 / (p : ℝ) ^ 2 else 0)) atTop (nhds 0) := by
    have h := ((hm.pow 40).mul ht).const_mul
      ((51200 * Real.exp 1) * (M ^ 2 * N ^ 2))
    simpa only [mul_zero, mul_assoc] using h
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    htSmall.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    heSmall.eventually_le_const hε] with x hx htSmall heSmall
  intro ρ' h W R B P q mass tail
  have hW : 0 < W := presieving_pos 𝓗 x
  have hB : 0 < B := by
    apply mul_pos
    · exact div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) (by exact_mod_cast hW)
    · exact Real.log_pos (Real.one_lt_rpow hx hρ)
  refine ⟨hB, ?_⟩
  intro u z hu hz huBound hzBound Du Dz L C harmonic b error
  let rootA : (P → Bool × Option (Fin 39)) → (Fin 1 → ℕ) :=
    fun σ _ => ∏ p : P, if (σ p).1 then (p : ℕ) else 1
  let rootR : (P → Bool × Option (Fin 39)) → (Fin 39 → ℕ) :=
    fun σ j => ∏ p : P, if (σ p).2 = some j then (p : ℕ) else 1
  let amplitude : (P → Bool × Option (Fin 39)) → ℝ :=
    fun σ => u (rootA σ) * z (rootR σ)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime :=
    Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hpW (p : ℕ) (hp : p ∈ P) : ¬ p ∣ W := (Finset.mem_filter.mp hp).2
  have hA : 0 ≤ M * N / B ^ 40 :=
    div_nonneg (mul_nonneg hM hN) (pow_nonneg hB.le _)
  have hamp (σ : P → Bool × Option (Fin 39)) :
      |amplitude σ| ≤ M * N / B ^ 40 := by
    dsimp only [amplitude]
    rw [abs_mul]
    calc
      _ ≤ (N / B) * (M / B ^ 39) :=
        mul_le_mul (huBound (rootA σ)) (hzBound (rootR σ))
          (abs_nonneg _) (div_nonneg hN hB.le)
      _ = M * N / B ^ 40 := by
        field_simp [ne_of_gt hB]
  have hbridge := selberg40_auxiliary_exact_period_bridge
    (𝓗 := 𝓗) (h𝓗_card := h𝓗_card) i x κ hx hκ u z hu hz
  rcases hbridge with ⟨_, _, _, _, hmean, hdiag, _, _, _, haffine⟩
  have hmean' :
      (1 / (q : ℝ)) * (∑ n ∈ Finset.range q,
        (L (b + W * n + h i) * C (b + W * n)) ^ 2) =
      ∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
        amplitude σ * amplitude τ *
          ∏ p : P, auxiliaryCategoricalGram (p : ℕ) h i (σ p) (τ p) :=
    (haffine b).trans hmean
  have hdiag' :
      (∑ σ : P → Bool × Option (Fin 39), ∑ τ : P → Bool × Option (Fin 39),
        amplitude σ * amplitude τ *
          ∏ p : P, auxiliaryIndependentGram (p : ℕ) i (σ p) (τ p)) = harmonic :=
    hdiag
  have hexponential :
      error ≤ M ^ 2 * N ^ 2 / B ^ 80 * mass ^ 40 *
        (Real.exp (51200 * tail) - 1) := by
    have hf := auxiliary_weighted_tensor_error (𝓗 := 𝓗) (h𝓗_card := h𝓗_card) x i P hP hpW amplitude
      (M * N / B ^ 40) hA hamp
    have hpow : (M * N / B ^ 40) ^ 2 = M ^ 2 * N ^ 2 / B ^ 80 := by
      rw [div_pow, mul_pow, ← pow_mul]
    have hmass :
        (∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1))) = mass :=
      (harmonic_fragment_mass_eq_product W R κ).symm
    rw [hpow, hmass] at hf
    change |(1 / (q : ℝ)) * (∑ n ∈ Finset.range q,
      (L (b + W * n + h i) * C (b + W * n)) ^ 2) - harmonic| ≤ _
    rw [hmean', ← hdiag']
    exact hf
  have ht0 : 0 ≤ tail := tsum_nonneg fun p : ℕ =>
    ite_nonneg (one_div_nonneg.mpr (sq_nonneg (p : ℝ))) le_rfl
  have ht1 : 51200 * tail ≤ 1 := htSmall
  have hfactor : 0 ≤ M ^ 2 * N ^ 2 / B ^ 80 * mass ^ 40 := by positivity
  have hlinear :
      error ≤ (51200 * Real.exp 1) *
        (M ^ 2 * N ^ 2 / B ^ 80 * mass ^ 40) * tail := by
    calc
      error ≤ M ^ 2 * N ^ 2 / B ^ 80 * mass ^ 40 *
          (Real.exp 1 * (51200 * tail)) :=
        hexponential.trans (mul_le_mul_of_nonneg_left
          (auxiliary_exp_sub_one_le (51200 * tail)
            (mul_nonneg (by norm_num) ht0) ht1) hfactor)
      _ = _ := by ring
  have heBound :
      (51200 * Real.exp 1) * (M ^ 2 * N ^ 2) * (mass / B) ^ 40 * tail ≤ ε :=
    heSmall
  refine ⟨hexponential, hlinear, ?_⟩
  calc
    error ≤ (51200 * Real.exp 1) *
        (M ^ 2 * N ^ 2 / B ^ 80 * mass ^ 40) * tail := hlinear
    _ = ((51200 * Real.exp 1) * (M ^ 2 * N ^ 2) * (mass / B) ^ 40 * tail) /
        B ^ 40 := by
      field_simp [ne_of_gt hB]
    _ ≤ ε / B ^ 40 := div_le_div_of_nonneg_right heBound (pow_nonneg hB.le _)

open Classical in
theorem selberg_square_period_mean
    {ι : Type*} [Fintype ι] (h : ι → ℕ) (hinj : Function.Injective h)
    (D : Finset (ι → ℕ)) (lam : (ι → ℕ) → ℝ) (W q : ℕ) (hq : 0 < q)
    (hD : ∀ d ∈ D,
      Squarefree (∏ i, d i) ∧ Nat.Coprime (∏ i, d i) W ∧ ∀ i, d i ∣ q)
    (hcover : ∀ a b : ι, h a ≠ h b → ∀ p : ℕ,
      p.Prime → p ∣ Nat.dist (h a) (h b) → p ∣ W) :
    (1 / (q : ℝ)) * (∑ n ∈ Finset.range q,
      (∑ d ∈ D, if ∀ i, d i ∣ n + h i then lam d else 0) ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D,
        if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then
          lam d * lam e / (∏ i, (Nat.lcm (d i) (e i) : ℝ)) else 0 := by
  have hcoordW (d : ι → ℕ) (hd : d ∈ D) (i : ι) : Nat.Coprime (d i) W :=
    Nat.coprime_fintype_prod_left_iff.mp (hD d hd).2.1 i
  have hcoord0 (d : ι → ℕ) (hd : d ∈ D) (i : ι) : d i ≠ 0 :=
    ((hD d hd).1.squarefree_of_dvd
      (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).ne_zero
  have hcross (d : ι → ℕ) (hd : d ∈ D) (e : ι → ℕ) (n : ℕ)
      (hnd : ∀ i, d i ∣ n + h i) (hne : ∀ i, e i ∣ n + h i) :
      ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) := by
    intro a b hab
    by_contra hc
    obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpa' := dvd_trans hpa (hnd a)
    have hpb' := dvd_trans hpb (hne b)
    have hdist : p ∣ Nat.dist (h a) (h b) := by
      rw [← Nat.dist_add_add_left n, Nat.dist]
      exact dvd_add (Nat.dvd_sub hpa' hpb') (Nat.dvd_sub hpb' hpa')
    have hpW := hcover a b (fun hh => hab (hinj hh)) p hp hdist
    exact (hp.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left hpa (hcoordW d hd a))) hpW
  have hneg (m t n : ℕ) (hm : 0 < m) :
      Nat.ModEq m n (m - t % m) ↔ m ∣ n + t := by
    have hres : Nat.ModEq m (m - t % m + t) 0 := by
      have ht := (Nat.mod_modEq t m).add_left (m - t % m)
      rw [Nat.sub_add_cancel (Nat.mod_lt t hm).le] at ht
      exact ht.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m))
    constructor
    · intro hn
      exact Nat.modEq_zero_iff_dvd.mp ((hn.add_right t).trans hres)
    · intro hn
      exact Nat.ModEq.add_right_cancel' t
        ((Nat.modEq_zero_iff_dvd.mpr hn).trans hres.symm)
  have hcrt (d : ι → ℕ) (hd : d ∈ D) (e : ι → ℕ) (he : e ∈ D)
      (hc : ∀ i j : ι, i ≠ j → Nat.Coprime (d i) (e j)) :
      (∏ i, Nat.lcm (d i) (e i)) ∣ q ∧
        ∃ c : ℕ, ∀ n : ℕ,
          Nat.ModEq (∏ i, Nat.lcm (d i) (e i)) n c ↔
            (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i) := by
    let m : ι → ℕ := fun i => Nat.lcm (d i) (e i)
    let a : ι → ℕ := fun i => m i - h i % m i
    let l := (Finset.univ : Finset ι).toList
    have hpos (i : ι) : 0 < m i :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hcoord0 d hd i) (hcoord0 e he i))
    have hss (i j : ι) (hij : i ≠ j) : Nat.Coprime (m i) (m j) := by
      have h₁ : Nat.Coprime (d i) (d j * e j) :=
        (coprime_of_squarefree_fintype_prod d (hD d hd).1 hij).mul_right (hc i j hij)
      have h₂ : Nat.Coprime (e i) (d j * e j) :=
        ((hc j i hij.symm).symm).mul_right
          (coprime_of_squarefree_fintype_prod e (hD e he).1 hij)
      exact Nat.Coprime.of_dvd (Nat.lcm_dvd_mul _ _) (Nat.lcm_dvd_mul _ _)
        (h₁.mul_left h₂)
    have hmq : (∏ i, m i) ∣ q :=
      Fintype.prod_dvd_of_isRelPrime
        (fun i j hij => Nat.coprime_iff_isRelPrime.mp (hss i j hij))
        (fun i => Nat.lcm_dvd ((hD d hd).2.2 i) ((hD e he).2.2 i))
    have co : l.Pairwise (fun i j => Nat.Coprime (m i) (m j)) := by
      refine ((Finset.univ : Finset ι).nodup_toList).pairwise_of_forall_ne ?_
      intro i _ j _ hij
      exact hss i j hij
    let c : ℕ := Nat.chineseRemainderOfList a m l co
    have hprod : (l.map m).prod = ∏ i, Nat.lcm (d i) (e i) :=
      Finset.prod_map_toList Finset.univ m
    have hclass (n : ℕ) :
        Nat.ModEq (∏ i, Nat.lcm (d i) (e i)) n c ↔
          ∀ i, Nat.ModEq (m i) n (a i) := by
      rw [← hprod]
      change Nat.ModEq (l.map m).prod n
        (Nat.chineseRemainderOfList a m l co : ℕ) ↔ _
      constructor
      · intro hn i
        have hi : i ∈ l := by simp [l]
        exact ((Nat.modEq_list_map_prod_iff co).mp hn i hi).trans
          ((Nat.chineseRemainderOfList a m l co).property i hi)
      · intro hn
        exact Nat.chineseRemainderOfList_modEq_unique a m l co (fun i _ => hn i)
    refine ⟨hmq, c, ?_⟩
    intro n
    rw [hclass]
    constructor
    · intro hn
      constructor
      · intro i
        exact (Nat.lcm_dvd_iff.mp ((hneg _ _ _ (hpos i)).mp (hn i))).1
      · intro i
        exact (Nat.lcm_dvd_iff.mp ((hneg _ _ _ (hpos i)).mp (hn i))).2
    · rintro ⟨hdn, hen⟩ i
      exact (hneg _ _ _ (hpos i)).mpr (Nat.lcm_dvd (hdn i) (hen i))
  let C (d e : ι → ℕ) :=
    {n ∈ Finset.range q | (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)}.card
  have hcount (d : ι → ℕ) (hd : d ∈ D) (e : ι → ℕ) (he : e ∈ D)
      (hc : ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b)) :
      (C d e : ℝ) = (q : ℝ) / (∏ i, (Nat.lcm (d i) (e i) : ℝ)) := by
    obtain ⟨hmq, c, hclass⟩ := hcrt d hd e he hc
    have hm : 0 < ∏ i, Nat.lcm (d i) (e i) :=
      Finset.prod_pos fun i _ =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hcoord0 d hd i) (hcoord0 e he i))
    have hcard : C d e = q / (∏ i, Nat.lcm (d i) (e i)) := by
      dsimp only [C]
      simp_rw [← hclass]
      rw [← Nat.count_eq_card_filter_range]
      simpa only [Nat.mod_eq_zero_of_dvd hmq, Nat.not_lt_zero, ite_false, add_zero] using
        Nat.count_modEq_card q hm c
    rw [hcard, Nat.cast_div_charZero hmq, Nat.cast_prod]
  have hexpand :
      (∑ n ∈ Finset.range q,
        (∑ d ∈ D, if ∀ i, d i ∣ n + h i then lam d else 0) ^ 2) =
        ∑ d ∈ D, ∑ e ∈ D, (C d e : ℝ) * (lam d * lam e) := by
    calc
      _ = ∑ n ∈ Finset.range q, ∑ d ∈ D, ∑ e ∈ D,
          if (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)
          then lam d * lam e else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        simp only [pow_two, Finset.sum_mul_sum, ite_mul, mul_ite, mul_zero, zero_mul,
          ← ite_and, and_comm]
      _ = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ Finset.range q,
          if (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)
          then lam d * lam e else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hexpand, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hc : ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b)
  · rw [ite_eq_left hc, hcount d hd e he hc]
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
    calc
      _ = ((1 / (q : ℝ)) * (q : ℝ)) *
          (lam d * lam e / (∏ i, (Nat.lcm (d i) (e i) : ℝ))) := by ring
      _ = _ := by rw [one_div, inv_mul_cancel₀ hqR, one_mul]
  · have hz : C d e = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        (fun n _ hn => hc (hcross d hd e n hn.1 hn.2)))
    simp [hc, hz]

end

section
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

open Classical in
theorem selbergCoefficient_l1_le
    {ι : Type*} [Fintype ι] (y : (ι → ℕ) →₀ ℝ) (L : ℕ) (B : ℝ)
    (hy : ∀ r ∈ y.support,
      Squarefree (∏ i, r i) ∧ (∏ i, r i) ≤ L)
    (hB : ∀ r, |y r| ≤ B) :
    let D := y.support.biUnion
      (fun r => Fintype.piFinset (fun i => (r i).divisors))
    (∑ d ∈ D, |selbergCoefficient y d|) ≤
      B * (L : ℝ) *
        (1 + Real.log (L : ℝ)) ^ (2 ^ (Fintype.card ι + 2) - 1) := by
  dsimp only
  let D := y.support.biUnion
    (fun r => Fintype.piFinset (fun i => (r i).divisors))
  let P (r : ι → ℕ) := ∏ i, r i
  have hB0 : 0 ≤ B := (abs_nonneg (y (fun _ => 0))).trans (hB _)
  have hprod (r : ι → ℕ) (s : Finset ι) :
      Squarefree (∏ i ∈ s, r i) →
        (∏ i ∈ s, r i).divisors.card = ∏ i ∈ s, (r i).divisors.card ∧
        (∏ i ∈ s, r i).totient = ∏ i ∈ s, (r i).totient := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      intro hs
      rw [Finset.prod_insert hi] at hs
      obtain ⟨hc, _, hs⟩ := Nat.squarefree_mul_iff.mp hs
      simp only [Finset.prod_insert hi, hc.card_divisors_mul, Nat.totient_mul hc,
        (ih hs).1, (ih hs).2, and_self]
  have hpos (r : ι → ℕ) (hr : r ∈ y.support) : 0 < P r :=
    Nat.pos_of_ne_zero (hy r hr).1.ne_zero
  have hphi (r : ι → ℕ) (hr : r ∈ y.support) :
      (∏ i, ((r i).totient : ℝ)) = ((P r).totient : ℝ) := by
    exact_mod_cast (hprod r Finset.univ (hy r hr).1).2.symm
  have hcoeff (d : ι → ℕ) :
      |selbergCoefficient y d| ≤
        ∑ r ∈ y.support, if ∀ i, d i ∣ r i then
          B * (P r : ℝ) / ((P r).totient : ℝ) else 0 := by
    unfold selbergCoefficient Finsupp.sum
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro r hr
    by_cases hdr : ∀ i, d i ∣ r i
    · simp only [ite_eq_left hdr]
      rw [← mul_div_assoc, abs_div, abs_mul, abs_mul,
        hphi r hr, Nat.abs_cast]
      have hmu : |(ArithmeticFunction.moebius (P d) : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := P d))
      have hpd : P d ≤ P r :=
        Nat.le_of_dvd (hpos r hr) (Finset.prod_dvd_prod_of_dvd d r (fun i _ => hdr i))
      rw [← Nat.cast_prod, Nat.abs_cast]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      calc
        _ ≤ 1 * (P d : ℝ) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _))
            (hB r) (abs_nonneg _) (by positivity)
        _ ≤ 1 * (P r : ℝ) * B :=
          mul_le_mul_of_nonneg_right
            (by simpa only [one_mul] using (Nat.cast_le (α := ℝ)).mpr hpd) hB0
        _ = _ := by ring
    · simp [hdr]
  have hroot (r : ι → ℕ) (hr : r ∈ y.support) :
      (∑ d ∈ D, if ∀ i, d i ∣ r i then
        B * (P r : ℝ) / ((P r).totient : ℝ) else 0) ≤
        B * ((P r).divisors.card : ℝ) ^ 2 := by
    have hf : D.filter (fun d => ∀ i, d i ∣ r i) =
        Fintype.piFinset (fun i => (r i).divisors) := by
      ext d
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hd⟩ i
        exact ⟨hd i, (ne_zero_of_dvd_ne_zero (hpos r hr).ne'
          (Finset.dvd_prod_of_mem r (Finset.mem_univ i)))⟩
      · intro hd
        refine ⟨Finset.mem_biUnion.mpr
          ⟨r, hr, Fintype.mem_piFinset.mpr (fun i => Nat.mem_divisors.mpr (hd i))⟩,
          fun i => (hd i).1⟩
    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul,
      Fintype.card_piFinset, ← (hprod r Finset.univ (hy r hr).1).1]
    calc
      _ = B * ((P r : ℝ) / ((P r).totient : ℝ)) *
          ((P r).divisors.card : ℝ) := by ring
      _ ≤ B * ((P r).divisors.card : ℝ) * ((P r).divisors.card : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (div_totient_le_card_divisors (P r)) hB0)
          (Nat.cast_nonneg _)
      _ = _ := by ring
  have hfiber :
      (∑ r ∈ y.support, ((P r).divisors.card : ℝ) ^ 2) ≤
        ∑ n ∈ Finset.Icc 1 L, (n.divisors.card : ℝ) ^ (Fintype.card ι + 2) := by
    have hmap : ∀ r ∈ y.support, P r ∈ Finset.Icc 1 L :=
      fun r hr => Finset.mem_Icc.mpr ⟨hpos r hr, (hy r hr).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to' hmap (fun n => (n.divisors.card : ℝ) ^ 2)]
    apply Finset.sum_le_sum
    intro n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    have hsub : {r ∈ y.support | P r = n} ⊆
        Fintype.piFinset (fun _ : ι => n.divisors) := by
      intro r hr
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hn0⟩
      rw [← (Finset.mem_filter.mp hr).2]
      exact Finset.dvd_prod_of_mem r (Finset.mem_univ i)
    have hcard :
        ({r ∈ y.support | P r = n}.card : ℝ) ≤
          (n.divisors.card : ℝ) ^ Fintype.card ι := by
      have hh := Finset.card_le_card hsub
      simpa only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hh
    calc
      _ = ({r ∈ y.support | P r = n}.card : ℝ) * (n.divisors.card : ℝ) ^ 2 := by
        simp
      _ ≤ (n.divisors.card : ℝ) ^ Fintype.card ι * (n.divisors.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = _ := (pow_add _ _ _).symm
  calc
    _ ≤ ∑ d ∈ D, ∑ r ∈ y.support, if ∀ i, d i ∣ r i then
        B * (P r : ℝ) / ((P r).totient : ℝ) else 0 :=
      Finset.sum_le_sum fun d _ => hcoeff d
    _ = ∑ r ∈ y.support, ∑ d ∈ D, if ∀ i, d i ∣ r i then
        B * (P r : ℝ) / ((P r).totient : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ r ∈ y.support, B * ((P r).divisors.card : ℝ) ^ 2 :=
      Finset.sum_le_sum hroot
    _ = B * ∑ r ∈ y.support, ((P r).divisors.card : ℝ) ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ B * ∑ n ∈ Finset.Icc 1 L,
        (n.divisors.card : ℝ) ^ (Fintype.card ι + 2) :=
      mul_le_mul_of_nonneg_left hfiber hB0
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (sum_card_divisors_pow_le_mul_log_pow
          (Fintype.card ι + 2) L) hB0

open Classical in
theorem selberg_forward_inverse
    {ι : Type*} [Fintype ι] (y : (ι → ℕ) →₀ ℝ)
    (hy : ∀ r ∈ y.support, Squarefree (∏ i, r i)) (r : ι → ℕ) :
    let D := y.support.biUnion
      (fun s => Fintype.piFinset (fun i => (s i).divisors))
    (ArithmeticFunction.moebius (∏ i, r i) : ℝ) *
        (∏ i, ((r i).totient : ℝ)) *
        (∑ d ∈ D, if ∀ i, r i ∣ d i then
          selbergCoefficient y d / (∏ i, (d i : ℝ)) else 0) = y r := by
  intro D
  have hmuSum (n : ℕ) :
      (∑ a ∈ n.divisors, (ArithmeticFunction.moebius a : ℝ)) =
        if n = 1 then 1 else 0 := by
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.intCoe_apply] using
      congrArg (fun f : ArithmeticFunction ℝ => f n)
        (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  have hscalar (e : ℕ) (he : Squarefree e) (a : ℕ) :
      (∑ d ∈ e.divisors, if a ∣ d then (ArithmeticFunction.moebius d : ℝ) else 0) =
        if a = e then (ArithmeticFunction.moebius a : ℝ) else 0 := by
    by_cases hae : a ∣ e
    · have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero he.ne_zero hae
      have hq0 : e / a ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd he.ne_zero.bot_lt hae) ha0.bot_lt).ne'
      have hset : e.divisors.filter (a ∣ ·) = (e / a).divisors.image (a * ·) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
        constructor
        · rintro ⟨⟨hde, _⟩, had⟩
          exact ⟨d / a, ⟨Nat.div_dvd_div had hde, hq0⟩, Nat.mul_div_cancel' had⟩
        · rintro ⟨b, ⟨hb, _⟩, rfl⟩
          refine ⟨⟨?_, he.ne_zero⟩, dvd_mul_right a b⟩
          rw [← Nat.mul_div_cancel' hae]
          exact Nat.mul_dvd_mul_left a hb
      have hcop : Nat.Coprime a (e / a) := by
        apply Nat.coprime_of_squarefree_mul
        rwa [Nat.mul_div_cancel' hae]
      rw [← Finset.sum_filter, hset, Finset.sum_image]
      · calc
          (∑ b ∈ (e / a).divisors, (ArithmeticFunction.moebius (a * b) : ℝ)) =
              ∑ b ∈ (e / a).divisors,
                (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.moebius b := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
              (hcop.of_dvd_right (Nat.dvd_of_mem_divisors hb)), Int.cast_mul]
          _ = (ArithmeticFunction.moebius a : ℝ) * (if e / a = 1 then 1 else 0) := by
            rw [← Finset.mul_sum, hmuSum]
          _ = if a = e then (ArithmeticFunction.moebius a : ℝ) else 0 := by
            by_cases h : a = e
            · subst e
              simp [Nat.div_self ha0.bot_lt]
            · have hq : e / a ≠ 1 := fun hq => h (Nat.eq_of_dvd_of_div_eq_one hae hq)
              simp [h, hq]
      · exact fun _ _ _ _ => mul_left_cancel₀ ha0
    · have hne : a ≠ e := by
        rintro rfl
        exact hae dvd_rfl
      rw [ite_eq_right hne]
      apply Finset.sum_eq_zero
      intro d hd
      exact ite_eq_right (fun had => hae (had.trans (Nat.dvd_of_mem_divisors hd)))
  have hmuProd (d : ι → ℕ) (hd : Squarefree (∏ i, d i)) :
      (ArithmeticFunction.moebius (∏ i, d i) : ℝ) =
        ∏ i, (ArithmeticFunction.moebius (d i) : ℝ) := by
    exact_mod_cast ArithmeticFunction.IsMultiplicative.map_prod d
      ArithmeticFunction.isMultiplicative_moebius Finset.univ
      (fun i _ j _ hij => coprime_of_squarefree_fintype_prod d hd hij)
  have hbox (s : ι → ℕ) (hs : Squarefree (∏ i, s i)) :
      (∑ d ∈ Fintype.piFinset (fun i => (s i).divisors),
        if ∀ i, r i ∣ d i then (ArithmeticFunction.moebius (∏ i, d i) : ℝ) else 0) =
          if r = s then (ArithmeticFunction.moebius (∏ i, r i) : ℝ) else 0 := by
    calc
      _ = ∑ d ∈ Fintype.piFinset (fun i => (s i).divisors),
          ∏ i, if r i ∣ d i then (ArithmeticFunction.moebius (d i) : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        have hds : ∀ i, d i ∣ s i := fun i =>
          Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hd i)
        rw [hmuProd d (hs.squarefree_of_dvd (Finset.prod_dvd_prod_of_dvd d s
          (fun i _ => hds i))), Fintype.prod_ite_zero]
      _ = ∏ i, ∑ d ∈ (s i).divisors,
          if r i ∣ d then (ArithmeticFunction.moebius d : ℝ) else 0 :=
        (Finset.prod_univ_sum (fun i => (s i).divisors)
          (fun i d => if r i ∣ d then (ArithmeticFunction.moebius d : ℝ) else 0)).symm
      _ = ∏ i, if r i = s i then (ArithmeticFunction.moebius (r i) : ℝ) else 0 := by
        apply Finset.prod_congr rfl
        intro i hi
        exact hscalar (s i) (hs.squarefree_of_dvd
          (Finset.dvd_prod_of_mem s (Finset.mem_univ i))) (r i)
      _ = if r = s then (ArithmeticFunction.moebius (∏ i, r i) : ℝ) else 0 := by
        simp only [Fintype.prod_ite_zero, ← funext_iff]
        split_ifs with hrs
        · subst s
          exact (hmuProd r hs).symm
        · rfl
  have hforward :
      (∑ d ∈ D, if ∀ i, r i ∣ d i then
        selbergCoefficient y d / (∏ i, (d i : ℝ)) else 0) =
      (ArithmeticFunction.moebius (∏ i, r i) : ℝ) * y r /
        (∏ i, ((r i).totient : ℝ)) := by
    calc
      _ = ∑ d ∈ D, ∑ s ∈ y.support,
          (if (∀ i, r i ∣ d i) ∧ (∀ i, d i ∣ s i) then
            (ArithmeticFunction.moebius (∏ i, d i) : ℝ) else 0) *
              (y s / (∏ i, ((s i).totient : ℝ))) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hprod : (∏ i, (d i : ℝ)) ≠ 0 := by
          obtain ⟨s, hs, hds⟩ := Finset.mem_biUnion.mp hd
          exact_mod_cast ((hy s hs).squarefree_of_dvd (Finset.prod_dvd_prod_of_dvd d s
            (fun i _ => Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hds i)))).ne_zero
        rw [selbergCoefficient, mul_right_comm, mul_div_cancel_right₀ _ hprod, Finsupp.sum]
        by_cases hrd : ∀ i, r i ∣ d i <;>
          simp [hrd, Finset.mul_sum, mul_ite, ite_mul]
      _ = ∑ s ∈ y.support, ∑ d ∈ D,
          (if (∀ i, r i ∣ d i) ∧ (∀ i, d i ∣ s i) then
            (ArithmeticFunction.moebius (∏ i, d i) : ℝ) else 0) *
              (y s / (∏ i, ((s i).totient : ℝ))) := Finset.sum_comm
      _ = ∑ s ∈ y.support,
          (if r = s then (ArithmeticFunction.moebius (∏ i, r i) : ℝ) else 0) *
            (y s / (∏ i, ((s i).totient : ℝ))) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [← Finset.sum_mul]
        congr 1
        have hset : D.filter (fun d => ∀ i, d i ∣ s i) =
            Fintype.piFinset (fun i => (s i).divisors) := by
          ext d
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
          constructor
          · rintro ⟨_, hds⟩ i
            exact ⟨hds i, ((hy s hs).squarefree_of_dvd
              (Finset.dvd_prod_of_mem s (Finset.mem_univ i))).ne_zero⟩
          · intro hds
            refine ⟨Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩, fun i => (hds i).1⟩
            exact Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr (hds i)
        calc
          _ = ∑ d ∈ Fintype.piFinset (fun i => (s i).divisors),
              if ∀ i, r i ∣ d i then (ArithmeticFunction.moebius (∏ i, d i) : ℝ) else 0 := by
            rw [← hset, Finset.sum_filter]
            simp only [← ite_and, and_comm]
          _ = _ := hbox s (hy s hs)
      _ = _ := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq]
        split_ifs with hr
        · ring
        · simp [Finsupp.notMem_support_iff.mp hr]
  rw [hforward]
  by_cases hyr : y r = 0
  · simp [hyr]
  have hsr := hy r (Finsupp.mem_support_iff.mpr hyr)
  have hphi : (∏ i, ((r i).totient : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hri := (hsr.squarefree_of_dvd (Finset.dvd_prod_of_mem r hi)).ne_zero
    exact_mod_cast (Nat.totient_pos.mpr hri.bot_lt).ne'
  have hmu : (ArithmeticFunction.moebius (∏ i, r i) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsr
  calc
    _ = (ArithmeticFunction.moebius (∏ i, r i) : ℝ) ^ 2 * y r := by
      field_simp
    _ = y r := by rw [hmu, one_mul]

open Classical in
theorem selberg_square_real_interval_crt
    {ι : Type*} [Fintype ι] (h : ι → ℕ) (hinj : Function.Injective h)
    (D : Finset (ι → ℕ)) (lam : (ι → ℕ) → ℝ)
    (W v : ℕ) (hW : 0 < W)
    (hD : ∀ d ∈ D,
      Squarefree (∏ i, d i) ∧ Nat.Coprime (∏ i, d i) W)
    (hcover : ∀ a b : ι, h a ≠ h b → ∀ p : ℕ,
      p.Prime → p ∣ Nat.dist (h a) (h b) → p ∣ W)
    (x : ℝ) (hx : 0 ≤ x) :
    |(∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        if Nat.ModEq W n v then
          (∑ d ∈ D, if ∀ i, d i ∣ n + h i then lam d else 0) ^ 2
        else 0) -
      x / (W : ℝ) *
        (∑ d ∈ D, ∑ e ∈ D,
          if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then
            lam d * lam e / (∏ i, (Nat.lcm (d i) (e i) : ℝ))
          else 0)| ≤
      2 * (∑ d ∈ D, ∑ e ∈ D,
        if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then
          |lam d * lam e| else 0) := by
  let I := Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
  have hinterval (a b q c : ℕ) (hab : a ≤ b) (hq : 0 < q) :
      |({n ∈ Finset.Ico a b | Nat.ModEq q n c}.card : ℝ) -
        ((b : ℝ) - a) / q| ≤ 1 := by
    let u : ℚ := ((b : ℚ) - c) / q
    let v : ℚ := ((a : ℚ) - c) / q
    have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
    have hvu : v ≤ u := by
      dsimp [u, v]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (by exact_mod_cast hab) _) hqQ.le
    have hdiff : 0 ≤ (⌈u⌉ : ℤ) - ⌈v⌉ := sub_nonneg.mpr (Int.ceil_mono hvu)
    have hcardZ :
        ({n ∈ Finset.Ico a b | Nat.ModEq q n c}.card : ℤ) =
          (⌈u⌉ : ℤ) - ⌈v⌉ := by
      simpa [u, v, max_eq_left hdiff] using Nat.Ico_filter_modEq_card a b hq c
    have hcardR :
        ({n ∈ Finset.Ico a b | Nat.ModEq q n c}.card : ℝ) =
          (((⌈u⌉ : ℤ) - ⌈v⌉ : ℤ) : ℝ) := by exact_mod_cast hcardZ
    have herr : |((⌈u⌉ : ℚ) - ⌈v⌉) - (u - v)| ≤ 1 := by
      rw [abs_le]
      constructor <;>
        linarith [Int.le_ceil u, Int.ceil_lt_add_one u, Int.le_ceil v, Int.ceil_lt_add_one v]
    have herrR :
        |(((⌈u⌉ : ℤ) - ⌈v⌉ : ℤ) : ℝ) - ((u - v : ℚ) : ℝ)| ≤ 1 := by
      exact_mod_cast herr
    have huv : ((u - v : ℚ) : ℝ) = ((b : ℝ) - a) / q := by
      dsimp [u, v]
      push_cast
      ring
    rw [hcardR, ← huv]
    exact herrR
  have hrealcount (q c : ℕ) (hq : 0 < q) :
      |({n ∈ I | Nat.ModEq q n c}.card : ℝ) - x / q| ≤ 2 := by
    let a := ⌈x⌉₊
    let b := ⌊2 * x⌋₊ + 1
    have hab : a ≤ b :=
      (Nat.ceil_le_floor_add_one x).trans
        (Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1)
    have hlen : |((b : ℝ) - a) - x| ≤ 1 := by
      have hfl := Nat.floor_le (show 0 ≤ 2 * x by linarith)
      have hfu := Nat.lt_floor_add_one (2 * x)
      have hcl := Nat.le_ceil x
      have hcu := Nat.ceil_lt_add_one hx
      dsimp [a, b]
      push_cast
      rw [abs_le]
      constructor <;> linarith
    have hc : |({n ∈ I | Nat.ModEq q n c}.card : ℝ) -
        ((b : ℝ) - a) / q| ≤ 1 := by
      simpa [a, b, I, Finset.Ico_add_one_right_eq_Icc] using hinterval a b q c hab hq
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    calc
      _ = |(({n ∈ I | Nat.ModEq q n c}.card : ℝ) - ((b : ℝ) - a) / q) +
          (((b : ℝ) - a) - x) / q| := congrArg abs (by ring)
      _ ≤ |({n ∈ I | Nat.ModEq q n c}.card : ℝ) - ((b : ℝ) - a) / q| +
          |(((b : ℝ) - a) - x) / q| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add hc (by
        rw [abs_div, abs_of_pos hqR]
        exact (div_le_one hqR).mpr
          (hlen.trans (by exact_mod_cast (show 1 ≤ q from hq))))
      _ = 2 := by norm_num
  have hcoordW (d : ι → ℕ) (hd : d ∈ D) (i : ι) :
      Nat.Coprime (d i) W :=
    Nat.coprime_fintype_prod_left_iff.mp (hD d hd).2 i
  have hcross (d : ι → ℕ) (hd : d ∈ D) (e : ι → ℕ)
      (n : ℕ) (hnd : ∀ i, d i ∣ n + h i) (hne : ∀ i, e i ∣ n + h i) :
      ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) := by
    intro a b hab
    by_contra hc
    obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpa' := dvd_trans hpa (hnd a)
    have hpb' := dvd_trans hpb (hne b)
    have hdist : p ∣ Nat.dist (h a) (h b) := by
      rw [← Nat.dist_add_add_left n, Nat.dist]
      exact dvd_add (Nat.dvd_sub hpa' hpb') (Nat.dvd_sub hpb' hpa')
    have hpW := hcover a b (fun hh => hab (hinj hh)) p hp hdist
    exact (hp.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left hpa (hcoordW d hd a))) hpW
  have hcoord0 (d : ι → ℕ) (hd : d ∈ D) (i : ι) : d i ≠ 0 :=
    ((hD d hd).1.squarefree_of_dvd
      (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).ne_zero
  have hneg (m t n : ℕ) (hm : 0 < m) :
      Nat.ModEq m n (m - t % m) ↔ m ∣ n + t := by
    have hres : Nat.ModEq m (m - t % m + t) 0 := by
      have ht := (Nat.mod_modEq t m).add_left (m - t % m)
      rw [Nat.sub_add_cancel (Nat.mod_lt t hm).le] at ht
      exact ht.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m))
    constructor
    · intro hn
      exact Nat.modEq_zero_iff_dvd.mp ((hn.add_right t).trans hres)
    · intro hn
      exact Nat.ModEq.add_right_cancel' t
        ((Nat.modEq_zero_iff_dvd.mpr hn).trans hres.symm)
  have hcrt (d : ι → ℕ) (hd : d ∈ D) (e : ι → ℕ) (he : e ∈ D)
      (hc : ∀ i j : ι, i ≠ j → Nat.Coprime (d i) (e j)) :
      ∃ c : ℕ, ∀ n : ℕ,
        Nat.ModEq (W * ∏ i, Nat.lcm (d i) (e i)) n c ↔
          Nat.ModEq W n v ∧ (∀ i, d i ∣ n + h i) ∧
            (∀ i, e i ∣ n + h i) := by
    let s : Option ι → ℕ
      | none => W
      | some i => Nat.lcm (d i) (e i)
    let a : Option ι → ℕ
      | none => v
      | some i => Nat.lcm (d i) (e i) - h i % Nat.lcm (d i) (e i)
    let l := (Finset.univ : Finset (Option ι)).toList
    have hpos (i : ι) : 0 < Nat.lcm (d i) (e i) :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hcoord0 d hd i) (hcoord0 e he i))
    have hWs (i : ι) : Nat.Coprime W (s (some i)) := by
      change Nat.Coprime W (Nat.lcm (d i) (e i))
      exact Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul _ _)
        ((hcoordW d hd i).symm.mul_right (hcoordW e he i).symm)
    have hss (i j : ι) (hij : i ≠ j) :
        Nat.Coprime (s (some i)) (s (some j)) := by
      have h₁ : Nat.Coprime (d i) (d j * e j) :=
        (coprime_of_squarefree_fintype_prod d (hD d hd).1 hij).mul_right (hc i j hij)
      have h₂ : Nat.Coprime (e i) (d j * e j) :=
        ((hc j i hij.symm).symm).mul_right
          (coprime_of_squarefree_fintype_prod e (hD e he).1 hij)
      exact Nat.Coprime.of_dvd (Nat.lcm_dvd_mul _ _) (Nat.lcm_dvd_mul _ _)
        (h₁.mul_left h₂)
    have co : l.Pairwise (fun u z => Nat.Coprime (s u) (s z)) := by
      change ((Finset.univ : Finset (Option ι)).toList).Pairwise _
      refine ((Finset.univ : Finset (Option ι)).nodup_toList).pairwise_of_forall_ne ?_
      intro u hu z hz huz
      cases u with
      | none =>
        cases z with
        | none => exact (huz rfl).elim
        | some j => exact hWs j
      | some i =>
        cases z with
        | none => exact (hWs i).symm
        | some j => exact hss i j (by simpa using huz)
    let c : ℕ := Nat.chineseRemainderOfList a s l co
    have hprod : (l.map s).prod = W * ∏ i, Nat.lcm (d i) (e i) := by
      dsimp [l]
      rw [Finset.prod_map_toList, Fintype.prod_option]
    have hcrtOption (n : ℕ) :
        Nat.ModEq (W * ∏ i, Nat.lcm (d i) (e i)) n c ↔
          ∀ o : Option ι, Nat.ModEq (s o) n (a o) := by
      rw [← hprod]
      change Nat.ModEq (l.map s).prod n
        (Nat.chineseRemainderOfList a s l co : ℕ) ↔ _
      constructor
      · intro hn o
        have ho : o ∈ l := by simp [l]
        exact ((Nat.modEq_list_map_prod_iff co).mp hn o ho).trans
          ((Nat.chineseRemainderOfList a s l co).property o ho)
      · intro hn
        exact Nat.chineseRemainderOfList_modEq_unique a s l co
          (fun o _ => hn o)
    refine ⟨c, ?_⟩
    intro n
    rw [hcrtOption]
    constructor
    · intro hn
      refine ⟨hn none, ?_, ?_⟩
      · intro i
        exact (Nat.lcm_dvd_iff.mp ((hneg _ _ _ (hpos i)).mp (hn (some i)))).1
      · intro i
        exact (Nat.lcm_dvd_iff.mp ((hneg _ _ _ (hpos i)).mp (hn (some i)))).2
    · rintro ⟨hn, hdn, hen⟩ o
      cases o with
      | none => exact hn
      | some i =>
        exact (hneg _ _ _ (hpos i)).mpr (Nat.lcm_dvd (hdn i) (hen i))
  let C (d e : ι → ℕ) :=
    {n ∈ I | Nat.ModEq W n v ∧ (∀ i, d i ∣ n + h i) ∧
      (∀ i, e i ∣ n + h i)}.card
  have hcount (d : ι → ℕ) (hd : d ∈ D) (e : ι → ℕ) (he : e ∈ D)
      (hc : ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b)) :
      |(C d e : ℝ) - x / ((W * ∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)| ≤ 2 := by
    obtain ⟨c, hclass⟩ := hcrt d hd e he hc
    have hq : 0 < W * ∏ i, Nat.lcm (d i) (e i) := by
      apply Nat.mul_pos hW
      exact Finset.prod_pos fun i _ =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hcoord0 d hd i) (hcoord0 e he i))
    simpa only [C, ← hclass] using hrealcount _ c hq
  have hexpand :
      (∑ n ∈ I, if Nat.ModEq W n v then
        (∑ d ∈ D, if ∀ i, d i ∣ n + h i then lam d else 0) ^ 2 else 0) =
      ∑ d ∈ D, ∑ e ∈ D, (C d e : ℝ) * (lam d * lam e) := by
    calc
      _ = ∑ n ∈ I, ∑ d ∈ D, ∑ e ∈ D,
          if Nat.ModEq W n v ∧ (∀ i, d i ∣ n + h i) ∧
            (∀ i, e i ∣ n + h i) then lam d * lam e else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        by_cases hn : Nat.ModEq W n v
        · simp only [hn, ite_true, pow_two, Finset.sum_mul_sum]
          simp only [ite_mul, mul_ite, mul_zero, zero_mul, ← ite_and, true_and, and_comm]
        · simp [hn]
      _ = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ I,
          if Nat.ModEq W n v ∧ (∀ i, d i ∣ n + h i) ∧
            (∀ i, e i ∣ n + h i) then lam d * lam e else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpair (d : ι → ℕ) (hd : d ∈ D) (e : ι → ℕ) (he : e ∈ D) :
      |(C d e : ℝ) * (lam d * lam e) - x / (W : ℝ) *
        (if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then
          lam d * lam e / (∏ i, (Nat.lcm (d i) (e i) : ℝ)) else 0)| ≤
      2 * (if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then
        |lam d * lam e| else 0) := by
    by_cases hc : ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b)
    · simp only [ite_eq_left hc]
      have hf :
          (C d e : ℝ) * (lam d * lam e) - x / (W : ℝ) *
            (lam d * lam e / (∏ i, (Nat.lcm (d i) (e i) : ℝ))) =
          ((C d e : ℝ) - x / ((W * ∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)) *
            (lam d * lam e) := by
        push_cast
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      rw [hf, abs_mul]
      exact mul_le_mul_of_nonneg_right (hcount d hd e he hc) (abs_nonneg _)
    · have hz : C d e = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          (fun n _ hn => hc (hcross d hd e n hn.2.1 hn.2.2)))
      simp [hc, hz]
  change |(∑ n ∈ I, if Nat.ModEq W n v then
      (∑ d ∈ D, if ∀ i, d i ∣ n + h i then lam d else 0) ^ 2 else 0) -
      x / (W : ℝ) * _| ≤ _
  rw [hexpand, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D,
        |(C d e : ℝ) * (lam d * lam e) - x / (W : ℝ) *
          (if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then
            lam d * lam e / (∏ i, (Nat.lcm (d i) (e i) : ℝ)) else 0)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d ∈ D, ∑ e ∈ D,
        2 * (if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then
          |lam d * lam e| else 0) :=
      Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hpair d hd e he

open Classical in
theorem div_prod_lcm_eq_sum_totient_mul
    {ι : Type*} [Fintype ι] (E : Finset (ι → ℕ)) (d e : ι → ℕ)
    (hd : ∀ i, 0 < d i)
    (hE : ∀ u : ι → ℕ, (∀ i, u i ∣ d i) → u ∈ E)
    (a b : ℝ) :
    a * b / (∏ i, (Nat.lcm (d i) (e i) : ℝ)) =
      ∑ u ∈ E, if (∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i) then
        (∏ i, ((u i).totient : ℝ)) *
          (a / (∏ i, (d i : ℝ))) * (b / (∏ i, (e i : ℝ)))
      else 0 := by
  have hbox :
      E.filter (fun u => (∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i)) =
        Fintype.piFinset (fun i => (Nat.gcd (d i) (e i)).divisors) := by
    ext u
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hud, hue⟩ i
      exact ⟨Nat.dvd_gcd (hud i) (hue i), (Nat.gcd_pos_of_pos_left (e i) (hd i)).ne'⟩
    · intro hu
      have hud : ∀ i, u i ∣ d i := fun i => (Nat.dvd_gcd_iff.mp (hu i).1).1
      exact ⟨hE u hud, hud, fun i => (Nat.dvd_gcd_iff.mp (hu i).1).2⟩
  have hphisum :
      (∑ u ∈ E, if (∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i) then
        (∏ i, ((u i).totient : ℝ)) else 0) = ∏ i, (Nat.gcd (d i) (e i) : ℝ) := by
    rw [← Finset.sum_filter, hbox,
      ← Finset.prod_univ_sum (fun i => (Nat.gcd (d i) (e i)).divisors)
        (fun _ n => (n.totient : ℝ))]
    apply Finset.prod_congr rfl
    intro i hi
    exact_mod_cast Nat.sum_totient (Nat.gcd (d i) (e i))
  have hG : (∏ i, (Nat.gcd (d i) (e i) : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact_mod_cast (Nat.gcd_pos_of_pos_left (e i) (hd i)).ne'
  have hprod :
      (∏ i, (Nat.gcd (d i) (e i) : ℝ)) * (∏ i, (Nat.lcm (d i) (e i) : ℝ)) =
        (∏ i, (d i : ℝ)) * (∏ i, (e i : ℝ)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact_mod_cast Nat.gcd_mul_lcm (d i) (e i)
  calc
    _ = (∏ i, (Nat.gcd (d i) (e i) : ℝ)) * (a * b) /
        ((∏ i, (Nat.gcd (d i) (e i) : ℝ)) * (∏ i, (Nat.lcm (d i) (e i) : ℝ))) :=
      (mul_div_mul_left _ _ hG).symm
    _ = (∏ i, (Nat.gcd (d i) (e i) : ℝ)) *
        (a / (∏ i, (d i : ℝ))) * (b / (∏ i, (e i : ℝ))) := by
      rw [hprod]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [← hphisum]
      simp only [Finset.sum_mul, ite_mul, zero_mul]

open Classical in
theorem selberg_unrestricted_lcm_diagonal
    {ι : Type*} [Fintype ι] (y : (ι → ℕ) →₀ ℝ)
    (hy : ∀ r ∈ y.support, Squarefree (∏ i, r i)) :
    let D := y.support.biUnion
      (fun r => Fintype.piFinset (fun i => (r i).divisors))
    (∑ d ∈ D, ∑ e ∈ D,
      selbergCoefficient y d * selbergCoefficient y e /
        (∏ i, (Nat.lcm (d i) (e i) : ℝ))) =
      y.sum (fun r yr => yr ^ 2 / (∏ i, ((r i).totient : ℝ))) := by
  intro D
  let A (d : ι → ℕ) : ℝ :=
    selbergCoefficient y d / (∏ i, (d i : ℝ))
  let Φ (u : ι → ℕ) : ℝ := ∏ i, ((u i).totient : ℝ)
  have hsf (d : ι → ℕ) (hd : d ∈ D) : Squarefree (∏ i, d i) := by
    obtain ⟨r, hr, hdr⟩ := Finset.mem_biUnion.mp hd
    exact (hy r hr).squarefree_of_dvd
      (Finset.prod_dvd_prod_of_dvd d r fun i _ =>
        Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hdr i))
  have hpos (d : ι → ℕ) (hd : d ∈ D) (i : ι) : 0 < d i :=
    ((hsf d hd).squarefree_of_dvd
      (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).ne_zero.bot_lt
  have hdown (d : ι → ℕ) (hd : d ∈ D)
      (u : ι → ℕ) (hu : ∀ i, u i ∣ d i) : u ∈ D := by
    obtain ⟨r, hr, hdr⟩ := Finset.mem_biUnion.mp hd
    refine Finset.mem_biUnion.mpr ⟨r, hr, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    have hri := Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hdr i)
    exact Nat.mem_divisors.mpr ⟨(hu i).trans hri.1, hri.2⟩
  have hsD : y.support ⊆ D := by
    intro r hr
    refine Finset.mem_biUnion.mpr ⟨r, hr, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    exact Nat.mem_divisors.mpr ⟨dvd_rfl,
      ((hy r hr).squarefree_of_dvd
        (Finset.dvd_prod_of_mem r (Finset.mem_univ i))).ne_zero⟩
  have hkernel (d : ι → ℕ) (hd : d ∈ D) (e : ι → ℕ) :
      selbergCoefficient y d * selbergCoefficient y e /
          (∏ i, (Nat.lcm (d i) (e i) : ℝ)) =
      ∑ u ∈ D,
        if (∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i) then
          Φ u * A d * A e else 0 :=
    div_prod_lcm_eq_sum_totient_mul D d e (hpos d hd)
      (fun u hu => hdown d hd u hu) (selbergCoefficient y d) (selbergCoefficient y e)
  have hdiag (u : ι → ℕ) (hu : u ∈ D) :
      Φ u * (∑ d ∈ D, if ∀ i, u i ∣ d i then A d else 0) ^ 2 =
      y u ^ 2 / Φ u := by
    have hφ : Φ u ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      exact_mod_cast (Nat.totient_pos.mpr (hpos u hu i)).ne'
    have hμ : (ArithmeticFunction.moebius (∏ i, u i) : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hsf u hu)
    have hinv := selberg_forward_inverse y hy u
    change (ArithmeticFunction.moebius (∏ i, u i) : ℝ) * Φ u *
      (∑ d ∈ D, if ∀ i, u i ∣ d i then A d else 0) = y u at hinv
    have hsquare := congrArg (fun z : ℝ => z ^ (2 : ℕ)) hinv
    simp only [mul_pow, hμ, one_mul] at hsquare
    apply (eq_div_iff hφ).mpr
    linear_combination hsquare
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ u ∈ D,
        if (∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i) then
          Φ u * A d * A e else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      exact Finset.sum_congr rfl (fun e _ => hkernel d hd e)
    _ = ∑ u ∈ D, ∑ d ∈ D, ∑ e ∈ D,
        if (∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i) then
          Φ u * A d * A e else 0 := by
      rw [eq_comm, Finset.sum_comm,
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    _ = ∑ u ∈ D,
        Φ u * (∑ d ∈ D, if ∀ i, u i ∣ d i then A d else 0) ^ 2 := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum,
        mul_ite, ite_mul, mul_zero, zero_mul, ← ite_and, and_comm, mul_assoc]
    _ = ∑ u ∈ D, y u ^ 2 / Φ u := Finset.sum_congr rfl hdiag
    _ = y.sum (fun r yr => yr ^ 2 / (∏ i, ((r i).totient : ℝ))) := by
      rw [Finsupp.sum]
      exact (Finset.sum_subset hsD (fun r _ hnot => by
        simp [Φ, Finsupp.notMem_support_iff.mp hnot])).symm

open Classical in
theorem selberg_cross_correction_le
    {ι : Type*} [Fintype ι] (y : (ι → ℕ) →₀ ℝ)
    (L W D₀ : ℕ) (B : ℝ) (hD₀ : 0 < D₀)
    (hsmall : gap186Primorial D₀ ∣ W)
    (hy : ∀ r ∈ y.support,
      Squarefree (∏ i, r i) ∧
        Nat.Coprime (∏ i, r i) W ∧ (∏ i, r i) ≤ L)
    (hB : ∀ r, |y r| ≤ B) :
    let D := y.support.biUnion
      (fun r => Fintype.piFinset (fun i => (r i).divisors))
    let k := Fintype.card ι
    let K := k * (k - 1)
    let M : ℝ := ∑ n ∈ Finset.Icc 1 L,
      if Squarefree n ∧ Nat.Coprime n W then 1 / (n.totient : ℝ) else 0
    |∑ d ∈ D, ∑ e ∈ D,
      if ¬ (∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b)) then
        selbergCoefficient y d * selbergCoefficient y e /
          (∏ i, (Nat.lcm (d i) (e i) : ℝ))
      else 0| ≤
      B ^ 2 *
        ((8 * Real.exp 8 / (D₀ : ℝ)) * (K : ℝ) *
          (Real.exp 8) ^ (K - 1)) * M ^ k := by
  intro D k K M
  let Q : ℕ := L + 1
  let J : Finset (ι × ι) := (Finset.univ : Finset ι).offDiag
  let E : Finset (ι → ℕ) := Fintype.piFinset (fun _ : ι => Finset.Icc 1 L)
  let T : Finset (J → ℕ) := Fintype.piFinset (fun _ : J => Finset.Icc 1 Q)
  let ones : J → ℕ := fun _ => 1
  let Phi (r : ι → ℕ) : ℝ := ∏ i, ((r i).totient : ℝ)
  let Psi (s : J → ℕ) : ℝ := ∏ ab : J, ((s ab).totient : ℝ)
  let crossMu (s : J → ℕ) : ℝ :=
    ∏ ab : J, (ArithmeticFunction.moebius (s ab) : ℝ)
  let A (d : ι → ℕ) : ℝ := selbergCoefficient y d / (∏ i, (d i : ℝ))
  let S (r : ι → ℕ) : ℝ :=
    ∑ d ∈ D, if ∀ i, r i ∣ d i then A d else 0
  let lower (f : J → ι) (u : ι → ℕ) (s : J → ℕ) : ι → ℕ :=
    fun i => Nat.lcm (u i) ((Finset.univ.filter (fun ab : J => f ab = i)).lcm s)
  let left := lower (fun ab : J => ab.1.1)
  let right := lower (fun ab : J => ab.1.2)
  let F (s : J → ℕ) : ℝ :=
    crossMu s * ∑ u ∈ E, Phi u * S (left u s) * S (right u s)
  have hrootmem (r : ι → ℕ) (hr : r ∈ y.support)
      (d : ι → ℕ) (hdr : ∀ i, d i ∣ r i) : d ∈ D := by
    refine Finset.mem_biUnion.mpr ⟨r, hr, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    exact Nat.mem_divisors.mpr ⟨hdr i,
      ((hy r hr).1.squarefree_of_dvd
        (Finset.dvd_prod_of_mem r (Finset.mem_univ i))).ne_zero⟩
  have hsD : y.support ⊆ D := fun r hr => hrootmem r hr r (fun _ => dvd_rfl)
  have hdown (d : ι → ℕ) (hd : d ∈ D)
      (r : ι → ℕ) (hrd : ∀ i, r i ∣ d i) : r ∈ D := by
    obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp hd
    exact hrootmem t ht r fun i =>
      (hrd i).trans (Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hdt i))
  have hdata (d : ι → ℕ) (hd : d ∈ D) :
      Squarefree (∏ i, d i) ∧
        Nat.Coprime (∏ i, d i) W ∧ (∏ i, d i) ≤ L := by
    obtain ⟨r, hr, hdr⟩ := Finset.mem_biUnion.mp hd
    have hdiv : (∏ i, d i) ∣ ∏ i, r i :=
      Finset.prod_dvd_prod_of_dvd d r fun i _ =>
        Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hdr i)
    exact ⟨(hy r hr).1.squarefree_of_dvd hdiv,
      Nat.Coprime.of_dvd_left hdiv (hy r hr).2.1,
      (Nat.le_of_dvd (hy r hr).1.ne_zero.bot_lt hdiv).trans (hy r hr).2.2⟩
  have hDE : D ⊆ E := by
    intro d hd
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hcoord := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    exact ⟨((hdata d hd).1.squarefree_of_dvd hcoord).ne_zero.bot_lt,
      (Nat.le_of_dvd (hdata d hd).1.ne_zero.bot_lt hcoord).trans (hdata d hd).2.2⟩
  have hysumE (d : ι → ℕ) :
      y.sum (fun r yr => if ∀ i, d i ∣ r i then yr / Phi r else 0) =
      ∑ r ∈ E, if (∏ i, r i) ≤ L ∧ (∀ i, d i ∣ r i) then
        y r / Phi r else 0 := by
    rw [Finsupp.sum]
    calc
      _ = ∑ r ∈ y.support,
          if (∏ i, r i) ≤ L ∧ (∀ i, d i ∣ r i) then y r / Phi r else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(hy r hr).2.2]
      _ = _ := by
        apply Finset.sum_subset (hsD.trans hDE)
        intro r hr hnot
        simp [Finsupp.notMem_support_iff.mp hnot]
  have hEsumzero (d : ι → ℕ) (hd : d ∉ D) :
      (∑ r ∈ E, if (∏ i, r i) ≤ L ∧ (∀ i, d i ∣ r i) then
        y r / Phi r else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    by_cases hyr : r ∈ y.support
    · exact ite_eq_right (fun h => hd (hrootmem r hyr d h.2))
    · simp [Finsupp.notMem_support_iff.mp hyr]
  have hcoef (d : ι → ℕ) :
      selbergCoefficient y d =
        if Nat.Coprime (∏ i, d i) W then
          (∏ i, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ)) *
            ∑ r ∈ E, if (∏ i, r i) ≤ L ∧ (∀ i, d i ∣ r i) then
              y r / Phi r else 0
        else 0 := by
    rw [selbergCoefficient_eq_prod y (fun r hr => (hy r hr).1) d, hysumE d]
    by_cases hd : d ∈ D
    · rw [ite_eq_left (hdata d hd).2.1]
    · simp [hEsumzero d hd]
  have hzero (d : ι → ℕ) (hd : d ∉ D) : selbergCoefficient y d = 0 := by
    rw [hcoef d]
    simp [hEsumzero d hd]
  have hS (r : ι → ℕ) :
      S r = (ArithmeticFunction.moebius (∏ i, r i) : ℝ) * y r / Phi r := by
    by_cases hr : r ∈ D
    · have hφ : Phi r ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i hi
        have hri := ((hdata r hr).1.squarefree_of_dvd
          (Finset.dvd_prod_of_mem r hi)).ne_zero
        exact_mod_cast (Nat.totient_pos.mpr hri.bot_lt).ne'
      have hμ : (ArithmeticFunction.moebius (∏ i, r i) : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hdata r hr).1
      have hinv := selberg_forward_inverse y (fun u hu => (hy u hu).1) r
      change (ArithmeticFunction.moebius (∏ i, r i) : ℝ) * Phi r * S r = y r at hinv
      apply (eq_div_iff hφ).mpr
      calc
        S r * Phi r = (ArithmeticFunction.moebius (∏ i, r i) : ℝ) ^ 2 *
            (S r * Phi r) := by rw [hμ, one_mul]
        _ = (ArithmeticFunction.moebius (∏ i, r i) : ℝ) *
            ((ArithmeticFunction.moebius (∏ i, r i) : ℝ) * Phi r * S r) := by ring
        _ = _ := by rw [hinv]
    · have hyr : y r = 0 :=
        Finsupp.notMem_support_iff.mp (fun hrs => hr (hsD hrs))
      have hSr : S r = 0 := by
        dsimp only [S]
        apply Finset.sum_eq_zero
        intro d hd
        exact ite_eq_right (fun hrd => hr (hdown d hd r hrd))
      simp [hSr, hyr]
  have hSE (r : ι → ℕ) :
      (∑ d ∈ E, if ∀ i, r i ∣ d i then A d else 0) = S r := by
    dsimp only [S]
    symm
    apply Finset.sum_subset hDE
    intro d hd hnot
    simp [A, hzero d hnot]
  have hcoordE (d : ι → ℕ) (hd : d ∈ E) (i : ι) : 1 ≤ d i ∧ d i ≤ L :=
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd i)
  let theta (d e : ι → ℕ) : ℝ :=
    selbergCoefficient y d * selbergCoefficient y e /
      (∏ i, (Nat.lcm (d i) (e i) : ℝ))
  have hkernel (d : ι → ℕ) (hd : d ∈ E) (e : ι → ℕ) :
      theta d e = ∑ u ∈ E,
        if (∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i) then
          Phi u * A d * A e else 0 := by
    refine div_prod_lcm_eq_sum_totient_mul E d e (fun i => (hcoordE d hd i).1) ?_
      (selbergCoefficient y d) (selbergCoefficient y e)
    intro u hu
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_Icc.mpr
      ⟨(ne_zero_of_dvd_ne_zero (Nat.ne_of_gt (hcoordE d hd i).1) (hu i)).bot_lt,
        (Nat.le_of_dvd (hcoordE d hd i).1 (hu i)).trans (hcoordE d hd i).2⟩
  have hcrossBox (d : ι → ℕ) (hd : d ∈ E) (e : ι → ℕ) :
      T.filter (fun s => ∀ ab : J, s ab ∣ d ab.1.1 ∧ s ab ∣ e ab.1.2) =
        Fintype.piFinset (fun ab : J => (Nat.gcd (d ab.1.1) (e ab.1.2)).divisors) := by
    ext s
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hs⟩ ab
      exact ⟨Nat.dvd_gcd (hs ab).1 (hs ab).2,
        (Nat.gcd_pos_of_pos_left (e ab.1.2) (hcoordE d hd ab.1.1).1).ne'⟩
    · intro hs
      have hdiv := fun ab => Nat.dvd_gcd_iff.mp (hs ab).1
      refine ⟨?_, hdiv⟩
      apply Fintype.mem_piFinset.mpr
      intro ab
      apply Finset.mem_Icc.mpr
      refine ⟨(ne_zero_of_dvd_ne_zero
        (Nat.ne_of_gt (hcoordE d hd ab.1.1).1) (hdiv ab).1).bot_lt, ?_⟩
      exact ((Nat.le_of_dvd (hcoordE d hd ab.1.1).1 (hdiv ab).1).trans
        (hcoordE d hd ab.1.1).2).trans (Nat.le_succ L)
  have hmuSum (a b : ℕ) :
      (∑ n ∈ (Nat.gcd a b).divisors, (ArithmeticFunction.moebius n : ℝ)) =
        if Nat.Coprime a b then 1 else 0 := by
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.intCoe_apply, Nat.coprime_iff_gcd_eq_one] using
      congrArg (fun f : ArithmeticFunction ℝ => f (Nat.gcd a b))
        (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  have hmobius (d : ι → ℕ) (hd : d ∈ E) (e : ι → ℕ) :
      (∑ s ∈ T, if ∀ ab : J, s ab ∣ d ab.1.1 ∧ s ab ∣ e ab.1.2 then
        crossMu s else 0) =
      if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then 1 else 0 := by
    rw [← Finset.sum_filter, hcrossBox d hd e]
    dsimp only [crossMu]
    rw [← Finset.prod_univ_sum
      (fun ab : J => (Nat.gcd (d ab.1.1) (e ab.1.2)).divisors)
      (fun _ n => (ArithmeticFunction.moebius n : ℝ))]
    simp_rw [hmuSum]
    rw [Fintype.prod_ite_zero]
    simp only [Finset.prod_const_one]
    congr 1
    apply propext
    constructor
    · intro hs a b hab
      exact hs ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩⟩
    · intro hs ab
      exact hs _ _ (Finset.mem_offDiag.mp ab.2).2.2
  have hLower (f : J → ι) (u : ι → ℕ) (s : J → ℕ) (d : ι → ℕ) :
      (∀ i, lower f u s i ∣ d i) ↔
        (∀ i, u i ∣ d i) ∧ (∀ ab : J, s ab ∣ d (f ab)) := by
    simp only [lower, Nat.lcm_dvd_iff, Finset.lcm_dvd_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨fun i => (h i).1, fun ab => (h (f ab)).2 ab rfl⟩
    · rintro ⟨hu, hs⟩ i
      refine ⟨hu i, ?_⟩
      intro ab hab
      simpa only [hab] using hs ab
  have hLowerPair (u : ι → ℕ) (s : J → ℕ) (d e : ι → ℕ) :
      ((∀ i, left u s i ∣ d i) ∧ (∀ i, right u s i ∣ e i)) ↔
        (∀ ab : J, s ab ∣ d ab.1.1 ∧ s ab ∣ e ab.1.2) ∧
          ((∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i)) := by
    dsimp only [left, right]
    simp only [hLower, forall_and, and_assoc, and_left_comm, and_comm]
  let term (s : J → ℕ) (u d e : ι → ℕ) : ℝ :=
    crossMu s * Phi u *
      (if ∀ i, left u s i ∣ d i then A d else 0) *
      (if ∀ i, right u s i ∣ e i then A e else 0)
  have hterm (s : J → ℕ) (u d e : ι → ℕ) :
      term s u d e =
        (if ∀ ab : J, s ab ∣ d ab.1.1 ∧ s ab ∣ e ab.1.2 then crossMu s else 0) *
          (if (∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i) then Phi u * A d * A e else 0) := by
    have hh :
        ((∀ i, right u s i ∣ e i) ∧ (∀ i, left u s i ∣ d i)) ↔
          (((∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i)) ∧
            (∀ ab : J, s ab ∣ d ab.1.1 ∧ s ab ∣ e ab.1.2)) :=
      and_comm.trans ((hLowerPair u s d e).trans and_comm)
    simp only [term, mul_ite, ite_mul, mul_zero, zero_mul, ← ite_and, hh]
    split_ifs <;> ring
  have hpair (d : ι → ℕ) (hd : d ∈ E) (e : ι → ℕ) :
      (if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then theta d e else 0) =
        ∑ s ∈ T, ∑ u ∈ E, term s u d e := by
    simp_rw [hterm]
    simp only [← Finset.mul_sum]
    rw [← hkernel d hd e, ← Finset.sum_mul, hmobius d hd e]
    split_ifs <;> simp
  have hgood :
      (∑ d ∈ E, ∑ e ∈ E,
        if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then theta d e else 0) =
        ∑ s ∈ T, F s := by
    calc
      _ = ∑ d ∈ E, ∑ e ∈ E, ∑ s ∈ T, ∑ u ∈ E, term s u d e := by
        apply Finset.sum_congr rfl
        intro d hd
        exact Finset.sum_congr rfl (fun e _ => hpair d hd e)
      _ = ∑ s ∈ T, ∑ u ∈ E, ∑ d ∈ E, ∑ e ∈ E, term s u d e := by
        simp_rw [show ∀ d : ι → ℕ,
          (∑ e ∈ E, ∑ s ∈ T, ∑ u ∈ E, term s u d e) =
          ∑ s ∈ T, ∑ e ∈ E, ∑ u ∈ E, term s u d e from
            fun _ => Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s hs
        simp_rw [show ∀ d : ι → ℕ,
          (∑ e ∈ E, ∑ u ∈ E, term s u d e) =
          ∑ u ∈ E, ∑ e ∈ E, term s u d e from fun _ => Finset.sum_comm]
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s hs
        dsimp only [F]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        rw [← hSE (left u s), ← hSE (right u s)]
        simp only [term, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
  have hall : (∑ d ∈ E, ∑ e ∈ E, theta d e) =
      ∑ u ∈ E, Phi u * S u ^ 2 := by
    calc
      _ = ∑ d ∈ E, ∑ e ∈ E, ∑ u ∈ E,
          if (∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i) then Phi u * A d * A e else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        exact Finset.sum_congr rfl (fun e _ => hkernel d hd e)
      _ = ∑ u ∈ E, ∑ d ∈ E, ∑ e ∈ E,
          if (∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i) then Phi u * A d * A e else 0 := by
        rw [eq_comm, Finset.sum_comm,
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [← hSE u, pow_two, Finset.sum_mul_sum]
        simp only [Finset.mul_sum,
          mul_ite, ite_mul, mul_zero, zero_mul, ← ite_and, and_comm, mul_assoc]
  have honeT : ones ∈ T := by simp [T, ones, Q]
  have hLowerOne (f : J → ι) (u : ι → ℕ) : lower f u ones = u := by
    funext i
    have hrow : (Finset.univ.filter (fun ab : J => f ab = i)).lcm ones = 1 :=
      Nat.eq_one_of_dvd_one (Finset.lcm_dvd fun _ _ => dvd_rfl)
    simp only [lower, hrow, Nat.lcm_one_right]
  have hFone : F ones = ∑ d ∈ E, ∑ e ∈ E, theta d e := by
    rw [hall]
    dsimp only [F, left, right]
    simp only [hLowerOne, crossMu, ones, ArithmeticFunction.moebius_apply_one,
      Int.cast_one, Finset.prod_const_one, one_mul, pow_two, mul_assoc]
  have hbadE :
      (∑ d ∈ E, ∑ e ∈ E,
        if ¬ (∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b)) then theta d e else 0) =
        -(∑ s ∈ T.erase ones, F s) := by
    have hsplit : (∑ d ∈ E, ∑ e ∈ E, theta d e) =
        (∑ d ∈ E, ∑ e ∈ E,
          if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then theta d e else 0) +
        (∑ d ∈ E, ∑ e ∈ E,
          if ¬ (∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b)) then theta d e else 0) := by
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_filter, Finset.sum_filter_add_sum_filter_not]
    have ht := Finset.sum_erase_add (s := T) (f := F) honeT
    rw [hgood, ← hFone] at hsplit
    linarith
  have hbadD :
      (∑ d ∈ D, ∑ e ∈ D,
        if ¬ (∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b)) then theta d e else 0) =
        -(∑ s ∈ T.erase ones, F s) := by
    rw [← hbadE]
    calc
      _ = ∑ d ∈ D, ∑ e ∈ E,
          if ¬ (∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b)) then theta d e else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        apply Finset.sum_subset hDE
        intro e he hnot
        simp [theta, hzero e hnot]
      _ = _ := by
        apply Finset.sum_subset hDE
        intro d hd hnot
        simp [theta, hzero d hnot]
  let fiber (f : J → ι) (i : ι) : Finset J := Finset.univ.filter (fun ab => f ab = i)
  have huLower (f : J → ι) (u : ι → ℕ) (s : J → ℕ) (i : ι) :
      u i ∣ lower f u s i := Nat.dvd_lcm_left _ _
  have hsLower (f : J → ι) (u : ι → ℕ) (s : J → ℕ) (ab : J) :
      s ab ∣ lower f u s (f ab) := by
    apply dvd_trans ?_ (Nat.dvd_lcm_right _ _)
    exact Finset.dvd_lcm (by simp)
  have hstar (u : ι → ℕ) (s : J → ℕ)
      (hl : y (left u s) ≠ 0) (hr : y (right u s) ≠ 0) :
      (∀ ab : J, Nat.Coprime (s ab) (u ab.1.1) ∧ Nat.Coprime (s ab) (u ab.1.2)) ∧
        (∀ ab cd : J, ab ≠ cd → (ab.1.1 = cd.1.1 ∨ ab.1.2 = cd.1.2) →
          Nat.Coprime (s ab) (s cd)) := by
    have hlSF := (hy _ (Finsupp.mem_support_iff.mpr hl)).1
    have hrSF := (hy _ (Finsupp.mem_support_iff.mpr hr)).1
    constructor
    · intro ab
      have hab : ab.1.1 ≠ ab.1.2 := (Finset.mem_offDiag.mp ab.2).2.2
      exact ⟨Nat.Coprime.of_dvd
        (hsLower (fun ab : J => ab.1.2) u s ab)
        (huLower (fun ab : J => ab.1.2) u s ab.1.1)
        (coprime_of_squarefree_fintype_prod _ hrSF hab).symm,
        Nat.Coprime.of_dvd
          (hsLower (fun ab : J => ab.1.1) u s ab)
          (huLower (fun ab : J => ab.1.1) u s ab.1.2)
          (coprime_of_squarefree_fintype_prod _ hlSF hab)⟩
    · intro ab cd habcd hshared
      rcases hshared with hfirst | hsecond
      · have hne : ab.1.2 ≠ cd.1.2 :=
          fun h => habcd (Subtype.ext (Prod.ext hfirst h))
        exact Nat.Coprime.of_dvd
          (hsLower (fun ab : J => ab.1.2) u s ab)
          (hsLower (fun ab : J => ab.1.2) u s cd)
          (coprime_of_squarefree_fintype_prod _ hrSF hne)
      · have hne : ab.1.1 ≠ cd.1.1 :=
          fun h => habcd (Subtype.ext (Prod.ext h hsecond))
        exact Nat.Coprime.of_dvd
          (hsLower (fun ab : J => ab.1.1) u s ab)
          (hsLower (fun ab : J => ab.1.1) u s cd)
          (coprime_of_squarefree_fintype_prod _ hlSF hne)
  have hphiProd (t : Finset J) (s : J → ℕ)
      (ht : Set.Pairwise (t : Set J) (Function.onFun Nat.Coprime s)) :
      (∏ ab ∈ t, s ab).totient = ∏ ab ∈ t, (s ab).totient := by
    have hφ : ArithmeticFunction.IsMultiplicative
        (⟨Nat.totient, Nat.totient_zero⟩ : ArithmeticFunction ℕ) :=
      ⟨Nat.totient_one, fun {_ _} h => Nat.totient_mul h⟩
    exact ArithmeticFunction.IsMultiplicative.map_prod s hφ t ht
  have hfactor (f : J → ι) (u : ι → ℕ) (s : J → ℕ)
      (hend : ∀ ab, Nat.Coprime (s ab) (u (f ab)))
      (hrow : ∀ ab cd, ab ≠ cd → f ab = f cd → Nat.Coprime (s ab) (s cd)) :
      Phi (lower f u s) = Phi u * Psi s := by
    have hi (i : ι) :
        (lower f u s i).totient = (u i).totient * ∏ ab ∈ fiber f i, (s ab).totient := by
      have hp : Set.Pairwise (fiber f i : Set J) (Function.onFun Nat.Coprime s) := by
        intro ab hab cd hcd hne
        exact hrow ab cd hne ((Finset.mem_filter.mp hab).2.trans
          (Finset.mem_filter.mp hcd).2.symm)
      have hc : Nat.Coprime (u i) (∏ ab ∈ fiber f i, s ab) := by
        apply Nat.Coprime.prod_right
        intro ab hab
        simpa only [(Finset.mem_filter.mp hab).2] using (hend ab).symm
      change (Nat.lcm (u i) ((fiber f i).lcm s)).totient = _
      rw [Finset.lcm_eq_prod hp, hc.lcm_eq_mul, Nat.totient_mul hc, hphiProd _ _ hp]
    have hnat : (∏ i, (lower f u s i).totient) =
        (∏ i, (u i).totient) * ∏ ab, (s ab).totient := by
      simp_rw [hi]
      rw [Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_fiberwise Finset.univ f (fun ab : J => (s ab).totient)
    dsimp only [Phi, Psi]
    exact_mod_cast hnat
  let P : Finset ℕ := (Finset.Icc (D₀ + 1) Q).filter Nat.Prime
  let V : Finset ℕ := insert 1
    ((Finset.Icc 2 Q).filter (fun n => Squarefree n ∧ n.primeFactors ⊆ P))
  let Tr : Finset (J → ℕ) := Fintype.piFinset (fun _ : J => V)
  let C : Finset (ι → ℕ) := Fintype.piFinset
    (fun _ : ι => (Finset.Icc 1 L).filter (fun n => Squarefree n ∧ Nat.Coprime n W))
  have hroughValue (n : ℕ) (hn : Squarefree n) (hc : Nat.Coprime n W)
      (hbound : n ≤ Q) : n ∈ V := by
    by_cases hn1 : n = 1
    · simp [V, hn1]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by have := hn.ne_zero; omega, hbound⟩, hn, ?_⟩
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hlarge : D₀ < p := by
      by_contra h
      have hpW : p ∣ W :=
        (hpprime.dvd_primorial_iff.mpr (Nat.le_of_not_gt h)).trans hsmall
      exact (hpprime.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpdvd hc)) hpW
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hlarge, (Nat.le_of_dvd hn.ne_zero.bot_lt hpdvd).trans hbound⟩,
        hpprime⟩
  have hTr (u : ι → ℕ) (s : J → ℕ) (hl : y (left u s) ≠ 0) : s ∈ Tr := by
    have hr := hy _ (Finsupp.mem_support_iff.mpr hl)
    apply Fintype.mem_piFinset.mpr
    intro ab
    have hdiv : s ab ∣ ∏ i, left u s i :=
      (hsLower (fun ab : J => ab.1.1) u s ab).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
    exact hroughValue _ (hr.1.squarefree_of_dvd hdiv)
      (Nat.Coprime.of_dvd_left hdiv hr.2.1)
      (((Nat.le_of_dvd hr.1.ne_zero.bot_lt hdiv).trans hr.2.2).trans (Nat.le_succ L))
  have hC (u : ι → ℕ) (s : J → ℕ) (hl : y (left u s) ≠ 0) : u ∈ C := by
    have hr := hy _ (Finsupp.mem_support_iff.mpr hl)
    apply Fintype.mem_piFinset.mpr
    intro i
    have hdiv : u i ∣ ∏ i, left u s i :=
      (huLower (fun ab : J => ab.1.1) u s i).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
    have hsf := hr.1.squarefree_of_dvd hdiv
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hsf.ne_zero.bot_lt,
        (Nat.le_of_dvd hr.1.ne_zero.bot_lt hdiv).trans hr.2.2⟩,
        hsf, Nat.Coprime.of_dvd_left hdiv hr.2.1⟩
  have hCE : C ⊆ E := by
    intro u hu
    exact Fintype.mem_piFinset.mpr fun i =>
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu i)).1
  have hTrT : Tr ⊆ T := by
    intro s hs
    apply Fintype.mem_piFinset.mpr
    intro ab
    have hv := Fintype.mem_piFinset.mp hs ab
    rcases Finset.mem_insert.mp hv with h1 | hn
    · simp [h1, Q]
    · have hq := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Icc.mpr ⟨by omega, hq.2⟩
  have hrestrict (s : J → ℕ) :
      F s = crossMu s * ∑ u ∈ C, Phi u * S (left u s) * S (right u s) := by
    dsimp only [F]
    congr 1
    symm
    apply Finset.sum_subset hCE
    intro u hu hnot
    have hl : y (left u s) = 0 := by
      by_contra h
      exact hnot (hC u s h)
    simp [hS, hl]
  have hrough : (∑ s ∈ T.erase ones, F s) = ∑ s ∈ Tr.erase ones, F s := by
    symm
    apply Finset.sum_subset
      (fun s hs => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs).1,
        hTrT (Finset.mem_erase.mp hs).2⟩)
    intro s hs hnot
    have hsnot : s ∉ Tr := fun h => hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs).1, h⟩)
    have hl (u : ι → ℕ) : y (left u s) = 0 := by
      by_contra h
      exact hsnot (hTr u s h)
    simp [F, hS, hl]
  have hB0 : 0 ≤ B := (abs_nonneg (y (fun _ => 0))).trans (hB _)
  have hPhi0 (r : ι → ℕ) : 0 ≤ Phi r := by dsimp [Phi]; positivity
  have hmu (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hSbound (r : ι → ℕ) : |S r| ≤ B / Phi r := by
    rw [hS, abs_div, abs_of_nonneg (hPhi0 r), abs_mul]
    apply div_le_div_of_nonneg_right _ (hPhi0 r)
    exact (mul_le_mul_of_nonneg_right (hmu _) (abs_nonneg _)).trans (by simpa using hB r)
  have hcrossMu (s : J → ℕ) : |crossMu s| ≤ 1 := by
    dsimp only [crossMu]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun ab _ => hmu (s ab))
  have hPhiPos (u : ι → ℕ) (hu : u ∈ C) : 0 < Phi u := by
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast Nat.totient_pos.mpr (hcoordE u (hCE hu) i).1
  have hPsiPos (s : J → ℕ) (hs : s ∈ Tr) : 0 < Psi s := by
    apply Finset.prod_pos
    intro ab hab
    exact_mod_cast Nat.totient_pos.mpr
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hTrT hs) ab)).1
  have hmajor (u : ι → ℕ) (hu : u ∈ C) (s : J → ℕ) (hs : s ∈ Tr) :
      |Phi u * S (left u s) * S (right u s)| ≤ B ^ 2 / (Phi u * Psi s ^ 2) := by
    by_cases hl : y (left u s) = 0
    · simp only [hS, hl, mul_zero, zero_div, zero_mul, abs_zero]
      exact div_nonneg (sq_nonneg B) (mul_nonneg (hPhi0 u) (sq_nonneg _))
    by_cases hr : y (right u s) = 0
    · simp only [hS, hr, mul_zero, zero_div, abs_zero]
      exact div_nonneg (sq_nonneg B) (mul_nonneg (hPhi0 u) (sq_nonneg _))
    have hst := hstar u s hl hr
    have hleft : Phi (left u s) = Phi u * Psi s :=
      hfactor (fun ab : J => ab.1.1) u s (fun ab => (hst.1 ab).1)
        (fun ab cd hne h => hst.2 ab cd hne (Or.inl h))
    have hright : Phi (right u s) = Phi u * Psi s :=
      hfactor (fun ab : J => ab.1.2) u s (fun ab => (hst.1 ab).2)
        (fun ab cd hne h => hst.2 ab cd hne (Or.inr h))
    calc
      _ = Phi u * |S (left u s)| * |S (right u s)| := by
        rw [abs_mul, abs_mul, abs_of_pos (hPhiPos u hu)]
      _ ≤ Phi u * (B / Phi (left u s)) * (B / Phi (right u s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hSbound _) (hPhi0 u)) (hSbound _)
          (abs_nonneg _) (mul_nonneg (hPhi0 u) (div_nonneg hB0 (hPhi0 _)))
      _ = _ := by
        rw [hleft, hright]
        field_simp [(hPhiPos u hu).ne', (hPsiPos s hs).ne']
  have hFbound (s : J → ℕ) (hs : s ∈ Tr) :
      |F s| ≤ B ^ 2 * (1 / Psi s ^ 2) * (∑ u ∈ C, 1 / Phi u) := by
    rw [hrestrict, Finset.mul_sum]
    calc
      _ ≤ ∑ u ∈ C, |crossMu s * (Phi u * S (left u s) * S (right u s))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ C, B ^ 2 / (Phi u * Psi s ^ 2) := by
        apply Finset.sum_le_sum
        intro u hu
        rw [abs_mul]
        exact (mul_le_mul (hcrossMu s) (hmajor u hu s hs)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        simp only [div_eq_mul_inv, mul_inv]
        ring
  have hcommonMean : (∑ u ∈ C, 1 / Phi u) = M ^ k := by
    calc
      _ = ∑ u ∈ C, ∏ i, 1 / ((u i).totient : ℝ) := by
        simp only [Phi, one_div, Finset.prod_inv_distrib]
      _ = ∏ _i : ι, ∑ n ∈ (Finset.Icc 1 L).filter
          (fun n => Squarefree n ∧ Nat.Coprime n W), 1 / (n.totient : ℝ) :=
        (Finset.prod_univ_sum
          (fun _ : ι => (Finset.Icc 1 L).filter (fun n => Squarefree n ∧ Nat.Coprime n W))
          (fun (_ : ι) n => 1 / (n.totient : ℝ))).symm
      _ = _ := by simp [Finset.sum_filter, M, k]
  let w (n : ℕ) : ℝ := 1 / (n.totient : ℝ) ^ 2
  let U : ℝ := ∑ n ∈ V, w n
  let Ap : ℝ := ∑ p ∈ P, w p
  let Euler : ℝ := ∏ p ∈ P, (1 + w p)
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have honeV : 1 ∈ V := by simp [V]
  have hVdata (n : ℕ) (hn : n ∈ V) : Squarefree n ∧ n.primeFactors ⊆ P := by
    rcases Finset.mem_insert.mp hn with h1 | hn
    · simp [h1]
    · exact (Finset.mem_filter.mp hn).2
  have hweight (n : ℕ) (hn : Squarefree n) : w n = ∏ p ∈ n.primeFactors, w p := by
    have htot : n.totient = ∏ p ∈ n.primeFactors, p.totient := by
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hn,
        Nat.div_self hn.ne_zero.bot_lt, one_mul]
      apply Finset.prod_congr rfl
      intro p hp
      exact (Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)).symm
    dsimp only [w]
    rw [htot, Nat.cast_prod, ← Finset.prod_pow]
    simp only [one_div, Finset.prod_inv_distrib]
  have hUone : 1 ≤ U := by
    simpa [U, w] using Finset.single_le_sum (fun n _ => hw n) honeV
  have hUEuler : U ≤ Euler := by
    have hinj : Set.InjOn Nat.primeFactors (V : Set ℕ) :=
      Nat.prod_primeFactors_invOn_squarefree.2.injOn.mono (fun n hn => (hVdata n hn).1)
    calc
      _ = ∑ n ∈ V, ∏ p ∈ n.primeFactors, w p :=
        Finset.sum_congr rfl (fun n hn => hweight n (hVdata n hn).1)
      _ = ∑ t ∈ V.image Nat.primeFactors, ∏ p ∈ t, w p :=
        (Finset.sum_image (f := fun t : Finset ℕ => ∏ p ∈ t, w p) hinj).symm
      _ ≤ ∑ t ∈ P.powerset, ∏ p ∈ t, w p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_powerset.mpr (hVdata n hn).2
        · intro t ht hnot
          exact Finset.prod_nonneg (fun p _ => hw p)
      _ = Euler := (Finset.prod_one_add _).symm
  have hprimeWeight (p : ℕ) (hp : p.Prime) : w p ≤ 4 * ((p : ℝ) ^ 2)⁻¹ := by
    dsimp only [w]
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by positivity
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (sq_pos_of_pos hp1) (sq_pos_of_pos hp0)).mpr
    nlinarith [sq_nonneg ((p : ℝ) - 2)]
  have hD0R : (0 : ℝ) < D₀ := by exact_mod_cast hD₀
  have hAp : Ap ≤ 8 / (D₀ : ℝ) := by
    have hPsub : P ⊆ Finset.Ioo D₀ (Q + 1) := by
      intro p hp
      have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioo.mpr ⟨hi.1, by omega⟩
    calc
      _ ≤ ∑ p ∈ P, 4 * ((p : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum (fun p hp => hprimeWeight p (Finset.mem_filter.mp hp).2)
      _ ≤ ∑ p ∈ Finset.Ioo D₀ (Q + 1), 4 * ((p : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun p _ _ => by positivity)
      _ = 4 * ∑ p ∈ Finset.Ioo D₀ (Q + 1), ((p : ℝ) ^ 2)⁻¹ :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (2 / ((D₀ : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le (α := ℝ) D₀ (Q + 1)) (by norm_num)
      _ = 8 / ((D₀ : ℝ) + 1) := by ring
      _ ≤ 8 / (D₀ : ℝ) := div_le_div_of_nonneg_left (by norm_num) hD0R (by linarith)
  have hAp8 : Ap ≤ 8 := by
    apply hAp.trans
    exact (div_le_self (by norm_num : (0 : ℝ) ≤ 8) (by exact_mod_cast hD₀))
  have hEuler : Euler ≤ Real.exp 8 :=
    (Real.prod_one_add_le_exp_sum P hw).trans (Real.exp_le_exp.mpr hAp8)
  have hEulerDiff : Euler - 1 ≤ Ap * Euler := by
    dsimp only [Euler, Ap]
    nth_rw 1 [Finset.prod_one_add_ordered]
    simp only [add_sub_cancel_left]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    apply mul_le_mul_of_nonneg_left _ (hw p)
    apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
    · intro q hq
      exact add_nonneg zero_le_one (hw q)
    · intro q hq hnot
      exact le_add_of_nonneg_right (hw q)
  have hUexp : U ≤ Real.exp 8 := hUEuler.trans hEuler
  have hUtail : U - 1 ≤ 8 * Real.exp 8 / (D₀ : ℝ) := by
    calc
      _ ≤ Euler - 1 := sub_le_sub_right hUEuler _
      _ ≤ Ap * Euler := hEulerDiff
      _ ≤ (8 / (D₀ : ℝ)) * Real.exp 8 :=
        mul_le_mul hAp hEuler (Finset.prod_nonneg (fun p _ => add_nonneg zero_le_one (hw p)))
          (div_nonneg (by norm_num) hD0R.le)
      _ = _ := by ring
  have hcardJ : Fintype.card J = K := by
    simp only [J, Fintype.card_coe, Finset.offDiag_card, Finset.card_univ]
    simp [K, k, Nat.mul_sub_left_distrib]
  have htupleMass : (∑ s ∈ Tr, 1 / Psi s ^ 2) = U ^ K := by
    calc
      _ = ∑ s ∈ Tr, ∏ ab : J, w (s ab) := by
        simp only [Psi, w, one_div, Finset.prod_inv_distrib, Finset.prod_pow]
      _ = ∏ _ab : J, U :=
        (Finset.prod_univ_sum (fun _ : J => V) (fun (_ : J) n => w n)).symm
      _ = U ^ K := by simp only [Finset.prod_const, Finset.card_univ, hcardJ]
  have honeTr : ones ∈ Tr := Fintype.mem_piFinset.mpr (fun _ => honeV)
  have heraseMass : (∑ s ∈ Tr.erase ones, 1 / Psi s ^ 2) = U ^ K - 1 := by
    rw [Finset.sum_erase_eq_sub honeTr, htupleMass]
    simp [Psi, ones]
  have htupleTail : (∑ s ∈ Tr.erase ones, 1 / Psi s ^ 2) ≤
      (8 * Real.exp 8 / (D₀ : ℝ)) * (K : ℝ) * (Real.exp 8) ^ (K - 1) := by
    rw [heraseMass]
    have hU0 : 0 ≤ U := zero_le_one.trans hUone
    have hpow := abs_pow_sub_pow_le (a := U) (b := (1 : ℝ)) (n := K)
    have hUpow : 1 ≤ U ^ K := one_le_pow₀ hUone
    norm_num only [one_pow] at hpow
    rw [abs_of_nonneg (sub_nonneg.mpr hUpow),
      abs_of_nonneg (sub_nonneg.mpr hUone), abs_of_nonneg hU0,
      max_eq_left hUone] at hpow
    exact hpow.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hUtail (Nat.cast_nonneg K))
      (pow_le_pow_left₀ hU0 hUexp (K - 1)) (pow_nonneg hU0 _)
      (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hD0R.le)
        (Nat.cast_nonneg K)))
  change |∑ d ∈ D, ∑ e ∈ D,
    if ¬ (∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b)) then theta d e else 0| ≤ _
  rw [hbadD, abs_neg, hrough]
  calc
    _ ≤ ∑ s ∈ Tr.erase ones, |F s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Tr.erase ones,
        B ^ 2 * (1 / Psi s ^ 2) * (∑ u ∈ C, 1 / Phi u) :=
      Finset.sum_le_sum (fun s hs => hFbound s (Finset.mem_of_mem_erase hs))
    _ = B ^ 2 * (∑ s ∈ Tr.erase ones, 1 / Psi s ^ 2) * (∑ u ∈ C, 1 / Phi u) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ B ^ 2 *
        ((8 * Real.exp 8 / (D₀ : ℝ)) * (K : ℝ) * (Real.exp 8) ^ (K - 1)) *
          (∑ u ∈ C, 1 / Phi u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htupleTail (sq_nonneg B))
        (Finset.sum_nonneg (fun u _ => div_nonneg zero_le_one (hPhi0 u)))
    _ = _ := by rw [hcommonMean]

open Classical in
theorem selberg_square_real_interval_two_error
    {ι : Type*} [Fintype ι] (h : ι → ℕ) (hinj : Function.Injective h)
    (y : (ι → ℕ) →₀ ℝ) (L W v D₀ : ℕ) (B : ℝ)
    (hW : 0 < W) (hD₀ : 0 < D₀)
    (hsmall : gap186Primorial D₀ ∣ W)
    (hy : ∀ r ∈ y.support,
      Squarefree (∏ i, r i) ∧
        Nat.Coprime (∏ i, r i) W ∧ (∏ i, r i) ≤ L)
    (hB : ∀ r, |y r| ≤ B)
    (hcover : ∀ a b : ι, h a ≠ h b → ∀ p : ℕ,
      p.Prime → p ∣ Nat.dist (h a) (h b) → p ∣ W)
    (x : ℝ) (hx : 0 ≤ x) :
    let D := y.support.biUnion
      (fun r => Fintype.piFinset (fun i => (r i).divisors))
    let k := Fintype.card ι
    let K := k * (k - 1)
    let M : ℝ := ∑ n ∈ Finset.Icc 1 L,
      if Squarefree n ∧ Nat.Coprime n W then 1 / (n.totient : ℝ) else 0
    |(∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        if Nat.ModEq W n v then
          (∑ d ∈ D, if ∀ i, d i ∣ n + h i then selbergCoefficient y d else 0) ^ 2
        else 0) -
      x / (W : ℝ) *
        y.sum (fun r yr => yr ^ 2 / (∏ i, ((r i).totient : ℝ)))| ≤
      2 * (∑ d ∈ D, |selbergCoefficient y d|) ^ 2 +
        x / (W : ℝ) *
          (B ^ 2 *
            ((8 * Real.exp 8 / (D₀ : ℝ)) * (K : ℝ) *
              (Real.exp 8) ^ (K - 1)) * M ^ k) := by
  intro D k K M
  let Nsum : ℝ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
    if Nat.ModEq W n v then
      (∑ d ∈ D, if ∀ i, d i ∣ n + h i then selbergCoefficient y d else 0) ^ 2
    else 0
  let theta (d e : ι → ℕ) : ℝ :=
    selbergCoefficient y d * selbergCoefficient y e /
      (∏ i, (Nat.lcm (d i) (e i) : ℝ))
  let Qall : ℝ := ∑ d ∈ D, ∑ e ∈ D, theta d e
  let Qgood : ℝ := ∑ d ∈ D, ∑ e ∈ D,
    if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then theta d e else 0
  let Qbad : ℝ := ∑ d ∈ D, ∑ e ∈ D,
    if ¬ (∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b)) then theta d e else 0
  let Cabs : ℝ := ∑ d ∈ D, ∑ e ∈ D,
    if ∀ a b : ι, a ≠ b → Nat.Coprime (d a) (e b) then
      |selbergCoefficient y d * selbergCoefficient y e| else 0
  let error : ℝ := B ^ 2 *
    ((8 * Real.exp 8 / (D₀ : ℝ)) * (K : ℝ) * (Real.exp 8) ^ (K - 1)) * M ^ k
  have hD (d : ι → ℕ) (hd : d ∈ D) :
      Squarefree (∏ i, d i) ∧ Nat.Coprime (∏ i, d i) W := by
    obtain ⟨r, hr, hdr⟩ := Finset.mem_biUnion.mp hd
    have hdiv : (∏ i, d i) ∣ ∏ i, r i :=
      Finset.prod_dvd_prod_of_dvd d r fun i _ =>
        Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hdr i)
    exact ⟨(hy r hr).1.squarefree_of_dvd hdiv,
      Nat.Coprime.of_dvd_left hdiv (hy r hr).2.1⟩
  have hcrt := selberg_square_real_interval_crt h hinj D (selbergCoefficient y)
    W v hW hD hcover x hx
  change |Nsum - x / (W : ℝ) * Qgood| ≤ 2 * Cabs at hcrt
  have hdiagonal := selberg_unrestricted_lcm_diagonal y (fun r hr => (hy r hr).1)
  change Qall = y.sum (fun r yr => yr ^ 2 / (∏ i, ((r i).totient : ℝ))) at hdiagonal
  have hcross := selberg_cross_correction_le y L W D₀ B hD₀ hsmall hy hB
  change |Qbad| ≤ error at hcross
  have hpartition : Qall = Qgood + Qbad := by
    dsimp only [Qall, Qgood, Qbad]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_filter, Finset.sum_filter_add_sum_filter_not]
  have hCabs : Cabs ≤ (∑ d ∈ D, |selbergCoefficient y d|) ^ 2 := by
    calc
      _ ≤ ∑ d ∈ D, ∑ e ∈ D, |selbergCoefficient y d * selbergCoefficient y e| := by
        apply Finset.sum_le_sum
        intro d hd
        apply Finset.sum_le_sum
        intro e he
        split_ifs
        · exact le_rfl
        · exact abs_nonneg _
      _ = _ := by
        rw [pow_two, Finset.sum_mul_sum]
        simp only [abs_mul]
  have hxW : 0 ≤ x / (W : ℝ) := div_nonneg hx (Nat.cast_nonneg W)
  change |Nsum - x / (W : ℝ) *
    y.sum (fun r yr => yr ^ 2 / (∏ i, ((r i).totient : ℝ)))| ≤
      2 * (∑ d ∈ D, |selbergCoefficient y d|) ^ 2 + x / (W : ℝ) * error
  rw [← hdiagonal]
  calc
    _ = |(Nsum - x / (W : ℝ) * Qgood) - x / (W : ℝ) * Qbad| :=
      congrArg abs (by rw [hpartition]; ring)
    _ ≤ |Nsum - x / (W : ℝ) * Qgood| + |x / (W : ℝ) * Qbad| := by
      simpa using abs_sub_le (Nsum - x / (W : ℝ) * Qgood) 0 (x / (W : ℝ) * Qbad)
    _ ≤ 2 * Cabs + x / (W : ℝ) * error :=
      (add_le_add) hcrt (by
        rw [abs_mul, abs_of_nonneg hxW]
        exact mul_le_mul_of_nonneg_left hcross hxW)
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left hCabs (show (0 : ℝ) ≤ 2 by norm_num)) le_rfl

theorem presieving_le_mul_log_eventually
    (H : Finset ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      (presievingModulus H x : ℝ) ≤ c * Real.log x := by
  classical
  let P : Finset ℕ :=
    H.biUnion (fun h => H.biUnion (fun k => (Nat.dist h k).primeFactors))
  have hP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    obtain ⟨h, _, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨k, _, hp⟩ := Finset.mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hp
  have hlog2 : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlog3 : Tendsto (fun x : ℝ => Real.log (Real.log (Real.log x)))
      atTop atTop := Real.tendsto_log_atTop.comp hlog2
  have hsub : ∀ᶠ x : ℝ in atTop,
      P ⊆ Nat.primesLE ⌊Real.log (Real.log (Real.log x))⌋₊ := by
    apply (Filter.eventually_all_finset P).mpr
    intro p hp
    filter_upwards [hlog3.eventually_ge_atTop (p : ℝ)] with x hx
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff' (hP p hp).ne_zero).mpr hx, hP p hp⟩
  have hsmall : ∀ᶠ x : ℝ in atTop,
      ‖Real.log (Real.log x) ^ Real.log 4‖ ≤
        c * ‖Real.log x ^ (1 : ℝ)‖ :=
    Real.tendsto_log_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop (Real.log 4)
        (show (0 : ℝ) < 1 by norm_num)).bound hc)
  filter_upwards [hsub, hsmall,
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    hlog2.eventually_gt_atTop 0, hlog3.eventually_ge_atTop 0]
    with x hxsub hxsmall hl hll hlll
  have hW : presievingModulus H x =
      primorial ⌊Real.log (Real.log (Real.log x))⌋₊ := by
    change (∏ p ∈ Nat.primesLE ⌊Real.log (Real.log (Real.log x))⌋₊ ∪ P, p) = _
    rw [Finset.union_eq_left.mpr hxsub, primorial_eq_prod_primesLE]
  calc
    (presievingModulus H x : ℝ) ≤
        (4 : ℝ) ^ ⌊Real.log (Real.log (Real.log x))⌋₊ := by
      rw [hW]
      exact_mod_cast primorial_le_four_pow ⌊Real.log (Real.log (Real.log x))⌋₊
    _ = (4 : ℝ) ^ ((⌊Real.log (Real.log (Real.log x))⌋₊ : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ ≤ (4 : ℝ) ^ Real.log (Real.log (Real.log x)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hlll)
    _ = Real.log (Real.log x) ^ Real.log 4 := by
      rw [Real.rpow_def_of_pos (show (0 : ℝ) < 4 by norm_num),
        Real.rpow_def_of_pos hll]
      congr 1
      ring
    _ ≤ c * Real.log x := by
      simpa only [Real.rpow_one,
        Real.norm_of_nonneg (Real.rpow_nonneg hll.le _),
        Real.norm_of_nonneg hl.le] using hxsmall

theorem floor_rpow_log_envelope (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ ⌊x ^ a⌋₊ ∧
      0 ≤ 1 + Real.log (⌊x ^ a⌋₊ : ℝ) ∧
      1 + Real.log (⌊x ^ a⌋₊ : ℝ) ≤ Real.log x := by
  filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 / (1 - a)),
    eventually_gt_atTop (0 : ℝ)] with x hpow hlarge hx
  have hL : 1 ≤ ⌊x ^ a⌋₊ := (Nat.one_le_floor_iff _).mpr hpow
  have hLreal : (1 : ℝ) ≤ (⌊x ^ a⌋₊ : ℝ) := by exact_mod_cast hL
  have hlog0 : 0 ≤ Real.log (⌊x ^ a⌋₊ : ℝ) := Real.log_nonneg hLreal
  have hlog : Real.log (⌊x ^ a⌋₊ : ℝ) ≤ a * Real.log x := by
    calc
      _ ≤ Real.log (x ^ a) :=
        Real.log_le_log (zero_lt_one.trans_le hLreal)
          (Nat.floor_le (Real.rpow_nonneg hx.le a))
      _ = _ := Real.log_rpow hx a
  have hlarge' := (div_le_iff₀ (sub_pos.mpr ha1)).mp hlarge
  refine ⟨hL, add_nonneg zero_le_one hlog0, ?_⟩
  nlinarith

theorem primorial_dvd_presieving (H : Finset ℕ) (x : ℝ) :
    gap186Primorial ⌊Real.log (Real.log (Real.log x))⌋₊ ∣
      presievingModulus H x := by
  classical
  rw [gap186Primorial, primorial_eq_prod_primesLE, presievingModulus]
  exact Finset.prod_dvd_prod_of_subset _ _ id Finset.subset_union_left

theorem finite_mean_le_fragment_mass (W : ℕ) (R ζ : ℝ)
    (hcap : 1 ≤ R ^ ζ) :
    (∑ n ∈ Finset.Icc 1 ⌊R ^ ζ⌋₊,
      if Squarefree n ∧ Nat.Coprime n W then 1 / (n.totient : ℝ) else 0) ≤
      harmonicFragmentMass W R ζ := by
  classical
  rw [← Finset.sum_filter]
  unfold harmonicFragmentMass
  simp only [one_div]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn, hsq, hcop⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnL⟩ := Finset.mem_Icc.mp hn
    apply (mem_fragment_divisors_iff W R ζ hcap n).mpr
    refine ⟨hsq, hcop, ?_⟩
    have hs : n.primeFactors.sup id ≤ n := by
      apply Finset.sup_le_iff.mpr
      intro p hp
      exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    have hnR : (n : ℝ) ≤ R ^ ζ :=
      (Nat.cast_le.mpr hnL).trans (Nat.floor_le (zero_le_one.trans hcap))
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hcap ((Nat.cast_le.mpr hs).trans hnR)
  · intro n _ _
    positivity

theorem normalized_square_le (M B L Q x W : ℝ)
    (hB : 1 ≤ B) (hx : 0 < x) (hW : 0 < W) :
    2 * (M / B ^ 40 * L * Q) ^ 2 / (x / W / B ^ 40) ≤
      2 * M ^ 2 * W * L ^ 2 * Q ^ 2 / x := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have heq :
      2 * (M / B ^ 40 * L * Q) ^ 2 / (x / W / B ^ 40) =
        (2 * M ^ 2 * W * L ^ 2 * Q ^ 2 / x) / B ^ 40 := by
    field_simp [hB0.ne', hx.ne', hW.ne']
  rw [heq]
  exact div_le_self (by positivity) (one_le_pow₀ hB)

theorem normalized_cross_eq (M B F C D x W : ℝ) (k : ℕ)
    (hB : 0 < B) (hD : 0 < D) (hx : 0 < x) (hW : 0 < W) :
    (x / W * ((M / B ^ k) ^ 2 * (C / D) * F ^ k)) /
        (x / W / B ^ k) = M ^ 2 * C * (F / B) ^ k / D := by
  simp only [div_pow]
  field_simp [hB.ne', hD.ne', hx.ne', hW.ne']

set_option maxHeartbeats 4000000 in

theorem crt_power_identity (M x a : ℝ) (J : ℕ) (hx : 0 < x) :
    2 * M ^ 2 * Real.log x * (x ^ a) ^ 2 * (Real.log x ^ J) ^ 2 / x =
      2 * M ^ 2 * Real.log x ^ (2 * J + 1) / x ^ (1 - 2 * a) := by
  have hp : (x ^ a) ^ 2 / x = 1 / x ^ (1 - 2 * a) := by
    calc
      (x ^ a) ^ 2 / x = x ^ (a * 2) / x ^ (1 : ℝ) := by
        rw [Real.rpow_mul hx.le, Real.rpow_two, Real.rpow_one]
      _ = x ^ (a * 2 - 1) := (Real.rpow_sub hx _ _).symm
      _ = x ^ (-(1 - 2 * a)) := by congr 1; ring
      _ = 1 / x ^ (1 - 2 * a) := by rw [Real.rpow_neg hx.le, one_div]
  have hq : Real.log x * (Real.log x ^ J) ^ 2 = Real.log x ^ (2 * J + 1) := by
    rw [← pow_mul, Nat.mul_comm J 2, pow_succ']
  calc
    _ = 2 * M ^ 2 * (Real.log x * (Real.log x ^ J) ^ 2) *
        ((x ^ a) ^ 2 / x) := by ring
    _ = _ := by rw [hp, hq]; ring

set_option maxHeartbeats 4000000 in

open Classical in
theorem selberg40_uniform_real_diagonal
    {𝓗 : Finset ℕ} {h𝓗_card : 𝓗.card = 40}
    (M : ℝ) (hM : 0 ≤ M) :
    let ρ : ℝ := 2624989 / 10000000
    let S : ℝ := 2742997 / 2624989
    let h : Fin 40 → ℕ :=
      𝓗.orderEmbOfFin h𝓗_card
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x : ℝ in Filter.atTop,
        let W := presievingModulus 𝓗 x
        let R := x ^ ρ
        let B := fragmentNormalization W R
        ∀ (y : (Fin 40 → ℕ) →₀ ℝ) (v : ℕ),
          (∀ r ∈ y.support,
            Squarefree (∏ i, r i) ∧ Nat.Coprime (∏ i, r i) W ∧
              ((∏ i, r i : ℕ) : ℝ) ≤ R ^ S) →
          (∀ r, |y r| ≤ M / B ^ 40) →
          let D := y.support.biUnion
            (fun r => Fintype.piFinset (fun i => (r i).divisors))
          |(∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
              if Nat.ModEq W n v then
                (∑ d ∈ D, if ∀ i, d i ∣ n + h i then
                  selbergCoefficient y d else 0) ^ 2 else 0) -
            x / (W : ℝ) *
              y.sum (fun r yr => yr ^ 2 / (∏ i, ((r i).totient : ℝ)))| ≤
            ε * (x / (W : ℝ) / B ^ 40) := by
  intro ρ S h ε hε
  let a : ℝ := 2742997 / 10000000
  let J : ℕ := 2 ^ (40 + 2) - 1
  let C : ℝ := 8 * Real.exp 8 * 1560 * (Real.exp 8) ^ 1559
  let d₀ : ℝ → ℕ := fun x => ⌊Real.log (Real.log (Real.log x))⌋₊
  have hρ : 0 < ρ := by norm_num [ρ]
  have hS : 0 < S := by norm_num [S]
  have ha : 0 < a := by norm_num [a]
  have ha1 : a < 1 := by norm_num [a]
  have hδ : 0 < 1 - 2 * a := by norm_num [a]
  have hM2 : 0 ≤ M ^ 2 := by simpa only [pow_two] using mul_nonneg hM hM
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hε2 : 0 < ε / 2 := half_pos hε
  have hDnat : Tendsto d₀ atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
  have hDreal : Tendsto (fun x => (d₀ x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hDnat
  have hmass := harmonic_fragment_normalizer_tendsto 𝓗 ρ S hρ hS
  have hcrossLimit : Tendsto
      (fun x : ℝ => M ^ 2 * C *
        (harmonicFragmentMass (presievingModulus 𝓗 x) (x ^ ρ) S /
          fragmentNormalization (presievingModulus 𝓗 x) (x ^ ρ)) ^ 40 /
            (d₀ x : ℝ)) atTop (nhds 0) :=
    ((hmass.pow 40).const_mul (M ^ 2 * C)).div_atTop hDreal
  have hlogLimit : Tendsto
      (fun x : ℝ => Real.log x ^ (2 * J + 1) / x ^ (1 - 2 * a))
      atTop (nhds 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((2 * J + 1 : ℕ) : ℝ) hδ).tendsto_div_nhds_zero
  have hcrtLimit : Tendsto
      (fun x : ℝ => 2 * M ^ 2 * Real.log x ^ (2 * J + 1) / x ^ (1 - 2 * a))
      atTop (nhds 0) := by
    simpa only [mul_zero, mul_div_assoc] using hlogLimit.const_mul (2 * M ^ 2)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    presieving_le_mul_log_eventually 𝓗 ρ hρ,
    presieving_le_mul_log_eventually 𝓗 1 zero_lt_one,
    floor_rpow_log_envelope a ha ha1, hDnat.eventually_gt_atTop 0,
    hcrtLimit.eventually_le_const hε2, hcrossLimit.eventually_le_const hε2]
    with x hx hWρ hWlog hfloor hD₀ hcrt hcross
  intro W R B
  let D₀ : ℕ := d₀ x
  let L : ℕ := ⌊R ^ S⌋₊
  let Q : ℝ := (1 + Real.log (L : ℝ)) ^ J
  let F : ℝ := ∑ n ∈ Finset.Icc 1 L,
    if Squarefree n ∧ Nat.Coprime n W then 1 / (n.totient : ℝ) else 0
  let T : ℝ := harmonicFragmentMass W R S
  let A : ℝ := x / (W : ℝ) / B ^ 40
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hW : 0 < W := presieving_pos 𝓗 x
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hD₀R : (0 : ℝ) < D₀ := by exact_mod_cast hD₀
  have hcapEq : R ^ S = x ^ a := by
    change (x ^ ρ) ^ S = x ^ a
    rw [← Real.rpow_mul hx0.le]
    congr 1
    norm_num [ρ, S, a]
  have hcap : 1 ≤ R ^ S := by
    rw [hcapEq]
    exact (Nat.one_le_floor_iff _).mp hfloor.1
  have hLle : (L : ℝ) ≤ x ^ a := by
    dsimp only [L]
    rw [hcapEq]
    exact Nat.floor_le (Real.rpow_nonneg hx0.le a)
  have hlogL0 : 0 ≤ 1 + Real.log (L : ℝ) := by
    simpa only [L, hcapEq] using hfloor.2.1
  have hlogL : 1 + Real.log (L : ℝ) ≤ Real.log x := by
    simpa only [L, hcapEq] using hfloor.2.2
  have hQ0 : 0 ≤ Q := pow_nonneg hlogL0 J
  have hQle : Q ≤ Real.log x ^ J := pow_le_pow_left₀ hlogL0 hlogL J
  have hφ : (1 : ℝ) ≤ (Nat.totient W : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.totient W from Nat.totient_pos.mpr hW)
  have hB1 : 1 ≤ B := by
    change 1 ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (x ^ ρ)
    rw [Real.log_rpow hx0, div_mul_eq_mul_div]
    exact (one_le_div hWR).mpr
      (hWρ.trans (le_mul_of_one_le_left (mul_nonneg hρ.le hlog) hφ))
  have hB : 0 < B := zero_lt_one.trans_le hB1
  have hA : 0 < A := div_pos (div_pos hx0 hWR) (pow_pos hB 40)
  have hWlog' : (W : ℝ) ≤ Real.log x := by simpa only [one_mul] using hWlog
  have hF0 : 0 ≤ F := by
    dsimp only [F]
    exact Finset.sum_nonneg fun n _ =>
      ite_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg n.totient)) le_rfl
  have hFT : F ≤ T := finite_mean_le_fragment_mass W R S hcap
  have hCeq :
      (8 * Real.exp 8 / (D₀ : ℝ)) * 1560 * (Real.exp 8) ^ 1559 = C / (D₀ : ℝ) := by
    dsimp only [C]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  have hinj : Function.Injective h :=
    (𝓗.orderEmbOfFin h𝓗_card).injective
  have hcover : ∀ i j : Fin 40, h i ≠ h j → ∀ p : ℕ,
      p.Prime → p ∣ Nat.dist (h i) (h j) → p ∣ W := by
    intro i j hij p hp hpd
    exact difference_prime_dvd_presieving 𝓗 x
      (𝓗.orderEmbOfFin_mem h𝓗_card i)
      (𝓗.orderEmbOfFin_mem h𝓗_card j) hij hp hpd
  intro y v hy hbound D
  have hD (e : DecidableEq (Fin 40)) :
      y.support.biUnion (fun r => @Fintype.piFinset (Fin 40) e inferInstance
        (fun _ => ℕ) (fun i => (r i).divisors)) = D := by
    ext d
    simp only [D, Finset.mem_biUnion, Fintype.mem_piFinset]
  have hyL : ∀ r ∈ y.support,
      Squarefree (∏ i, r i) ∧ Nat.Coprime (∏ i, r i) W ∧ (∏ i, r i) ≤ L := by
    intro r hr
    exact ⟨(hy r hr).1, (hy r hr).2.1,
      (Nat.le_floor_iff (zero_le_one.trans hcap)).mpr (hy r hr).2.2⟩
  have hl1 := selbergCoefficient_l1_le y L (M / B ^ 40)
    (fun r hr => ⟨(hyL r hr).1, (hyL r hr).2.2⟩) hbound
  simp only [hD, Fintype.card_fin] at hl1
  change (∑ d ∈ D, |selbergCoefficient y d|) ≤ M / B ^ 40 * (L : ℝ) * Q at hl1
  have hsum0 : 0 ≤ ∑ d ∈ D, |selbergCoefficient y d| :=
    Finset.sum_nonneg fun d _ => abs_nonneg _
  have hprod₁ :
      2 * M ^ 2 * (W : ℝ) * (L : ℝ) ^ 2 ≤
        2 * M ^ 2 * Real.log x * (x ^ a) ^ 2 :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left hWlog' (mul_nonneg (by norm_num) hM2))
      (pow_le_pow_left₀ (Nat.cast_nonneg L) hLle 2)
      (sq_nonneg (L : ℝ)) (mul_nonneg (mul_nonneg (by norm_num) hM2) hlog)
  have hprod₂ :
      2 * M ^ 2 * (W : ℝ) * (L : ℝ) ^ 2 * Q ^ 2 ≤
        2 * M ^ 2 * Real.log x * (x ^ a) ^ 2 * (Real.log x ^ J) ^ 2 :=
    mul_le_mul hprod₁ (pow_le_pow_left₀ hQ0 hQle 2) (sq_nonneg Q)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM2) hlog) (sq_nonneg _))
  have hcrtNorm :
      2 * (∑ d ∈ D, |selbergCoefficient y d|) ^ 2 / A ≤
        2 * M ^ 2 * Real.log x ^ (2 * J + 1) / x ^ (1 - 2 * a) := by
    calc
      _ ≤ 2 * (M / B ^ 40 * (L : ℝ) * Q) ^ 2 / A :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 hl1 2) (by norm_num)) hA.le
      _ ≤ 2 * M ^ 2 * (W : ℝ) * (L : ℝ) ^ 2 * Q ^ 2 / x :=
        normalized_square_le M B (L : ℝ) Q x (W : ℝ) hB1 hx0 hWR
      _ ≤ 2 * M ^ 2 * Real.log x * (x ^ a) ^ 2 * (Real.log x ^ J) ^ 2 / x :=
        div_le_div_of_nonneg_right hprod₂ hx0.le
      _ = _ := crt_power_identity M x a J hx0
  have hcrossNorm :
      (x / (W : ℝ) * ((M / B ^ 40) ^ 2 * (C / (D₀ : ℝ)) * F ^ 40)) / A ≤
        M ^ 2 * C * (T / B) ^ 40 / (D₀ : ℝ) := by
    calc
      _ = M ^ 2 * C * (F / B) ^ 40 / (D₀ : ℝ) :=
        normalized_cross_eq M B F C (D₀ : ℝ) x (W : ℝ) 40 hB hD₀R hx0 hWR
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg hF0 hB.le)
            (div_le_div_of_nonneg_right hFT hB.le) 40) (mul_nonneg hM2 hC)) hD₀R.le
  have htwo := selberg_square_real_interval_two_error h hinj y L W v D₀ (M / B ^ 40)
    hW hD₀ (primorial_dvd_presieving 𝓗 x) hyL hbound hcover x hx0.le
  rw [hD _] at htwo
  simp only [Fintype.card_fin] at htwo
  have hK2 : (40 : ℕ) * (40 - 1) - 1 = 1559 := by decide
  have hK1 : (40 : ℕ) * (40 - 1) = 1560 := by decide
  have hcast : ((1560 : ℕ) : ℝ) = (1560 : ℝ) := by norm_num
  rw [hK2, hK1, hcast] at htwo
  rw [hCeq] at htwo
  have hfinal : 2 * (∑ d ∈ D, |selbergCoefficient y d|) ^ 2 +
      x / (W : ℝ) * ((M / B ^ 40) ^ 2 * (C / (D₀ : ℝ)) * F ^ 40) ≤ ε * A := by
    calc
      _ ≤ (ε / 2) * A + (ε / 2) * A := add_le_add
        ((div_le_iff₀ hA).mp (hcrtNorm.trans hcrt))
        ((div_le_iff₀ hA).mp (hcrossNorm.trans hcross))
      _ = ε * A := by ring
  refine le_trans ?_ (le_trans htwo hfinal)
  apply le_of_eq
  refine congrArg abs ?_
  refine congrArg (fun t : ℝ => t - x / (W : ℝ) *
    y.sum (fun r yr => yr ^ 2 / (∏ i, ((r i).totient : ℝ)))) ?_
  apply Finset.sum_congr rfl
  intro n _
  split_ifs
  · exact congrArg (fun t : ℝ => t ^ 2) (Finset.sum_congr rfl fun d _ => by
      by_cases hc : ∀ i, d i ∣ n + h i
      · simp only [ite_eq_left hc]
      · simp only [ite_eq_right hc])
  · rfl

end

open Classical in
theorem selbergCoefficient_mem_hereditary
    {ι : Type*} [Fintype ι] (y : (ι → ℕ) →₀ ℝ)
    (P : (ι → ℕ) → Prop)
    (hP : ∀ d r, (∀ i, d i ∣ r i) → P r → P d)
    (hy : ∀ r ∈ y.support, P r) (d : ι → ℕ)
    (hd : selbergCoefficient y d ≠ 0) : P d := by
  unfold selbergCoefficient at hd
  obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hd).2
  exact hP d r (ite_ne_right_iff.mp hterm).1 (hy r hr)

theorem mixedFace_eq_on_prime
    {k : ℕ} (h : Fin (k + 1) → ℕ) (i : Fin (k + 1))
    (D : Finset (Fin (k + 1) → ℕ)) (lam : (Fin (k + 1) → ℕ) → ℝ)
    (x : ℝ) (n : ℕ) (hn : ⌈x⌉₊ ≤ n) (hp : Nat.Prime (n + h i))
    (hsmall : ∀ d ∈ D, (d i : ℝ) < x + (h i : ℝ)) :
    (∑ d ∈ D, if ∀ j, d j ∣ n + h j then lam d else 0) =
      ∑ d ∈ D.filter (fun d => d i = 1),
        if ∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)
        then lam d else 0 := by
  classical
  have hxn : x ≤ (n : ℝ) := Nat.le_of_ceil_le hn
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdi : d i = 1
  · have hconditions : (∀ j, d j ∣ n + h j) ↔
        ∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j) := by
      rw [Fin.forall_iff_succAbove i]
      simp only [hdi, one_dvd, true_and]
    simp only [hdi, ite_eq_left, hconditions]
  · have hnot : ¬ ∀ j, d j ∣ n + h j := by
      intro hdiv
      rcases (Nat.dvd_prime hp).mp (hdiv i) with hunit | hself
      · exact hdi hunit
      · have hlt : (d i : ℝ) < ((n + h i : ℕ) : ℝ) := by
          push_cast
          exact (hsmall d hd).trans_le (add_le_add hxn le_rfl)
        exact (ne_of_lt hlt) (congrArg (fun m : ℕ => (m : ℝ)) hself)
    simp only [hdi, hnot, ite_false]

theorem mixedPair_compatible
    {k : ℕ} (h : Fin (k + 1) → ℕ) (hinj : Function.Injective h)
    (i : Fin (k + 1)) (d : Fin (k + 1) → ℕ) (e : Fin k → ℕ)
    (W : ℕ) (hdW : Nat.Coprime (∏ j, d j) W)
    (hcover : ∀ a b : Fin (k + 1), h a ≠ h b → ∀ p : ℕ,
      p.Prime → p ∣ Nat.dist (h a) (h b) → p ∣ W)
    (n : ℕ)
    (hnd : ∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j))
    (hne : ∀ j : Fin k, e j ∣ n + h (i.succAbove j)) :
    ∀ a b : Fin k, a ≠ b → Nat.Coprime (d (i.succAbove a)) (e b) := by
  intro a b hab
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have hpa' := dvd_trans hpa (hnd a)
  have hpb' := dvd_trans hpb (hne b)
  have hdist : p ∣ Nat.dist (h (i.succAbove a)) (h (i.succAbove b)) := by
    rw [← Nat.dist_add_add_left n, Nat.dist]
    exact dvd_add (Nat.dvd_sub hpa' hpb') (Nat.dvd_sub hpb' hpa')
  have hneShift : h (i.succAbove a) ≠ h (i.succAbove b) :=
    hinj.ne (Fin.succAbove_right_injective.ne hab)
  have hpW := hcover _ _ hneShift p hp hdist
  have hcoordW := Nat.coprime_fintype_prod_left_iff.mp hdW (i.succAbove a)
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpa hpW hcoordW

theorem mixedFace_sum_expand
    {k : ℕ} (h : Fin (k + 1) → ℕ) (i : Fin (k + 1))
    (D : Finset (Fin (k + 1) → ℕ)) (E : Finset (Fin k → ℕ))
    (lamOuter : (Fin (k + 1) → ℕ) → ℝ) (lamInner : (Fin k → ℕ) → ℝ)
    (W v : ℕ) (I : Finset ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ I, if Nat.ModEq W n v then
      f (n + h i) *
        (∑ d ∈ D,
          if ∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)
          then lamOuter d else 0) *
        (∑ e ∈ E,
          if ∀ j : Fin k, e j ∣ n + h (i.succAbove j) then lamInner e else 0)
      else 0) =
      ∑ d ∈ D, ∑ e ∈ E, (lamOuter d * lamInner e) *
        ∑ n ∈ I,
          if Nat.ModEq W n v ∧
            (∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)) ∧
            (∀ j : Fin k, e j ∣ n + h (i.succAbove j))
          then f (n + h i) else 0 := by
  classical
  calc
    _ = ∑ n ∈ I, ∑ d ∈ D, ∑ e ∈ E,
        if Nat.ModEq W n v ∧
          (∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)) ∧
          (∀ j : Fin k, e j ∣ n + h (i.succAbove j))
        then f (n + h i) * lamOuter d * lamInner e else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      by_cases hnv : Nat.ModEq W n v
      · simp only [hnv, ite_true, true_and]
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        by_cases hnd : ∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j) <;>
          by_cases hne : ∀ j : Fin k, e j ∣ n + h (i.succAbove j) <;>
          simp [hnd, hne, mul_assoc]
      · simp only [hnv, ite_false, false_and, Finset.sum_const_zero]
    _ = ∑ d ∈ D, ∑ e ∈ E, ∑ n ∈ I,
        if Nat.ModEq W n v ∧
          (∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)) ∧
          (∀ j : Fin k, e j ∣ n + h (i.succAbove j))
        then f (n + h i) * lamOuter d * lamInner e else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum, mul_ite, mul_zero, mul_left_comm, mul_comm]

theorem mixedPair_crt {k : ℕ} (h : Fin (k + 1) → ℕ)
    (hinj : Function.Injective h) (i : Fin (k + 1))
    (d : Fin (k + 1) → ℕ) (e : Fin k → ℕ) (W v : ℕ) (hW : 0 < W)
    (hd : Squarefree (∏ j, d j) ∧ Nat.Coprime (∏ j, d j) W)
    (he : Squarefree (∏ j, e j) ∧ Nat.Coprime (∏ j, e j) W)
    (hc : ∀ a b : Fin k, a ≠ b → Nat.Coprime (d (i.succAbove a)) (e b))
    (hcover : ∀ a b : Fin (k + 1), h a ≠ h b → ∀ p : ℕ,
      p.Prime → p ∣ Nat.dist (h a) (h b) → p ∣ W)
    (hv : Nat.Coprime (v + h i) W) :
    let q := W * ∏ j : Fin k, Nat.lcm (d (i.succAbove j)) (e j)
    ∃ c : ℕ, 0 < q ∧ c < q ∧ Nat.Coprime (c + h i) q ∧
      ∀ n : ℕ, Nat.ModEq q n c ↔ Nat.ModEq W n v ∧
        (∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)) ∧
        (∀ j : Fin k, e j ∣ n + h (i.succAbove j)) := by
  classical
  dsimp only
  have hd0 (j : Fin (k + 1)) : d j ≠ 0 :=
    (hd.1.squarefree_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ j))).ne_zero
  have he0 (j : Fin k) : e j ≠ 0 :=
    (he.1.squarefree_of_dvd (Finset.dvd_prod_of_mem e (Finset.mem_univ j))).ne_zero
  have hdW (j : Fin (k + 1)) : Nat.Coprime (d j) W :=
    Nat.coprime_fintype_prod_left_iff.mp hd.2 j
  have heW (j : Fin k) : Nat.Coprime (e j) W :=
    Nat.coprime_fintype_prod_left_iff.mp he.2 j
  have hneg (m t n : ℕ) (hm : 0 < m) :
      Nat.ModEq m n (m - t % m) ↔ m ∣ n + t := by
    have hres : Nat.ModEq m (m - t % m + t) 0 := by
      have ht := (Nat.mod_modEq t m).add_left (m - t % m)
      rw [Nat.sub_add_cancel (Nat.mod_lt t hm).le] at ht
      exact ht.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m))
    constructor
    · intro hn
      exact Nat.modEq_zero_iff_dvd.mp ((hn.add_right t).trans hres)
    · intro hn
      exact Nat.ModEq.add_right_cancel' t
        ((Nat.modEq_zero_iff_dvd.mpr hn).trans hres.symm)
  let s : Option (Fin k) → ℕ := fun o =>
    o.elim W (fun j => Nat.lcm (d (i.succAbove j)) (e j))
  let a : Option (Fin k) → ℕ := fun o =>
    o.elim v (fun j =>
      Nat.lcm (d (i.succAbove j)) (e j) -
        h (i.succAbove j) % Nat.lcm (d (i.succAbove j)) (e j))
  let l := (Finset.univ : Finset (Option (Fin k))).toList
  have hpos (j : Fin k) : 0 < Nat.lcm (d (i.succAbove j)) (e j) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd0 (i.succAbove j)) (he0 j))
  have hWs (j : Fin k) : Nat.Coprime W (s (some j)) := by
    change Nat.Coprime W (Nat.lcm (d (i.succAbove j)) (e j))
    exact Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul _ _)
      ((hdW (i.succAbove j)).symm.mul_right (heW j).symm)
  have hss (j m : Fin k) (hjm : j ≠ m) :
      Nat.Coprime (s (some j)) (s (some m)) := by
    have hret : i.succAbove j ≠ i.succAbove m :=
      Fin.succAbove_right_injective.ne hjm
    have h₁ : Nat.Coprime (d (i.succAbove j)) (d (i.succAbove m) * e m) :=
      (coprime_of_squarefree_fintype_prod d hd.1 hret).mul_right (hc j m hjm)
    have h₂ : Nat.Coprime (e j) (d (i.succAbove m) * e m) :=
      ((hc m j hjm.symm).symm).mul_right
        (coprime_of_squarefree_fintype_prod e he.1 hjm)
    exact Nat.Coprime.of_dvd (Nat.lcm_dvd_mul _ _) (Nat.lcm_dvd_mul _ _)
      (h₁.mul_left h₂)
  have co : l.Pairwise (fun u z => Nat.Coprime (s u) (s z)) := by
    change ((Finset.univ : Finset (Option (Fin k))).toList).Pairwise _
    refine ((Finset.univ : Finset (Option (Fin k))).nodup_toList).pairwise_of_forall_ne ?_
    intro u hu z hz huz
    cases u with
    | none =>
      cases z with
      | none => exact (huz rfl).elim
      | some j => exact hWs j
    | some j =>
      cases z with
      | none => exact (hWs j).symm
      | some m => exact hss j m (by simpa using huz)
  let c : ℕ := Nat.chineseRemainderOfList a s l co
  have hprod : (l.map s).prod = W * ∏ j : Fin k, Nat.lcm (d (i.succAbove j)) (e j) := by
    simp [l, s]
  have hcrtOption (n : ℕ) :
      Nat.ModEq (W * ∏ j : Fin k, Nat.lcm (d (i.succAbove j)) (e j)) n c ↔
        ∀ o : Option (Fin k), Nat.ModEq (s o) n (a o) := by
    rw [← hprod]
    change Nat.ModEq (l.map s).prod n
      (Nat.chineseRemainderOfList a s l co : ℕ) ↔ _
    constructor
    · intro hn o
      have ho : o ∈ l := by simp [l]
      exact ((Nat.modEq_list_map_prod_iff co).mp hn o ho).trans
        ((Nat.chineseRemainderOfList a s l co).property o ho)
    · intro hn
      exact Nat.chineseRemainderOfList_modEq_unique a s l co (fun o _ => hn o)
  have hclass (n : ℕ) :
      Nat.ModEq (W * ∏ j : Fin k, Nat.lcm (d (i.succAbove j)) (e j)) n c ↔
        Nat.ModEq W n v ∧
          (∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)) ∧
          (∀ j : Fin k, e j ∣ n + h (i.succAbove j)) := by
    rw [hcrtOption]
    constructor
    · intro hn
      refine ⟨hn none, ?_, ?_⟩
      · intro j
        exact (Nat.lcm_dvd_iff.mp ((hneg _ _ _ (hpos j)).mp (hn (some j)))).1
      · intro j
        exact (Nat.lcm_dvd_iff.mp ((hneg _ _ _ (hpos j)).mp (hn (some j)))).2
    · rintro ⟨hn, hdn, hen⟩ o
      cases o with
      | none => exact hn
      | some j =>
        exact (hneg _ _ _ (hpos j)).mpr (Nat.lcm_dvd (hdn j) (hen j))
  have hcclass := (hclass c).mp (Nat.ModEq.refl c)
  have hcW : Nat.Coprime (c + h i) W := by
    rw [Nat.coprime_iff_gcd_eq_one, (hcclass.1.add_right (h i)).gcd_eq]
    exact hv
  have hclcm (j : Fin k) :
      Nat.Coprime (c + h i) (Nat.lcm (d (i.succAbove j)) (e j)) := by
    apply Nat.coprime_of_dvd
    intro p hp hpi hplcm
    have hpj : p ∣ c + h (i.succAbove j) :=
      dvd_trans hplcm (Nat.lcm_dvd (hcclass.2.1 j) (hcclass.2.2 j))
    have hdist : p ∣ Nat.dist (h i) (h (i.succAbove j)) := by
      rw [← Nat.dist_add_add_left c, Nat.dist]
      exact dvd_add (Nat.dvd_sub hpi hpj) (Nat.dvd_sub hpj hpi)
    have hij : h i ≠ h (i.succAbove j) := hinj.ne (Fin.ne_succAbove i j)
    have hpW := hcover i (i.succAbove j) hij p hp hdist
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpi hpW hcW
  have hq : 0 < W * ∏ j : Fin k, Nat.lcm (d (i.succAbove j)) (e j) :=
    Nat.mul_pos hW (Finset.prod_pos fun j _ => hpos j)
  have hlt : c < W * ∏ j : Fin k, Nat.lcm (d (i.succAbove j)) (e j) := by
    rw [← hprod]
    apply Nat.chineseRemainderOfList_lt_prod a s l co
    intro o _
    cases o with
    | none => exact hW.ne'
    | some j => exact (hpos j).ne'
  exact ⟨c, hq, hlt,
    hcW.mul_right (Nat.coprime_fintype_prod_right_iff.mpr hclcm), hclass⟩

open Classical in
theorem selberg_mixed_vonMangoldt_real_interval_crt
    {k : ℕ} (h : Fin (k + 1) → ℕ) (hinj : Function.Injective h)
    (i : Fin (k + 1))
    (D : Finset (Fin (k + 1) → ℕ)) (E : Finset (Fin k → ℕ))
    (lamOuter : (Fin (k + 1) → ℕ) → ℝ)
    (lamInner : (Fin k → ℕ) → ℝ)
    (W v : ℕ) (hW : 0 < W)
    (hD : ∀ d ∈ D,
      Squarefree (∏ j, d j) ∧ Nat.Coprime (∏ j, d j) W)
    (hE : ∀ e ∈ E,
      Squarefree (∏ j, e j) ∧ Nat.Coprime (∏ j, e j) W)
    (hcover : ∀ a b : Fin (k + 1), h a ≠ h b → ∀ p : ℕ,
      p.Prime → p ∣ Nat.dist (h a) (h b) → p ∣ W)
    (hv : Nat.Coprime (v + h i) W)
    (x : ℝ) (_hx : 0 < x)
    (hsmall : ∀ d ∈ D, (d i : ℝ) < x + (h i : ℝ)) :
    let I := Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
    let Dface := D.filter (fun d => d i = 1)
    let outerRoot : ℕ → ℝ := fun n =>
      ∑ d ∈ D, if ∀ j, d j ∣ n + h j then lamOuter d else 0
    let faceRoot : ℕ → ℝ := fun n =>
      ∑ d ∈ Dface,
        if ∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)
        then lamOuter d else 0
    let innerRoot : ℕ → ℝ := fun n =>
      ∑ e ∈ E, if ∀ j, e j ∣ n + h (i.succAbove j) then lamInner e else 0
    let modulus : (Fin (k + 1) → ℕ) → (Fin k → ℕ) → ℕ := fun d e =>
      W * ∏ j : Fin k, Nat.lcm (d (i.succAbove j)) (e j)
    let mean : ℕ → ℝ := fun q =>
      (∑ n ∈ I,
        if Nat.Coprime (n + h i) q then ArithmeticFunction.vonMangoldt (n + h i)
        else 0) / (q.totient : ℝ)
    let primePowerCorrection : ℝ :=
      ∑ n ∈ I, if Nat.ModEq W n v then
        (ArithmeticFunction.vonMangoldt (n + h i) -
          (if Nat.Prime (n + h i) then Real.log ((n + h i : ℕ) : ℝ) else 0)) *
          (outerRoot n - faceRoot n) * innerRoot n
        else 0
    (∀ n ∈ I, Nat.Prime (n + h i) → outerRoot n = faceRoot n) ∧
      ∃ residue : (Fin (k + 1) → ℕ) → (Fin k → ℕ) → ℕ,
        (∀ d ∈ Dface, ∀ e ∈ E,
          (∀ a b : Fin k, a ≠ b → Nat.Coprime (d (i.succAbove a)) (e b)) →
          0 < modulus d e ∧ residue d e < modulus d e ∧
            Nat.Coprime (residue d e + h i) (modulus d e) ∧
            ∀ n : ℕ,
              Nat.ModEq (modulus d e) n (residue d e) ↔
                Nat.ModEq W n v ∧
                  (∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)) ∧
                  (∀ j : Fin k, e j ∣ n + h (i.succAbove j))) ∧
        (∑ n ∈ I, if Nat.ModEq W n v then
          ArithmeticFunction.vonMangoldt (n + h i) * outerRoot n * innerRoot n
          else 0) =
          (∑ d ∈ Dface, ∑ e ∈ E,
            if ∀ a b : Fin k, a ≠ b → Nat.Coprime (d (i.succAbove a)) (e b)
            then lamOuter d * lamInner e *
              (mean (modulus d e) +
                ((∑ n ∈ I,
                  if Nat.ModEq (modulus d e) (n + h i) (residue d e + h i)
                  then ArithmeticFunction.vonMangoldt (n + h i) else 0) -
                    mean (modulus d e)))
            else 0) + primePowerCorrection := by
  intro I Dface outerRoot faceRoot innerRoot modulus mean primePowerCorrection
  have hprime : ∀ n ∈ I, Nat.Prime (n + h i) → outerRoot n = faceRoot n := by
    intro n hn hp
    exact mixedFace_eq_on_prime h i D lamOuter x n (Finset.mem_Icc.mp hn).1 hp hsmall
  have hpair (d : Fin (k + 1) → ℕ) (hd : d ∈ Dface)
      (e : Fin k → ℕ) (he : e ∈ E)
      (hc : ∀ a b : Fin k, a ≠ b → Nat.Coprime (d (i.succAbove a)) (e b)) :
      ∃ c : ℕ, 0 < modulus d e ∧ c < modulus d e ∧
        Nat.Coprime (c + h i) (modulus d e) ∧
        ∀ n : ℕ, Nat.ModEq (modulus d e) n c ↔
          Nat.ModEq W n v ∧
            (∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)) ∧
            (∀ j : Fin k, e j ∣ n + h (i.succAbove j)) :=
    mixedPair_crt h hinj i d e W v hW (hD d (Finset.mem_filter.mp hd).1)
      (hE e he) hc hcover hv
  let residue : (Fin (k + 1) → ℕ) → (Fin k → ℕ) → ℕ := fun d e =>
    if hd : d ∈ Dface then
      if he : e ∈ E then
        if hc : ∀ a b : Fin k, a ≠ b → Nat.Coprime (d (i.succAbove a)) (e b)
        then Classical.choose (hpair d hd e he hc) else 0
      else 0
    else 0
  have hresidue (d : Fin (k + 1) → ℕ) (hd : d ∈ Dface)
      (e : Fin k → ℕ) (he : e ∈ E)
      (hc : ∀ a b : Fin k, a ≠ b → Nat.Coprime (d (i.succAbove a)) (e b)) :
      0 < modulus d e ∧ residue d e < modulus d e ∧
        Nat.Coprime (residue d e + h i) (modulus d e) ∧
        ∀ n : ℕ, Nat.ModEq (modulus d e) n (residue d e) ↔
          Nat.ModEq W n v ∧
            (∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)) ∧
            (∀ j : Fin k, e j ∣ n + h (i.succAbove j)) := by
    simpa only [residue, dite_eq_left hd, dite_eq_left he, dite_eq_left hc] using
      Classical.choose_spec (hpair d hd e he hc)
  refine ⟨hprime, residue, hresidue, ?_⟩
  have hface :
      (∑ n ∈ I, if Nat.ModEq W n v then
        ArithmeticFunction.vonMangoldt (n + h i) * faceRoot n * innerRoot n
        else 0) =
        ∑ d ∈ Dface, ∑ e ∈ E,
          if ∀ a b : Fin k, a ≠ b → Nat.Coprime (d (i.succAbove a)) (e b)
          then lamOuter d * lamInner e *
            (mean (modulus d e) +
              ((∑ n ∈ I,
                if Nat.ModEq (modulus d e) (n + h i) (residue d e + h i)
                then ArithmeticFunction.vonMangoldt (n + h i) else 0) -
                  mean (modulus d e)))
          else 0 := by
    dsimp only [faceRoot, innerRoot]
    rw [mixedFace_sum_expand]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    by_cases hc : ∀ a b : Fin k, a ≠ b → Nat.Coprime (d (i.succAbove a)) (e b)
    · rw [ite_eq_left hc, ← add_sub_assoc, add_sub_cancel_left]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      have hclass := (hresidue d hd e he hc).2.2.2 n
      have hshift : Nat.ModEq (modulus d e) (n + h i) (residue d e + h i) ↔
          Nat.ModEq (modulus d e) n (residue d e) :=
        Nat.ModEq.add_iff_right (Nat.ModEq.refl (h i))
      simp only [hshift, hclass]
    · rw [ite_eq_right hc]
      have hzero : (∑ n ∈ I,
          if Nat.ModEq W n v ∧
            (∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)) ∧
            (∀ j : Fin k, e j ∣ n + h (i.succAbove j))
          then ArithmeticFunction.vonMangoldt (n + h i) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro n _
        apply ite_eq_right
        intro hconditions
        exact hc (mixedPair_compatible h hinj i d e W
          (hD d (Finset.mem_filter.mp hd).1).2 hcover n
          hconditions.2.1 hconditions.2.2)
      rw [hzero, mul_zero]
  have hcorrection :
      (∑ n ∈ I, if Nat.ModEq W n v then
        ArithmeticFunction.vonMangoldt (n + h i) * outerRoot n * innerRoot n
        else 0) =
        (∑ n ∈ I, if Nat.ModEq W n v then
          ArithmeticFunction.vonMangoldt (n + h i) * faceRoot n * innerRoot n
          else 0) + primePowerCorrection := by
    dsimp only [primePowerCorrection]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnv : Nat.ModEq W n v
    · simp only [hnv, ite_true]
      by_cases hp : Nat.Prime (n + h i)
      · rw [hprime n hn hp]
        ring
      · simp only [hp, ite_false, sub_zero]
        ring
    · simp only [hnv, ite_false, add_zero]
  exact hcorrection.trans (congrArg (fun s : ℝ => s + primePowerCorrection) hface)

theorem actual_modulus_pairwise_coprime_lcm
    {k : ℕ} (d e : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (he : Squarefree (∏ i, e i))
    (hcross : ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j)) :
    Set.Pairwise ((Finset.univ : Finset (Fin k)) : Set (Fin k))
      (Function.onFun Nat.Coprime (fun i => Nat.lcm (d i) (e i))) := by
  intro i _ j _ hij
  have hdd := coprime_of_squarefree_fintype_prod d hd hij
  have hee := coprime_of_squarefree_fintype_prod e he hij
  have hi : Nat.Coprime (d i) (d j * e j) := hdd.mul_right (hcross i j hij)
  have hj : Nat.Coprime (e i) (d j * e j) :=
    (hcross j i hij.symm).symm.mul_right hee
  exact Nat.Coprime.of_dvd (Nat.lcm_dvd_mul (d i) (e i))
    (Nat.lcm_dvd_mul (d j) (e j)) (hi.mul_left hj)

theorem actual_modulus_coprime_W_prod_lcm
    {k : ℕ} (W : ℕ) (d e : Fin k → ℕ)
    (hd : Nat.Coprime (∏ i, d i) W) (he : Nat.Coprime (∏ i, e i) W) :
    Nat.Coprime W (∏ i, Nat.lcm (d i) (e i)) := by
  apply Nat.Coprime.prod_right
  intro i _
  have hWd := (Nat.coprime_fintype_prod_left_iff.mp hd i).symm
  have hWe := (Nat.coprime_fintype_prod_left_iff.mp he i).symm
  exact Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul (d i) (e i))
    (hWd.mul_right hWe)

theorem actual_modulus_eq_product
    {k : ℕ} (W : ℕ) (d e : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i) ∧ Nat.Coprime (∏ i, d i) W)
    (he : Squarefree (∏ i, e i) ∧ Nat.Coprime (∏ i, e i) W)
    (hcross : ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j)) :
    Nat.lcm W (Nat.lcm (∏ i, d i) (∏ i, e i)) =
      W * ∏ i, Nat.lcm (d i) (e i) := by
  classical
  have hpair := actual_modulus_pairwise_coprime_lcm d e hd.1 he.1 hcross
  have hprod : (∏ i, Nat.lcm (d i) (e i)) =
      Nat.lcm (∏ i, d i) (∏ i, e i) := by
    apply Nat.dvd_antisymm
    · rw [← Finset.lcm_eq_prod hpair]
      apply Finset.lcm_dvd
      intro i _
      exact Nat.lcm_dvd
        ((Finset.dvd_prod_of_mem d (Finset.mem_univ i)).trans (Nat.dvd_lcm_left _ _))
        ((Finset.dvd_prod_of_mem e (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _))
    · apply Nat.lcm_dvd
      · exact Finset.prod_dvd_prod_of_dvd d (fun i => Nat.lcm (d i) (e i))
          (fun i _ => Nat.dvd_lcm_left (d i) (e i))
      · exact Finset.prod_dvd_prod_of_dvd e (fun i => Nat.lcm (d i) (e i))
          (fun i _ => Nat.dvd_lcm_right (d i) (e i))
  rw [← hprod]
  exact (actual_modulus_coprime_W_prod_lcm W d e hd.2 he.2).lcm_eq_mul

theorem finMulAntidiag_filter_coordinate
    {r n a : ℕ} {i : Fin (r + 1)} :
    {d ∈ (r + 1).finMulAntidiag n | d i = a} =
      if a ∣ n then (r.finMulAntidiag (n / a)).map
        ⟨i.insertNth a, Fin.insertNth_right_injective _⟩ else ∅ := by
  classical
  ext d
  obtain ⟨⟨b, d⟩, rfl⟩ := (Fin.insertNthEquiv (fun _ ↦ ℕ) i).surjective d
  have hinsert : (Fin.insertNthEquiv (fun _ ↦ ℕ) i) (b, d) =
      i.insertNth b d := rfl
  rw [hinsert]
  simp_rw [Finset.mem_filter, mem_ite, Finset.mem_map,
    Function.Embedding.coeFn_mk, Nat.mem_finMulAntidiag, Finset.notMem_empty,
    imp_false, not_not, show ∀ p q, (p → q) ∧ p ↔ p ∧ q by grind,
    Fin.insertNth_apply_same, Fin.prod_insertNth, Fin.insertNth_inj]
  constructor
  · rintro ⟨⟨rfl, hn⟩, rfl⟩
    grind [dvd_mul_right, mul_ne_zero_iff, Nat.mul_div_cancel_left]
  · rintro ⟨han, e, ⟨he, hna⟩, rfl, rfl⟩
    rw [he, Nat.mul_div_cancel' han]
    grind [Nat.div_ne_zero_iff.mp hna]

theorem zeta_pow_eq_card_finMulAntidiag {r n : ℕ} :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ r) n =
      (r.finMulAntidiag n).card := by
  classical
  induction r generalizing n with
  | zero =>
      by_cases hn : n = 1
      · rw [hn, pow_zero, ArithmeticFunction.one_one,
          Nat.finMulAntidiag_one, Finset.card_singleton]
      · rw [pow_zero, ArithmeticFunction.one_apply_ne hn,
          Nat.finMulAntidiag_zero_left hn, Finset.card_empty]
  | succ r ih =>
      obtain rfl | hn := eq_or_ne n 0
      · exact ArithmeticFunction.map_zero
      obtain rfl | hr := eq_or_ne r 0
      · rw [pow_one, ArithmeticFunction.zeta_apply_ne hn]
        refine (Finset.card_eq_one.mpr ⟨fun _ ↦ n, ?_⟩).symm
        ext d
        rw [Nat.mem_finMulAntidiag, Fin.prod_univ_one, and_iff_left hn,
          Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun i ↦ (congrArg d (Fin.fin_one_eq_zero i)).trans h,
          fun h ↦ congrFun h 0⟩
      rw [pow_succ, ArithmeticFunction.mul_apply,
        Finset.card_eq_sum_card_image (fun d ↦ d (Fin.last r)),
        Nat.image_apply_finMulAntidiag (by omega),
        Nat.sum_divisorsAntidiagonal'
          (fun a b ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ r) a *
            ArithmeticFunction.zeta b)]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Nat.mem_divisors] at ha
      rw [finMulAntidiag_filter_coordinate, ite_eq_left ha.1, Finset.card_map, ih,
        ArithmeticFunction.zeta_apply_ne (gap186NeZeroOfDvdNeZero hn ha.1), mul_one]

theorem one_le_zeta_pow {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    1 ≤ ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ r) n := by
  classical
  rw [zeta_pow_eq_card_finMulAntidiag, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  refine ⟨fun i ↦ if i = (⟨0, hr⟩ : Fin r) then n else 1, ?_⟩
  rw [Nat.mem_finMulAntidiag]
  exact ⟨by simp [Finset.prod_ite_eq' Finset.univ (⟨0, hr⟩ : Fin r) (fun _ ↦ n)], hn.ne'⟩

theorem product_lcm_fiber_card_le
    {k : ℕ} (hk : 0 < k) (W : ℕ) (hW : 0 < W)
    (D E : Finset (Fin k → ℕ))
    (hD : ∀ d ∈ D, (∀ i, 0 < d i) ∧ Nat.Coprime (∏ i, d i) W)
    (hE : ∀ e ∈ E, (∀ i, 0 < e i) ∧ Nat.Coprime (∏ i, e i) W)
    (q : ℕ) :
    (((D.product E).filter fun p =>
      W * ∏ i, Nat.lcm (p.1 i) (p.2 i) = q).card) ≤
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (3 * k)) q := by
  classical
  set F := (D.product E).filter fun p => W * ∏ i, Nat.lcm (p.1 i) (p.2 i) = q
  rcases Finset.eq_empty_or_nonempty F with hF | ⟨p₀, hp₀⟩
  · simp [hF]
  obtain ⟨hpD₀, hpE₀⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1
  obtain ⟨hd₀, hdcop₀⟩ := hD p₀.1 hpD₀
  obtain ⟨he₀, hecop₀⟩ := hE p₀.2 hpE₀
  have hqOf : ∀ p ∈ F, W * ∏ i, Nat.lcm (p.1 i) (p.2 i) = q :=
    fun _ hp ↦ (Finset.mem_filter.mp hp).2
  let m := ∏ i, Nat.lcm (p₀.1 i) (p₀.2 i)
  have hm : 0 < m := Finset.prod_pos fun i _ ↦ Nat.lcm_pos (hd₀ i) (he₀ i)
  have hq : q = W * m := (hqOf p₀ hp₀).symm
  have hWm : Nat.Coprime W m :=
    actual_modulus_coprime_W_prod_lcm W p₀.1 p₀.2 hdcop₀ hecop₀
  have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (3 * k)) m ≤
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (3 * k)) q := by
    rw [hq, (ArithmeticFunction.isMultiplicative_zeta.pow (k := 3 * k)).map_mul_of_coprime hWm]
    exact Nat.le_mul_of_pos_left _ (one_le_zeta_pow (by omega) hW)
  refine le_trans ?_ hz
  rw [zeta_pow_eq_card_finMulAntidiag]
  let eqv : Fin 3 × Fin k ≃ Fin (3 * k) := finProdFinEquiv
  let slot : Fin 3 → ℕ → ℕ → ℕ := fun s a b ↦
    if s = 0 then Nat.gcd a b else if s = 1 then a / Nat.gcd a b else b / Nat.gcd a b
  let encode : ((Fin k → ℕ) × (Fin k → ℕ)) → Fin (3 * k) → ℕ := fun p j ↦
    slot (eqv.symm j).1 (p.1 (eqv.symm j).2) (p.2 (eqv.symm j).2)
  apply Finset.card_le_card_of_injOn encode
  · intro p hp
    have hprod : (∏ j, encode p j) =
        ∏ x : Fin 3 × Fin k, slot x.1 (p.1 x.2) (p.2 x.2) :=
      (Fintype.prod_equiv eqv _ (encode p) fun x ↦ by
        simp [encode, Equiv.symm_apply_apply]).symm
    have hlocal : ∀ i, slot 0 (p.1 i) (p.2 i) * slot 1 (p.1 i) (p.2 i) *
        slot 2 (p.1 i) (p.2 i) = Nat.lcm (p.1 i) (p.2 i) := fun i ↦ by
      dsimp [slot]
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left (p.1 i) (p.2 i)),
        ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right (p.1 i) (p.2 i)), Nat.lcm_eq_mul_div]
    have hencode : (∏ j, encode p j) = ∏ i, Nat.lcm (p.1 i) (p.2 i) := by
      rw [hprod, Fintype.prod_prod_type' (fun a b ↦ slot a (p.1 b) (p.2 b)),
        Finset.prod_comm]
      exact Finset.prod_congr rfl fun i _ ↦ (Fin.prod_univ_three _).trans (hlocal i)
    have hmod : ∏ i, Nat.lcm (p.1 i) (p.2 i) = m :=
      Nat.eq_of_mul_eq_mul_left hW (by rw [hqOf p hp, hq])
    exact Nat.mem_finMulAntidiag.mpr ⟨hencode.trans hmod, hm.ne'⟩
  · intro p _ p' _ hencode
    have hslot : ∀ (s : Fin 3) (i : Fin k),
        slot s (p.1 i) (p.2 i) = slot s (p'.1 i) (p'.2 i) := fun s i ↦ by
      simpa only [encode, Equiv.symm_apply_apply] using congrFun hencode (eqv (s, i))
    have hcoords : ∀ i, p.1 i = p'.1 i ∧ p.2 i = p'.2 i := by
      intro i
      have hg := hslot 0 i
      have ha := hslot 1 i
      norm_num [slot] at hg ha
      have hb : p.2 i / Nat.gcd (p.1 i) (p.2 i) =
          p'.2 i / Nat.gcd (p'.1 i) (p'.2 i) := by
        simpa [slot, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
          using hslot 2 i
      exact ⟨by
        rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left (p.1 i) (p.2 i)),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left (p'.1 i) (p'.2 i)), ha, hg], by
        rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right (p.1 i) (p.2 i)),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_right (p'.1 i) (p'.2 i)), hb, hg]⟩
    ext i
    · exact (hcoords i).1
    · exact (hcoords i).2

theorem selberg_actual_modulus_fiber_card_le_zeta_pow
    {k : ℕ} (hk : 0 < k) (W : ℕ) (hW : 0 < W)
    (D E : Finset (Fin k → ℕ))
    (hD : ∀ d ∈ D,
      Squarefree (∏ i, d i) ∧ Nat.Coprime (∏ i, d i) W)
    (hE : ∀ e ∈ E,
      Squarefree (∏ i, e i) ∧ Nat.Coprime (∏ i, e i) W)
    (gate : (Fin k → ℕ) → (Fin k → ℕ) → Prop)
    [DecidableRel gate]
    (hcross : ∀ d ∈ D, ∀ e ∈ E, gate d e →
      ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j))
    (q : ℕ) :
    (((D.product E).filter fun p => gate p.1 p.2 ∧
      Nat.lcm W (Nat.lcm (∏ i, p.1 i) (∏ i, p.2 i)) = q).card) ≤
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (3 * k)) q) := by
  classical
  have hpos {d : Fin k → ℕ} (hd : Squarefree (∏ i, d i)) : ∀ i, 0 < d i := by
    intro i
    exact Nat.pos_of_ne_zero
      ((Finset.prod_ne_zero_iff.mp hd.ne_zero) i (Finset.mem_univ i))
  refine (Finset.card_le_card ?_).trans
    (product_lcm_fiber_card_le hk W hW D E
      (fun d hd ↦ ⟨hpos (hD d hd).1, (hD d hd).2⟩)
      (fun e he ↦ ⟨hpos (hE e he).1, (hE e he).2⟩) q)
  intro p hp
  obtain ⟨hpDE, hgate, hq⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpD, hpE⟩ := Finset.mem_product.mp hpDE
  refine Finset.mem_filter.mpr ⟨hpDE, ?_⟩
  rw [← actual_modulus_eq_product W p.1 p.2 (hD p.1 hpD) (hE p.2 hpE)
    (hcross p.1 hpD p.2 hpE hgate)]
  exact hq

theorem selberg_actual_modulus_weighted_error_le
    {k : ℕ} (hk : 0 < k) (W : ℕ) (hW : 0 < W)
    (D E : Finset (Fin k → ℕ))
    (hD : ∀ d ∈ D,
      Squarefree (∏ i, d i) ∧ Nat.Coprime (∏ i, d i) W)
    (hE : ∀ e ∈ E,
      Squarefree (∏ i, e i) ∧ Nat.Coprime (∏ i, e i) W)
    (gate : (Fin k → ℕ) → (Fin k → ℕ) → Prop)
    [DecidableRel gate]
    (hcross : ∀ d ∈ D, ∀ e ∈ E, gate d e →
      ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j))
    (lam mu : (Fin k → ℕ) → ℝ)
    (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hlam : ∀ d ∈ D, |lam d| ≤ B₁)
    (hmu : ∀ e ∈ E, |mu e| ≤ B₂)
    (Q : Finset ℕ) (delta : ℕ → ℝ)
    (hdelta : ∀ q ∈ Q, 0 ≤ delta q)
    (hmoduli : ∀ d ∈ D, ∀ e ∈ E, gate d e →
      Nat.lcm W (Nat.lcm (∏ i, d i) (∏ i, e i)) ∈ Q) :
    (∑ p ∈ (D.product E).filter (fun p => gate p.1 p.2),
      |lam p.1| * |mu p.2| *
        delta (Nat.lcm W (Nat.lcm (∏ i, p.1 i) (∏ i, p.2 i)))) ≤
      B₁ * B₂ * ∑ q ∈ Q,
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (3 * k)) q : ℕ) : ℝ) *
          delta q := by
  classical
  let S := (D.product E).filter fun p => gate p.1 p.2
  let mod : ((Fin k → ℕ) × (Fin k → ℕ)) → ℕ := fun p ↦
    Nat.lcm W (Nat.lcm (∏ i, p.1 i) (∏ i, p.2 i))
  have hmaps : ∀ p ∈ S, mod p ∈ Q := by
    intro p hp
    obtain ⟨hpDE, hgate⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpD, hpE⟩ := Finset.mem_product.mp hpDE
    exact hmoduli p.1 hpD p.2 hpE hgate
  change (∑ p ∈ S, |lam p.1| * |mu p.2| * delta (mod p)) ≤ _
  trans B₁ * B₂ * ∑ p ∈ S, delta (mod p)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hpDE, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpD, hpE⟩ := Finset.mem_product.mp hpDE
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hlam p.1 hpD) (hmu p.2 hpE) (abs_nonneg _) hB₁)
      (hdelta (mod p) (hmaps p hp))
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB₁ hB₂)
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps delta]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hdelta q hq)
    simp only [S, mod, Finset.filter_filter]
    exact_mod_cast selberg_actual_modulus_fiber_card_le_zeta_pow
      hk W hW D E hD hE gate hcross q

def exceptionalBinAuxRadius (j : Fin 1024) : ℚ :=
  (1 - 2 * (11 / 40 : ℚ) - exceptionalBinRight j) / 2 - 1 / 10000

def exceptionalLogUpper21 (t : ℚ) : ℚ :=
  ∑ m ∈ Finset.Icc (1 : ℕ) 21, (-1 : ℚ) ^ (m + 1) * t ^ m / (m : ℚ)

def exceptionalBinCeiling (j : Fin 1024) : ℤ :=
  ⌈(10 : ℚ) ^ 25 *
    (24 * exceptionalBinStep *
      exceptionalLogUpper21 ((exceptionalBinRight j - 2 * (9519 / 50000 : ℚ)) /
        (9519 / 50000 : ℚ)) /
      (5 * exceptionalBinRight j * ((2249 / 5000 : ℚ) - exceptionalBinRight j)))⌉

def exceptionalBinRationalSum : ℚ :=
  (∑ j : Fin 1024, (exceptionalBinCeiling j : ℚ)) / (10 : ℚ) ^ 25

theorem exceptionalBin_margins (j : Fin 1024) :
    0 < exceptionalBinStep ∧
      2 * (9519 / 50000 : ℚ) < exceptionalBinRight j ∧
      exceptionalBinRight j ≤ (40481 / 100000 : ℚ) ∧
      (4499 / 200000 : ℚ) ≤ exceptionalBinAuxRadius j ∧
      exceptionalBinAuxRadius j < (863 / 25000 : ℚ) ∧
      (863 / 25000 : ℚ) < (19037 / 100000 : ℚ) ∧
      (19037 / 100000 : ℚ) < (9519 / 50000 : ℚ) ∧
      exceptionalBinRight j + 2 * (11 / 40 : ℚ) + 2 * exceptionalBinAuxRadius j =
        1 - (1 / 5000 : ℚ) ∧
      0 ≤ (exceptionalBinRight j - 2 * (9519 / 50000 : ℚ)) /
        (9519 / 50000 : ℚ) ∧
      (exceptionalBinRight j - 2 * (9519 / 50000 : ℚ)) /
        (9519 / 50000 : ℚ) < 1 := by
  have hj0 : (0 : ℚ) ≤ (j.val : ℚ) := Nat.cast_nonneg _
  have hj1 : (j.val : ℚ) ≤ 1023 := by exact_mod_cast (Nat.le_pred_of_lt j.isLt)
  norm_num [exceptionalBinStep, exceptionalBinRight, exceptionalBinAuxRadius]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    ⟨by linarith, by linarith⟩⟩

theorem sum_fin_mul_eq_sum_fin_prod {m n : ℕ} (f : Fin (m * n) → ℤ) :
    (∑ j : Fin (m * n), f j) =
      ∑ b : Fin m, ∑ k : Fin n, f (finProdFinEquiv (b, k)) :=
  (finProdFinEquiv.sum_comp f).symm.trans
    (Fintype.sum_prod_type (fun p : Fin m × Fin n => f (finProdFinEquiv p)))

theorem exceptionalBinCeiling_double_sum :
    (∑ b : Fin 32, ∑ k : Fin 32,
      exceptionalBinCeiling (finProdFinEquiv (b, k))) =
        (3361336040272905676441604 : ℤ) := by
  decide +kernel

theorem exceptionalBinRationalSum_value :
    exceptionalBinRationalSum =
        (840334010068226419110401 : ℚ) / 2500000000000000000000000 ∧
      exceptionalBinRationalSum < (337 / 1000 : ℚ) ∧
      (201 / 200 : ℚ) * (337 / 1000 : ℚ) < (17 / 50 : ℚ) := by
  have hQ : exceptionalBinRationalSum =
      (840334010068226419110401 : ℚ) / 2500000000000000000000000 := by
    rw [exceptionalBinRationalSum, ← Int.cast_sum,
      sum_fin_mul_eq_sum_fin_prod (m := 32) (n := 32), exceptionalBinCeiling_double_sum]
    norm_num
  exact ⟨hQ, by rw [hQ]; norm_num, by norm_num⟩

theorem exceptional_log_upper21 (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    Real.log (1 + t) ≤
      ∑ m ∈ Finset.Icc (1 : ℕ) 21, (-1 : ℝ) ^ (m + 1) * t ^ m / (m : ℝ) := by
  let f : ℕ → ℝ := fun n => t ^ (n + 1) / ((n : ℝ) + 1)
  have hanti : Antitone f := by
    refine antitone_nat_of_succ_le fun n => ?_
    dsimp only [f]
    refine div_le_div₀ (pow_nonneg ht _) ?_ (by positivity) ?_
    · exact pow_le_pow_of_le_one ht ht1.le (Nat.le_succ _)
    · exact add_le_add (Nat.cast_le.mpr (Nat.le_succ n)) le_rfl
  have hseries : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * f n) (Real.log (1 + t)) := by
    have h : HasSum (fun n : ℕ => -((-t) ^ (n + 1) / ((n : ℝ) + 1)))
        (Real.log (1 + t)) := by
      simpa only [neg_neg, sub_neg_eq_add] using
        (Real.hasSum_pow_div_log_of_abs_lt_one
          (x := -t) (by rwa [abs_neg, abs_of_nonneg ht])).neg
    refine h.congr_fun fun n => ?_
    dsimp only [f]
    rw [neg_pow t (n + 1), pow_succ (-1 : ℝ) n]
    ring
  calc
    Real.log (1 + t) ≤ ∑ n ∈ Finset.range 21, (-1 : ℝ) ^ n * f n :=
      Antitone.tendsto_le_alternating_series hseries.tendsto_sum_nat hanti 10
    _ = ∑ m ∈ Finset.Icc (1 : ℕ) 21, (-1 : ℝ) ^ (m + 1) * t ^ m / (m : ℝ) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl
      intro n _
      simp only [f, Nat.add_comm 1 n, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

theorem exceptionalPairDensity_monotone :
    MonotoneOn
      (fun s : ℝ => Real.log ((s - (9519 / 50000 : ℝ)) / (9519 / 50000 : ℝ)) / s)
      (Set.Icc (2 * (9519 / 50000 : ℝ)) (40481 / 100000 : ℝ)) := by
  let ξ : ℝ := 9519 / 50000
  let a : ℝ := 40481 / 100000
  let f : ℝ → ℝ := fun s => Real.log ((s - ξ) / ξ) / s
  have hξ : 0 < ξ := by norm_num [ξ]
  have ha : a < 3 * ξ := by norm_num [a, ξ]
  have hpos (s : ℝ) (hs : s ∈ Set.Icc (2 * ξ) a) :
      0 < s ∧ 0 < s - ξ := by
    constructor <;> linarith [hs.1]
  have hderiv (s : ℝ) (hs : s ∈ Set.Icc (2 * ξ) a) :
      HasDerivAt f ((s / (s - ξ) - Real.log ((s - ξ) / ξ)) / s ^ 2) s := by
    obtain ⟨hspos, hsub⟩ := hpos s hs
    have hlog := (((hasDerivAt_id' s).sub_const ξ).div_const ξ).log
      (ne_of_gt (div_pos hsub hξ))
    rw [div_div_div_cancel_right₀ hξ.ne', one_div] at hlog
    simpa only [f, inv_mul_eq_div, mul_one] using
      hlog.fun_div (hasDerivAt_id' s) hspos.ne'
  change MonotoneOn f (Set.Icc (2 * ξ) a)
  refine (strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_).monotoneOn
  · intro s hs
    exact (hderiv s hs).continuousAt.continuousWithinAt
  · intro s hs
    have hs' : s ∈ Set.Icc (2 * ξ) a := interior_subset hs
    obtain ⟨hspos, hsub⟩ := hpos s hs'
    have hqlt : (s - ξ) / ξ < 2 :=
      (div_lt_iff₀ hξ).2 (by linarith [hs'.2])
    have hloglt : Real.log ((s - ξ) / ξ) < 1 :=
      (Real.log_le_sub_one_of_pos (div_pos hsub hξ)).trans_lt (by linarith)
    have hratio : 1 < s / (s - ξ) :=
      (one_lt_div hsub).2 (sub_lt_self s hξ)
    rw [(hderiv s hs').deriv]
    exact div_pos (sub_pos.mpr (hloglt.trans hratio)) (pow_pos hspos 2)

theorem exceptionalBin_integral_upper (j : Fin 1024) :
    let D : ℝ → ℝ :=
      fun s => Real.log ((s - (9519 / 50000 : ℝ)) / (9519 / 50000 : ℝ)) / s
    let l : ℝ := (exceptionalBinRight j : ℝ) - (exceptionalBinStep : ℝ)
    let u : ℝ := (exceptionalBinRight j : ℝ)
    0 ≤ (∫ s in l..u, D s) ∧
      (12 / 5 : ℝ) * (exceptionalBinAuxRadius j : ℝ)⁻¹ *
          (∫ s in l..u, D s) ≤
        (exceptionalBinCeiling j : ℝ) / (10 : ℝ) ^ 25 := by
  intro D l u
  rcases exceptionalBin_margins j with
    ⟨hstepQ, _, huTopQ, hzQ, _, _, _, _, htQ, ht1Q⟩
  have hstep : 0 < (exceptionalBinStep : ℝ) := Rat.cast_pos.mpr hstepQ
  have huUpper : u ≤ (40481 / 100000 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, u] using
      (Rat.cast_le (K := ℝ)).mpr huTopQ
  have hz : 0 < (exceptionalBinAuxRadius j : ℝ) :=
    Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hzQ)
  have hleft : l = 2 * (9519 / 50000 : ℝ) +
      (j.val : ℝ) * (exceptionalBinStep : ℝ) := by
    dsimp only [l, exceptionalBinRight]
    push_cast
    ring
  have hlLower : 2 * (9519 / 50000 : ℝ) ≤ l := by
    rw [hleft]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep.le)
  have hlu : l ≤ u := sub_le_self _ hstep.le
  have huPos : 0 < u :=
    lt_of_lt_of_le (by norm_num) (hlLower.trans hlu)
  have hwidth : u - l = (exceptionalBinStep : ℝ) := sub_sub_cancel _ _
  have hsub : Set.Icc l u ⊆
      Set.Icc (2 * (9519 / 50000 : ℝ)) (40481 / 100000 : ℝ) :=
    Set.Icc_subset_Icc hlLower huUpper
  have hmono : MonotoneOn D
      (Set.Icc (2 * (9519 / 50000 : ℝ)) (40481 / 100000 : ℝ)) :=
    exceptionalPairDensity_monotone
  have hbase : D (2 * (9519 / 50000 : ℝ)) = 0 := by norm_num [D]
  have hbaseMem : 2 * (9519 / 50000 : ℝ) ∈
      Set.Icc (2 * (9519 / 50000 : ℝ)) (40481 / 100000 : ℝ) := by
    norm_num
  have hnonneg : ∀ s ∈ Set.Icc l u, 0 ≤ D s := by
    intro s hs
    have hs' := hsub hs
    simpa only [hbase] using hmono hbaseMem hs' hs'.1
  have hint : IntervalIntegrable D MeasureTheory.volume l u := by
    apply MonotoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hlu]
    exact hmono.mono hsub
  have hupper : (∫ s in l..u, D s) ≤ (exceptionalBinStep : ℝ) * D u := by
    calc
      _ ≤ ∫ _s in l..u, D u :=
        intervalIntegral.integral_mono_on hlu hint intervalIntegrable_const
          (fun s hs => hmono (hsub hs) (hsub ⟨hlu, le_rfl⟩) hs.2)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, hwidth]
  let t : ℚ := (exceptionalBinRight j - 2 * (9519 / 50000 : ℚ)) /
    (9519 / 50000 : ℚ)
  have harg : 1 + (t : ℝ) =
      (u - (9519 / 50000 : ℝ)) / (9519 / 50000 : ℝ) := by
    dsimp only [t, u]
    push_cast
    ring
  have hlog : Real.log ((u - (9519 / 50000 : ℝ)) / (9519 / 50000 : ℝ)) ≤
      (exceptionalLogUpper21 t : ℝ) := by
    simpa only [exceptionalLogUpper21, Rat.cast_sum, Rat.cast_div, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, harg] using
      exceptional_log_upper21 (t : ℝ) (Rat.cast_nonneg.mpr htQ)
        (by exact_mod_cast ht1Q)
  have hzEq : (exceptionalBinAuxRadius j : ℝ) =
      ((2249 / 5000 : ℝ) - u) / 2 := by
    dsimp only [exceptionalBinAuxRadius, u]
    push_cast
    ring
  let q : ℚ := 24 * exceptionalBinStep * exceptionalLogUpper21 t /
    (5 * exceptionalBinRight j * ((2249 / 5000 : ℚ) - exceptionalBinRight j))
  have hqcast : (q : ℝ) =
      24 * (exceptionalBinStep : ℝ) * (exceptionalLogUpper21 t : ℝ) /
        (5 * u * ((2249 / 5000 : ℝ) - u)) := by
    simp only [q, u, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat]
  have hscaled : (12 / 5 : ℝ) * (exceptionalBinAuxRadius j : ℝ)⁻¹ *
      (∫ s in l..u, D s) ≤ (q : ℝ) := by
    calc
      _ ≤ (12 / 5 : ℝ) * (exceptionalBinAuxRadius j : ℝ)⁻¹ *
          ((exceptionalBinStep : ℝ) * D u) :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
      _ ≤ (12 / 5 : ℝ) * (exceptionalBinAuxRadius j : ℝ)⁻¹ *
          ((exceptionalBinStep : ℝ) * ((exceptionalLogUpper21 t : ℝ) / u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog huPos.le) hstep.le)
          (by positivity)
      _ = (q : ℝ) := by
        rw [hqcast, hzEq]
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        ring
  have hceilQ : (10 : ℚ) ^ 25 * q ≤ (exceptionalBinCeiling j : ℚ) :=
    Int.le_ceil _
  have hceil : (10 : ℝ) ^ 25 * (q : ℝ) ≤ (exceptionalBinCeiling j : ℝ) := by
    exact_mod_cast hceilQ
  refine ⟨intervalIntegral.integral_nonneg hlu hnonneg, hscaled.trans ?_⟩
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 25)).2
  simpa only [mul_comm] using hceil

end PrimeGap186.PhysicalIntegralBridge

section
open Real Finset Filter Asymptotics Topology

set_option maxHeartbeats 4000000 in

open Classical in
theorem PrimeGap186.PhysicalIntegralBridge.selberg_square_real_interval_crt_marked
    {ι : Type*} [Fintype ι] (h : ι → ℕ) (hinj : Function.Injective h) (i : ι)
    (D : Finset (ι → ℕ)) (lam : (ι → ℕ) → ℝ)
    (W b M : ℕ) (hW : 0 < W) (hM : 0 < M) (hWM : Nat.Coprime W M)
    (hD : ∀ d ∈ D,
      Squarefree (∏ j, d j) ∧ Nat.Coprime (∏ j, d j) W ∧
        Nat.Coprime (∏ j, d j) M)
    (hcover : ∀ a c : ι, h a ≠ h c → ∀ p : ℕ,
      p.Prime → p ∣ Nat.dist (h a) (h c) → p ∣ W)
    (x : ℝ) (hx : 0 ≤ x) :
    |(∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        if Nat.ModEq W n b ∧ M ∣ n + h i then
          (∑ d ∈ D, if ∀ j, d j ∣ n + h j then lam d else 0) ^ 2
        else 0) -
      x / ((W : ℝ) * (M : ℝ)) *
        (∑ d ∈ D, ∑ e ∈ D,
          if ∀ a c : ι, a ≠ c → Nat.Coprime (d a) (e c) then
            lam d * lam e / (∏ j, (Nat.lcm (d j) (e j) : ℝ))
          else 0)| ≤ 2 * (∑ d ∈ D, |lam d|) ^ 2 := by
  let c := Nat.chineseRemainder hWM b (M - h i % M)
  have hres : Nat.ModEq M (M - h i % M + h i) 0 := by
    have ht := (Nat.mod_modEq (h i) M).add_left (M - h i % M)
    rw [Nat.sub_add_cancel (Nat.mod_lt (h i) hM).le] at ht
    exact ht.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl M))
  have hmark (n : ℕ) : Nat.ModEq M n (M - h i % M) ↔ M ∣ n + h i := by
    constructor
    · intro hn
      exact Nat.modEq_zero_iff_dvd.mp ((hn.add_right (h i)).trans hres)
    · intro hn
      exact Nat.ModEq.add_right_cancel' (h i)
        ((Nat.modEq_zero_iff_dvd.mpr hn).trans hres.symm)
  have hclass (n : ℕ) :
      Nat.ModEq (W * M) n (c : ℕ) ↔ Nat.ModEq W n b ∧ M ∣ n + h i := by
    constructor
    · intro hn
      exact ⟨(hn.of_mul_right M).trans c.property.1,
        (hmark n).mp ((hn.of_mul_left W).trans c.property.2)⟩
    · rintro ⟨hn, hm⟩
      exact Nat.chineseRemainder_modEq_unique hWM hn ((hmark n).mpr hm)
  have hcrt := PrimeGap186.PhysicalIntegralBridge.selberg_square_real_interval_crt
    h hinj D lam (W * M) (c : ℕ) (Nat.mul_pos hW hM)
    (fun d hd => ⟨(hD d hd).1, (hD d hd).2.1.mul_right (hD d hd).2.2⟩)
    (fun a c hac p hp hdist => dvd_mul_of_dvd_left (hcover a c hac p hp hdist) M)
    x hx
  simp_rw [hclass, Nat.cast_mul] at hcrt
  refine hcrt.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro d _
  apply Finset.sum_le_sum
  intro e _
  split_ifs
  · exact le_of_eq (abs_mul _ _)
  · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

set_option maxHeartbeats 4000000 in

open Classical in
theorem PrimeGap186.PhysicalIntegralBridge.selberg40_auxiliary_marked_real_interval_crt
    {𝓗 : Finset ℕ} {h𝓗_card : 𝓗.card = 40}
    (i : Fin 40) (x κ : ℝ) (hx : 1 < x) (hκ : 0 < κ) :
    let ρ : ℝ := 2624989 / 10000000
    let h : Fin 40 → ℕ :=
      𝓗.orderEmbOfFin h𝓗_card
    let W := PrimeGap186.presievingModulus 𝓗 x
    let R := x ^ ρ
    let P := PrimeGap186.fragmentPrimes W R κ
    let q : ℕ := ∏ p ∈ P, p
    ∀ (u : (Fin 1 → ℕ) →₀ ℝ) (z : (Fin 39 → ℕ) →₀ ℝ),
      (∀ s ∈ u.support, s 0 ∈ q.divisors) →
      (∀ r ∈ z.support, Squarefree (∏ j, r j) ∧ ∀ j, r j ∈ q.divisors) →
      let Du := u.support.biUnion
        (fun s => Fintype.piFinset (fun j => (s j).divisors))
      let Dz := z.support.biUnion
        (fun r => Fintype.piFinset (fun j => (r j).divisors))
      let L : ℕ → ℝ := fun t =>
        ∑ e ∈ Du, if e 0 ∣ t then PrimeGap186.PhysicalIntegralBridge.selbergCoefficient u e else 0
      let C : ℕ → ℝ := fun n =>
        ∑ d ∈ Dz, if ∀ j, d j ∣ n + h (i.succAbove j) then
          PrimeGap186.PhysicalIntegralBridge.selbergCoefficient z d else 0
      let mean : ℝ :=
        (1 / (q : ℝ)) *
          ∑ n ∈ Finset.range q, (L (n + h i) * C n) ^ 2
      ∀ (M : ℕ), 0 < M → Nat.Coprime W M →
        (∀ s ∈ u.support, Nat.Coprime (s 0) M) →
        (∀ r ∈ z.support, Nat.Coprime (∏ j, r j) M) →
        ∀ b : ℕ,
          |(∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
              if Nat.ModEq W n b ∧ M ∣ n + h i then
                (L (n + h i) * C n) ^ 2 else 0) -
            x / ((W : ℝ) * (M : ℝ)) * mean| ≤
            2 * (∑ e ∈ Du, |PrimeGap186.PhysicalIntegralBridge.selbergCoefficient u e|) ^ 2 *
              (∑ d ∈ Dz, |PrimeGap186.PhysicalIntegralBridge.selbergCoefficient z d|) ^ 2 := by
  refine (fun (_ : 0 < κ) => ?_) hκ
  classical
  intro ρ h W R P q u z hu hz Du Dz L C mean M hM hWM huM hzM b
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime :=
    Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hpW (p : ℕ) (hp : p ∈ P) : ¬ p ∣ W := (Finset.mem_filter.mp hp).2
  have hq : 0 < q := Finset.prod_pos fun p hp => (hP p hp).pos
  have hqsf : Squarefree q := PrimeGap186.squarefree_prime_prod P hP
  have hqW : Nat.Coprime q W :=
    Nat.Coprime.prod_left fun p hp => (hP p hp).coprime_iff_not_dvd.mpr (hpW p hp)
  have hW : 0 < W := PrimeGap186.presieving_pos 𝓗 x
  have hinj : Function.Injective h :=
    (𝓗.orderEmbOfFin h𝓗_card).injective
  have hcover : ∀ a c : Fin 40, h a ≠ h c → ∀ p : ℕ,
      p.Prime → p ∣ Nat.dist (h a) (h c) → p ∣ W := by
    intro a c hac p hp hpd
    exact PrimeGap186.PhysicalIntegralBridge.difference_prime_dvd_presieving 𝓗 x
      (𝓗.orderEmbOfFin_mem h𝓗_card a)
      (𝓗.orderEmbOfFin_mem h𝓗_card c) hac hp hpd
  have hU (e : Fin 1 → ℕ) (he : e ∈ Du) :
      Squarefree (e 0) ∧ e 0 ∣ q ∧ Nat.Coprime (e 0) W := by
    obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp he
    have hes0 := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hes 0)).1
    have heq : e 0 ∣ q := hes0.trans (Nat.mem_divisors.mp (hu s hs)).1
    exact ⟨hqsf.squarefree_of_dvd heq, heq, hqW.of_dvd_left heq⟩
  have hZ (d : Fin 39 → ℕ) (hd : d ∈ Dz) :
      Squarefree (∏ j, d j) ∧ (∀ j, d j ∣ q) ∧ Nat.Coprime (∏ j, d j) W := by
    obtain ⟨r, hr, hdr⟩ := Finset.mem_biUnion.mp hd
    have hdr' : ∀ j, d j ∣ r j :=
      fun j => (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hdr j)).1
    have hdq : ∀ j, d j ∣ q :=
      fun j => (hdr' j).trans (Nat.mem_divisors.mp ((hz r hr).2 j)).1
    refine ⟨(hz r hr).1.squarefree_of_dvd ?_, hdq, ?_⟩
    · exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => hdr' j)
    · exact Nat.coprime_fintype_prod_left_iff.mpr fun j => hqW.of_dvd_left (hdq j)
  have hUM (e : Fin 1 → ℕ) (he : e ∈ Du) : Nat.Coprime (e 0) M := by
    obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp he
    exact (huM s hs).of_dvd_left
      (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hes 0)).1
  have hZM (d : Fin 39 → ℕ) (hd : d ∈ Dz) : Nat.Coprime (∏ j, d j) M := by
    obtain ⟨r, hr, hdr⟩ := Finset.mem_biUnion.mp hd
    exact (hzM r hr).of_dvd_left
      (Finset.prod_dvd_prod_of_dvd _ _
        (fun j _ => (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hdr j)).1))
  have hcompatible (e : Fin 1 → ℕ) (he : e ∈ Du)
      (d : Fin 39 → ℕ) (n : ℕ)
      (hen : e 0 ∣ n + h i) (hdn : ∀ j, d j ∣ n + h (i.succAbove j)) :
      Nat.Coprime (e 0) (∏ j, d j) := by
    apply Nat.coprime_fintype_prod_right_iff.mpr
    intro j
    by_contra hc
    obtain ⟨p, hp, hpe, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpW' : ¬ p ∣ W := hp.coprime_iff_not_dvd.mp
      ((hU e he).2.2.of_dvd_left hpe)
    have hdist : p ∣ Nat.dist (h i) (h (i.succAbove j)) := by
      rw [← Nat.dist_add_add_left n, Nat.dist]
      exact dvd_add (Nat.dvd_sub (hpe.trans hen) (hpd.trans (hdn j)))
        (Nat.dvd_sub (hpd.trans (hdn j)) (hpe.trans hen))
    exact hpW' (hcover i (i.succAbove j)
      (fun hij => (Fin.succAbove_ne i j) (hinj hij).symm) p hp hdist)
  let E : ((Fin 1 → ℕ) × (Fin 39 → ℕ)) ≃ (Fin 40 → ℕ) :=
    ((Equiv.funUnique (Fin 1) ℕ).prodCongr (Equiv.refl (Fin 39 → ℕ))).trans
      (Fin.insertNthEquiv (fun _ : Fin 40 => ℕ) i)
  let good := (Du ×ˢ Dz).filter (fun t => Nat.Coprime (t.1 0) (∏ j, t.2 j))
  let D := good.map E.toEmbedding
  let lam : (Fin 40 → ℕ) → ℝ := fun a =>
    PrimeGap186.PhysicalIntegralBridge.selbergCoefficient u (fun _ => a i) *
      PrimeGap186.PhysicalIntegralBridge.selbergCoefficient z (fun j => a (i.succAbove j))
  have hE (t : (Fin 1 → ℕ) × (Fin 39 → ℕ)) :
      E t = i.insertNth (t.1 0) t.2 := rfl
  have hfun (e : Fin 1 → ℕ) : (fun _ : Fin 1 => e 0) = e :=
    funext fun j => congrArg e (Subsingleton.elim 0 j)
  have hlam (t : (Fin 1 → ℕ) × (Fin 39 → ℕ)) :
      lam (E t) = PrimeGap186.PhysicalIntegralBridge.selbergCoefficient u t.1 * PrimeGap186.PhysicalIntegralBridge.selbergCoefficient z t.2 := by
    simp only [lam, hE, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hfun]
  have hdiv (t : (Fin 1 → ℕ) × (Fin 39 → ℕ)) (n : ℕ) :
      (∀ j, E t j ∣ n + h j) ↔
        t.1 0 ∣ n + h i ∧ ∀ j, t.2 j ∣ n + h (i.succAbove j) := by
    rw [Fin.forall_iff_succAbove i]
    simp only [hE, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hD : ∀ a ∈ D,
      Squarefree (∏ j, a j) ∧ Nat.Coprime (∏ j, a j) W ∧
        Nat.Coprime (∏ j, a j) M ∧ ∀ j, a j ∣ q := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨ht, hcop⟩ := Finset.mem_filter.mp ht
    obtain ⟨he, hd⟩ := Finset.mem_product.mp ht
    have hu' := hU t.1 he
    have hz' := hZ t.2 hd
    change Squarefree (∏ j, E t j) ∧ Nat.Coprime (∏ j, E t j) W ∧
      Nat.Coprime (∏ j, E t j) M ∧ _
    rw [hE, Fin.prod_insertNth]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hu'.1, hz'.1⟩,
      hu'.2.2.mul_left hz'.2.2, (hUM t.1 he).mul_left (hZM t.2 hd), ?_⟩
    change ∀ j, E t j ∣ q
    rw [hE]
    rw [Fin.forall_iff_succAbove i]
    simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
      And.intro hu'.2.1 hz'.2.1
  have hvalue (n : ℕ) :
      L (n + h i) * C n =
        ∑ a ∈ D, if ∀ j, a j ∣ n + h j then lam a else 0 := by
    have hexpand :
        L (n + h i) * C n =
          ∑ t ∈ Du ×ˢ Dz,
            if t.1 0 ∣ n + h i ∧ ∀ j, t.2 j ∣ n + h (i.succAbove j) then
              PrimeGap186.PhysicalIntegralBridge.selbergCoefficient u t.1 * PrimeGap186.PhysicalIntegralBridge.selbergCoefficient z t.2
            else 0 := by
      simp only [L, C, Finset.sum_mul_sum, Finset.sum_product,
        ite_mul, mul_ite, mul_zero, zero_mul, ← ite_and, and_comm]
    rw [hexpand]
    change _ = ∑ a ∈ good.map E.toEmbedding,
      if ∀ j, a j ∣ n + h j then lam a else 0
    rw [Finset.sum_map]
    change _ = ∑ t ∈ good, if ∀ j, E t j ∣ n + h j then lam (E t) else 0
    simp_rw [hdiv, hlam]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht hnot
    have hc : ¬ Nat.Coprime (t.1 0) (∏ j, t.2 j) :=
      fun hc => hnot (Finset.mem_filter.mpr ⟨ht, hc⟩)
    have hn : ¬ (t.1 0 ∣ n + h i ∧ ∀ j, t.2 j ∣ n + h (i.succAbove j)) :=
      fun hn => hc (hcompatible t.1 (Finset.mem_product.mp ht).1 t.2 n hn.1 hn.2)
    exact ite_eq_right hn
  have hmean : mean = ∑ a ∈ D, ∑ c ∈ D,
      if ∀ j k : Fin 40, j ≠ k → Nat.Coprime (a j) (c k) then
        lam a * lam c / (∏ j, (Nat.lcm (a j) (c j) : ℝ)) else 0 := by
    have hL : mean = (1 / (q : ℝ)) * (∑ n ∈ Finset.range q,
        (∑ d ∈ D, if ∀ i, d i ∣ n + h i then lam d else 0) ^ 2) := by
      dsimp only [mean]
      refine congrArg (fun t => (1 / (q : ℝ)) * t) ?_
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hvalue]
    rw [hL]
    have hme := PrimeGap186.PhysicalIntegralBridge.selberg_square_period_mean h hinj D lam W q hq
      (fun a ha => ⟨(hD a ha).1, (hD a ha).2.1, (hD a ha).2.2.2⟩)
      hcover
    refine Eq.trans ?_ (Eq.trans hme ?_)
    · refine congrArg (fun t : ℝ => (1 / (q : ℝ)) * t) ?_
      apply Finset.sum_congr rfl
      intro n _
      exact congrArg (fun t : ℝ => t ^ 2) (Finset.sum_congr rfl fun d _ => by
        by_cases hc : ∀ i, d i ∣ n + h i
        · simp only [ite_eq_left hc]
        · simp only [ite_eq_right hc])
    · apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : ∀ j k : Fin 40, j ≠ k → Nat.Coprime (a j) (c k)
      · simp only [ite_eq_left hc]
      · simp only [ite_eq_right hc]
  have hl1 : (∑ a ∈ D, |lam a|) ≤
      (∑ e ∈ Du, |PrimeGap186.PhysicalIntegralBridge.selbergCoefficient u e|) *
        (∑ d ∈ Dz, |PrimeGap186.PhysicalIntegralBridge.selbergCoefficient z d|) := by
    calc
      _ = ∑ t ∈ good,
          |PrimeGap186.PhysicalIntegralBridge.selbergCoefficient u t.1| * |PrimeGap186.PhysicalIntegralBridge.selbergCoefficient z t.2| := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro t _
        change |lam (E t)| = _
        rw [hlam, abs_mul]
      _ ≤ ∑ t ∈ Du ×ˢ Dz,
          |PrimeGap186.PhysicalIntegralBridge.selbergCoefficient u t.1| * |PrimeGap186.PhysicalIntegralBridge.selbergCoefficient z t.2| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by rw [Finset.sum_product, Finset.sum_mul_sum]
  have herror :
      2 * (∑ a ∈ D, |lam a|) ^ 2 ≤
        2 * (∑ e ∈ Du, |PrimeGap186.PhysicalIntegralBridge.selbergCoefficient u e|) ^ 2 *
          (∑ d ∈ Dz, |PrimeGap186.PhysicalIntegralBridge.selbergCoefficient z d|) ^ 2 := by
    calc
      _ ≤ 2 * ((∑ e ∈ Du, |PrimeGap186.PhysicalIntegralBridge.selbergCoefficient u e|) *
          (∑ d ∈ Dz, |PrimeGap186.PhysicalIntegralBridge.selbergCoefficient z d|)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hl1 2)
          (by norm_num)
      _ = _ := by ring
  have hcrt := PrimeGap186.PhysicalIntegralBridge.selberg_square_real_interval_crt_marked h hinj i D lam W b M hW hM hWM
    (fun a ha => ⟨(hD a ha).1, (hD a ha).2.1, (hD a ha).2.2.1⟩)
    hcover x (by linarith)
  have hinterval :
      |(∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          if Nat.ModEq W n b ∧ M ∣ n + h i then (L (n + h i) * C n) ^ 2 else 0) -
        x / ((W : ℝ) * (M : ℝ)) * mean| ≤
        2 * (∑ a ∈ D, |lam a|) ^ 2 := by
    have h1 : (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        if Nat.ModEq W n b ∧ M ∣ n + h i then (L (n + h i) * C n) ^ 2 else 0) =
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          if Nat.ModEq W n b ∧ M ∣ n + h i then
            (∑ d ∈ D, if ∀ j, d j ∣ n + h j then lam d else 0) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs
      · rw [hvalue]
      · rfl
    rw [h1, hmean]
    refine le_trans ?_ hcrt
    refine le_of_eq (congrArg abs (congrArg₂ (· - ·) ?_ ?_))
    · apply Finset.sum_congr rfl
      intro n _
      split_ifs
      · exact congrArg (fun t : ℝ => t ^ 2) (Finset.sum_congr rfl fun d _ => by
          by_cases hc : ∀ j, d j ∣ n + h j
          · simp only [ite_eq_left hc]
          · simp only [ite_eq_right hc])
      · rfl
    · refine congrArg (fun t : ℝ => x / ((W : ℝ) * (M : ℝ)) * t) ?_
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : ∀ j k : Fin 40, j ≠ k → Nat.Coprime (a j) (c k)
      · simp only [ite_eq_left hc]
      · simp only [ite_eq_right hc]
  exact hinterval.trans herror

end

namespace PrimeGap186.PhysicalIntegralBridge

open Real Finset Asymptotics Topology
open ArithmeticFunction hiding log

open Classical in
theorem selberg40_auxiliary_real_interval_crt
    {𝓗 : Finset ℕ} {h𝓗_card : 𝓗.card = 40}
    (i : Fin 40) (x κ : ℝ) (hx : 1 < x) (hκ : 0 < κ) :
    let ρ : ℝ := 2624989 / 10000000
    let h : Fin 40 → ℕ :=
      𝓗.orderEmbOfFin h𝓗_card
    let W := presievingModulus 𝓗 x
    let R := x ^ ρ
    let P := fragmentPrimes W R κ
    let q : ℕ := ∏ p ∈ P, p
    ∀ (u : (Fin 1 → ℕ) →₀ ℝ) (z : (Fin 39 → ℕ) →₀ ℝ),
      (∀ s ∈ u.support, s 0 ∈ q.divisors) →
      (∀ r ∈ z.support, Squarefree (∏ j, r j) ∧ ∀ j, r j ∈ q.divisors) →
      let Du := u.support.biUnion
        (fun s => Fintype.piFinset (fun j => (s j).divisors))
      let Dz := z.support.biUnion
        (fun r => Fintype.piFinset (fun j => (r j).divisors))
      let L : ℕ → ℝ := fun t =>
        ∑ e ∈ Du, if e 0 ∣ t then selbergCoefficient u e else 0
      let C : ℕ → ℝ := fun n =>
        ∑ d ∈ Dz, if ∀ j, d j ∣ n + h (i.succAbove j) then
          selbergCoefficient z d else 0
      let mean : ℝ :=
        (1 / (q : ℝ)) *
          ∑ n ∈ Finset.range q, (L (n + h i) * C n) ^ 2
      ∀ b : ℕ,
        |(∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            if Nat.ModEq W n b then (L (n + h i) * C n) ^ 2 else 0) -
          x / (W : ℝ) * mean| ≤
          2 * (∑ e ∈ Du, |selbergCoefficient u e|) ^ 2 *
            (∑ d ∈ Dz, |selbergCoefficient z d|) ^ 2 := by
  intro ρ h W R P q u z hu hz Du Dz L C mean b
  simpa only [Nat.cast_one, mul_one, one_dvd, and_true] using
    selberg40_auxiliary_marked_real_interval_crt
      (𝓗 := 𝓗) (h𝓗_card := h𝓗_card) i x κ hx hκ u z hu hz
      1 (by decide) (by simp) (fun s _ => by simp) (fun r _ => by simp) b

open Classical in
theorem auxiliary_two_radius_l1_bound
    (u : (Fin 1 → ℕ) →₀ ℝ) (z : (Fin 39 → ℕ) →₀ ℝ) (q : ℕ)
    (x r_c ζ_a M N Bx B : ℝ)
    (hx : 1 < x) (hrc : 0 ≤ r_c) (hζ_a : 0 ≤ ζ_a)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hBx : 0 < Bx) (hB : 0 < B)
    (hqsf : Squarefree q)
    (hu : ∀ s ∈ u.support, s 0 ∈ q.divisors ∧ (s 0 : ℝ) ≤ x ^ ζ_a)
    (hz : ∀ r ∈ z.support,
      Squarefree (∏ j, r j) ∧ ((∏ j, r j : ℕ) : ℝ) ≤ x ^ r_c)
    (huBound : ∀ s, |u s| ≤ N / Bx)
    (hzBound : ∀ r, |z r| ≤ M / B ^ 39)
    (hlogcap : 1 + Real.log (⌊x ^ (r_c + ζ_a)⌋₊ : ℝ) ≤ Real.log x) :
    let Du := u.support.biUnion
      (fun s => Fintype.piFinset (fun j => (s j).divisors))
    let Dz := z.support.biUnion
      (fun r => Fintype.piFinset (fun j => (r j).divisors))
    let J : ℕ := 7 + (2 ^ (39 + 2) - 1)
    2 * (∑ e ∈ Du, |selbergCoefficient u e|) ^ 2 *
        (∑ d ∈ Dz, |selbergCoefficient z d|) ^ 2 ≤
      (2 * M ^ 2 * N ^ 2 / (Bx ^ 2 * B ^ 78)) *
        x ^ (2 * (r_c + ζ_a)) * Real.log x ^ (2 * J) := by
  intro Du Dz J
  let La : ℕ := ⌊x ^ ζ_a⌋₊
  let Lc : ℕ := ⌊x ^ r_c⌋₊
  let Ja : ℕ := 7
  let Jc : ℕ := 2 ^ (39 + 2) - 1
  let Qa : ℝ := (1 + Real.log (La : ℝ)) ^ Ja
  let Qc : ℝ := (1 + Real.log (Lc : ℝ)) ^ Jc
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hLa1 : 1 ≤ La :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx.le hζ_a)
  have hLc1 : 1 ≤ Lc :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx.le hrc)
  have hLa1R : (1 : ℝ) ≤ La := by exact_mod_cast hLa1
  have hLc1R : (1 : ℝ) ≤ Lc := by exact_mod_cast hLc1
  have hLa0 : (0 : ℝ) < La := zero_lt_one.trans_le hLa1R
  have hLc0 : (0 : ℝ) < Lc := zero_lt_one.trans_le hLc1R
  have hLaCap : La ≤ ⌊x ^ (r_c + ζ_a)⌋₊ :=
    Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le hx.le (le_add_of_nonneg_left hrc))
  have hLcCap : Lc ≤ ⌊x ^ (r_c + ζ_a)⌋₊ :=
    Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le hx.le (le_add_of_nonneg_right hζ_a))
  have hlogLa0 : 0 ≤ 1 + Real.log (La : ℝ) :=
    (add_nonneg) zero_le_one (Real.log_nonneg hLa1R)
  have hlogLc0 : 0 ≤ 1 + Real.log (Lc : ℝ) :=
    (add_nonneg) zero_le_one (Real.log_nonneg hLc1R)
  have hlogLa : 1 + Real.log (La : ℝ) ≤ Real.log x := by
    have hmono := Real.log_le_log hLa0
      (show (La : ℝ) ≤ (⌊x ^ (r_c + ζ_a)⌋₊ : ℝ) by exact_mod_cast hLaCap)
    linarith only [hmono, hlogcap]
  have hlogLc : 1 + Real.log (Lc : ℝ) ≤ Real.log x := by
    have hmono := Real.log_le_log hLc0
      (show (Lc : ℝ) ≤ (⌊x ^ (r_c + ζ_a)⌋₊ : ℝ) by exact_mod_cast hLcCap)
    linarith only [hmono, hlogcap]
  have hQa0 : 0 ≤ Qa := pow_nonneg hlogLa0 Ja
  have hQc0 : 0 ≤ Qc := pow_nonneg hlogLc0 Jc
  have hQa : Qa ≤ Real.log x ^ Ja := pow_le_pow_left₀ hlogLa0 hlogLa Ja
  have hQc : Qc ≤ Real.log x ^ Jc := pow_le_pow_left₀ hlogLc0 hlogLc Jc
  have hQ : Qa * Qc ≤ Real.log x ^ J := by
    calc
      Qa * Qc ≤ Real.log x ^ Ja * Real.log x ^ Jc :=
        mul_le_mul hQa hQc hQc0 (pow_nonneg hlogx Ja)
      _ = Real.log x ^ J := (pow_add (Real.log x) Ja Jc).symm
  have hLa : (La : ℝ) ≤ x ^ ζ_a := Nat.floor_le (Real.rpow_nonneg hx0.le ζ_a)
  have hLc : (Lc : ℝ) ≤ x ^ r_c := Nat.floor_le (Real.rpow_nonneg hx0.le r_c)
  have hlength : (La : ℝ) * (Lc : ℝ) ≤ x ^ (r_c + ζ_a) := by
    calc
      (La : ℝ) * (Lc : ℝ) ≤ x ^ ζ_a * x ^ r_c :=
        mul_le_mul hLa hLc (Nat.cast_nonneg Lc) (Real.rpow_nonneg hx0.le ζ_a)
      _ = x ^ (r_c + ζ_a) := by rw [← Real.rpow_add hx0, add_comm ζ_a r_c]
  have huL : ∀ s ∈ u.support, Squarefree (∏ j, s j) ∧ (∏ j, s j) ≤ La := by
    intro s hs
    have hsquare : Squarefree (s 0) :=
      hqsf.squarefree_of_dvd (Nat.mem_divisors.mp (hu s hs).1).1
    have hle : s 0 ≤ La :=
      (Nat.le_floor_iff (Real.rpow_nonneg hx0.le ζ_a)).mpr (hu s hs).2
    simpa only [Fin.prod_univ_one] using And.intro hsquare hle
  have hzL : ∀ r ∈ z.support, Squarefree (∏ j, r j) ∧ (∏ j, r j) ≤ Lc := by
    intro r hr
    exact ⟨(hz r hr).1,
      (Nat.le_floor_iff (Real.rpow_nonneg hx0.le r_c)).mpr (hz r hr).2⟩
  have hDu (e : DecidableEq (Fin 1)) :
      u.support.biUnion (fun s => @Fintype.piFinset (Fin 1) e inferInstance
        (fun _ => ℕ) (fun j => (s j).divisors)) = Du := by
    ext d
    simp only [Du, Finset.mem_biUnion, Fintype.mem_piFinset]
  have hDz (e : DecidableEq (Fin 39)) :
      z.support.biUnion (fun r => @Fintype.piFinset (Fin 39) e inferInstance
        (fun _ => ℕ) (fun j => (r j).divisors)) = Dz := by
    ext d
    simp only [Dz, Finset.mem_biUnion, Fintype.mem_piFinset]
  have hlu := selbergCoefficient_l1_le u La (N / Bx) huL huBound
  have hlz := selbergCoefficient_l1_le z Lc (M / B ^ 39) hzL hzBound
  simp only [hDu, Fintype.card_fin] at hlu
  simp only [hDz, Fintype.card_fin] at hlz
  change (∑ e ∈ Du, |selbergCoefficient u e|) ≤ N / Bx * (La : ℝ) * Qa at hlu
  change (∑ d ∈ Dz, |selbergCoefficient z d|) ≤ M / B ^ 39 * (Lc : ℝ) * Qc at hlz
  have hSu0 : 0 ≤ ∑ e ∈ Du, |selbergCoefficient u e| :=
    Finset.sum_nonneg fun e _ => abs_nonneg _
  have hSz0 : 0 ≤ ∑ d ∈ Dz, |selbergCoefficient z d| :=
    Finset.sum_nonneg fun d _ => abs_nonneg _
  have hcoef0 : 0 ≤ M * N / (Bx * B ^ 39) :=
    div_nonneg (mul_nonneg hM hN) (mul_nonneg hBx.le (pow_nonneg hB.le 39))
  have hsumprod :
      (∑ e ∈ Du, |selbergCoefficient u e|) *
          (∑ d ∈ Dz, |selbergCoefficient z d|) ≤
        M * N / (Bx * B ^ 39) * x ^ (r_c + ζ_a) * Real.log x ^ J := by
    calc
      _ ≤ (N / Bx * (La : ℝ) * Qa) * (M / B ^ 39 * (Lc : ℝ) * Qc) :=
        mul_le_mul hlu hlz hSz0
          (mul_nonneg (mul_nonneg (div_nonneg hN hBx.le) (Nat.cast_nonneg La)) hQa0)
      _ = M * N / (Bx * B ^ 39) * ((La : ℝ) * (Lc : ℝ)) * (Qa * Qc) := by
        field_simp [ne_of_gt hBx, ne_of_gt hB]
      _ ≤ M * N / (Bx * B ^ 39) * x ^ (r_c + ζ_a) * Real.log x ^ J :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlength hcoef0) hQ
          (mul_nonneg hQa0 hQc0)
          (mul_nonneg hcoef0 (Real.rpow_nonneg hx0.le (r_c + ζ_a)))
  have hxpow : (x ^ (r_c + ζ_a)) ^ 2 = x ^ (2 * (r_c + ζ_a)) := by
    rw [mul_comm (2 : ℝ) (r_c + ζ_a), Real.rpow_mul hx0.le, Real.rpow_two]
  calc
    _ = 2 * ((∑ e ∈ Du, |selbergCoefficient u e|) *
        (∑ d ∈ Dz, |selbergCoefficient z d|)) ^ 2 := by ring
    _ ≤ 2 * (M * N / (Bx * B ^ 39) *
        x ^ (r_c + ζ_a) * Real.log x ^ J) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hSu0 hSz0) hsumprod 2) (by norm_num)
    _ = (2 * M ^ 2 * N ^ 2 / (Bx ^ 2 * B ^ 78)) *
        x ^ (2 * (r_c + ζ_a)) * Real.log x ^ (2 * J) := by
      rw [mul_pow, mul_pow, hxpow, ← pow_mul, mul_comm J 2]
      field_simp [ne_of_gt hBx, ne_of_gt hB]

set_option maxHeartbeats 4000000 in

open Classical in
theorem selberg40_auxiliary_uniform_real_harmonic
    {𝓗 : Finset ℕ} {h𝓗_card : 𝓗.card = 40}
    (i : Fin 40) (κ r_c ζ_a M N : ℝ)
    (hκ : 0 < κ) (hζ_a : 0 < ζ_a)
    (hradius : 2 * (r_c + ζ_a) < 1) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x : ℝ in Filter.atTop,
        let ρ : ℝ := 2624989 / 10000000
        let h : Fin 40 → ℕ :=
          𝓗.orderEmbOfFin h𝓗_card
        let W := presievingModulus 𝓗 x
        let R := x ^ ρ
        let Bx := fragmentNormalization W x
        let B := fragmentNormalization W R
        let P := fragmentPrimes W R κ
        let q : ℕ := ∏ p ∈ P, p
        let J : ℕ := 7 + (2 ^ (39 + 2) - 1)
        0 < Bx ∧ 0 < B ∧
          ∀ (u : (Fin 1 → ℕ) →₀ ℝ) (z : (Fin 39 → ℕ) →₀ ℝ),
            (∀ s ∈ u.support,
              s 0 ∈ q.divisors ∧ (s 0 : ℝ) ≤ x ^ ζ_a) →
            (∀ r ∈ z.support,
              Squarefree (∏ j, r j) ∧ (∀ j, r j ∈ q.divisors) ∧
                ((∏ j, r j : ℕ) : ℝ) ≤ x ^ r_c) →
            (∀ s, |u s| ≤ N / Bx) →
            (∀ r, |z r| ≤ M / B ^ 39) →
            let Du := u.support.biUnion
              (fun s => Fintype.piFinset (fun j => (s j).divisors))
            let Dz := z.support.biUnion
              (fun r => Fintype.piFinset (fun j => (r j).divisors))
            let L : ℕ → ℝ := fun t =>
              ∑ e ∈ Du, if e 0 ∣ t then selbergCoefficient u e else 0
            let C : ℕ → ℝ := fun n =>
              ∑ d ∈ Dz, if ∀ j, d j ∣ n + h (i.succAbove j) then
                selbergCoefficient z d else 0
            let mean : ℝ := (1 / (q : ℝ)) *
              ∑ n ∈ Finset.range q, (L (n + h i) * C n) ^ 2
            let harmonic : ℝ :=
              u.sum (fun s us => us ^ 2 / ((s 0).totient : ℝ)) *
                z.sum (fun r zr => zr ^ 2 / (∏ j, ((r j).totient : ℝ)))
            ∀ b : ℕ,
              |(∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
                  if Nat.ModEq W n b then (L (n + h i) * C n) ^ 2 else 0) -
                x / (W : ℝ) * mean| ≤
                  (2 * M ^ 2 * N ^ 2 / (Bx ^ 2 * B ^ 78)) *
                    x ^ (2 * (r_c + ζ_a)) * (Real.log x) ^ (2 * J) ∧
              |(∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
                  if Nat.ModEq W n b then (L (n + h i) * C n) ^ 2 else 0) -
                x / (W : ℝ) * harmonic| ≤
                  ε * (x / (W : ℝ) / Bx / B ^ 39) := by
  intro ε hε
  let ρ₀ : ℝ := 2624989 / 10000000
  have hρ : 0 < ρ₀ := by norm_num [ρ₀]
  have hε2 : 0 < ε / 2 := half_pos hε
  have hnormalization : ∀ᶠ x : ℝ in Filter.atTop,
      1 < x ∧
        1 ≤ fragmentNormalization (presievingModulus 𝓗 x) x ∧
        1 ≤ fragmentNormalization (presievingModulus 𝓗 x) (x ^ ρ₀) ∧
        fragmentNormalization (presievingModulus 𝓗 x) (x ^ ρ₀) =
          ρ₀ * fragmentNormalization (presievingModulus 𝓗 x) x ∧
        (presievingModulus 𝓗 x : ℝ) ≤ Real.log x := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
      presieving_le_mul_log_eventually 𝓗 1 zero_lt_one,
      presieving_le_mul_log_eventually 𝓗 ρ₀ hρ]
      with x hx hWlog hWρ
    let W := presievingModulus 𝓗 x
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx.le
    have hW : 0 < W := presieving_pos 𝓗 x
    have hWR : (0 : ℝ) < W := by exact_mod_cast hW
    have hφ : (1 : ℝ) ≤ (Nat.totient W : ℝ) := by
      exact_mod_cast (show 1 ≤ Nat.totient W from Nat.totient_pos.mpr hW)
    have hWlog' : (W : ℝ) ≤ Real.log x := by simpa only [one_mul] using hWlog
    refine ⟨hx, ?_, ?_, ?_, hWlog'⟩
    · change 1 ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log x
      rw [div_mul_eq_mul_div]
      exact (one_le_div hWR).mpr
        (hWlog'.trans (le_mul_of_one_le_left hlog hφ))
    · change 1 ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (x ^ ρ₀)
      rw [Real.log_rpow hx0, div_mul_eq_mul_div]
      exact (one_le_div hWR).mpr
        (hWρ.trans (le_mul_of_one_le_left (mul_nonneg hρ.le hlog) hφ))
    · unfold fragmentNormalization
      rw [Real.log_rpow hx0]
      ring
  by_cases hrc : 0 ≤ r_c
  · let a : ℝ := r_c + ζ_a
    let J₀ : ℕ := 7 + (2 ^ (39 + 2) - 1)
    have ha : 0 < a := add_pos_of_nonneg_of_pos hrc hζ_a
    have ha1 : a < 1 := by dsimp only [a]; linarith
    have hδ : 0 < 1 - 2 * a := by dsimp only [a]; linarith
    have hlogLimit : Filter.Tendsto
        (fun x : ℝ => Real.log x ^ (2 * J₀ + 1) / x ^ (1 - 2 * a))
        Filter.atTop (nhds 0) := by
      simpa only [Real.rpow_natCast] using
        (isLittleO_log_rpow_rpow_atTop ((2 * J₀ + 1 : ℕ) : ℝ)
          hδ).tendsto_div_nhds_zero
    have hlimit : Filter.Tendsto
        (fun x : ℝ => 2 * (M * N) ^ 2 * Real.log x ^ (2 * J₀ + 1) /
          x ^ (1 - 2 * a)) Filter.atTop (nhds 0) := by
      simpa only [mul_zero, mul_div_assoc] using hlogLimit.const_mul (2 * (M * N) ^ 2)
    have hperiod := selberg40_auxiliary_period_comparison
      (𝓗 := 𝓗) (h𝓗_card := h𝓗_card) i κ M (ρ₀ * N)
      hκ hM (mul_nonneg hρ.le hN) (ε * ρ₀ / 2) (half_pos (mul_pos hε hρ))
    filter_upwards [hnormalization, floor_rpow_log_envelope a ha ha1,
      hlimit.eventually_le_const hε2, hperiod] with x hn hfloor hsmall hp
    intro ρ h W R Bx B P q J
    rcases hn with ⟨hx, hBx1, hB1, hscale, hWlog⟩
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hBx : 0 < Bx := zero_lt_one.trans_le hBx1
    have hB : 0 < B := zero_lt_one.trans_le hB1
    have hW : 0 < W := presieving_pos 𝓗 x
    have hWR : (0 : ℝ) < W := by exact_mod_cast hW
    have hxW : 0 < x / (W : ℝ) := div_pos hx0 hWR
    have hscale' : B = ρ₀ * Bx := hscale
    refine ⟨hBx, hB, ?_⟩
    intro u z hu hz huBound hzBound Du Dz L C mean harmonic b
    let A : ℝ := x / (W : ℝ) / Bx / B ^ 39
    let S : ℝ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
      if Nat.ModEq W n b then (L (n + h i) * C n) ^ 2 else 0
    let raw : ℝ := (2 * M ^ 2 * N ^ 2 / (Bx ^ 2 * B ^ 78)) *
      x ^ (2 * (r_c + ζ_a)) * (Real.log x) ^ (2 * J)
    have hA : 0 < A := div_pos (div_pos hxW hBx) (pow_pos hB 39)
    have huMem : ∀ s ∈ u.support, s 0 ∈ q.divisors :=
      fun s hs => (hu s hs).1
    have hzMem : ∀ r ∈ z.support,
        Squarefree (∏ j, r j) ∧ ∀ j, r j ∈ q.divisors :=
      fun r hr => ⟨(hz r hr).1, (hz r hr).2.1⟩
    have hP (p : ℕ) (hp : p ∈ P) : p.Prime :=
      Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have hqsf : Squarefree q := squarefree_prime_prod P hP
    have hl1 := auxiliary_two_radius_l1_bound u z q x r_c ζ_a M N Bx B
      hx hrc hζ_a.le hM hN hBx hB hqsf hu
      (fun r hr => ⟨(hz r hr).1, (hz r hr).2.2⟩) huBound hzBound hfloor.2.2
    have hfinite := selberg40_auxiliary_real_interval_crt
      (𝓗 := 𝓗) (h𝓗_card := h𝓗_card) i x κ hx hκ u z huMem hzMem b
    have hCRT : |S - x / (W : ℝ) * mean| ≤ raw := hfinite.trans hl1
    have hrawNorm : raw / A ≤
        2 * (M * N) ^ 2 * Real.log x ^ (2 * J + 1) / x ^ (1 - 2 * a) := by
      have hpow : x ^ (2 * (r_c + ζ_a)) = (x ^ a) ^ 2 := by
        dsimp only [a]
        rw [mul_comm 2, Real.rpow_mul hx0.le, Real.rpow_two]
      have hlogpow : Real.log x ^ (2 * J) = (Real.log x ^ J) ^ 2 := by
        rw [Nat.mul_comm 2 J, pow_mul]
      have hden : 1 ≤ Bx * B ^ 39 :=
        (one_le_pow₀ hB1).trans
          (le_mul_of_one_le_left (pow_nonneg hB.le 39) hBx1)
      calc
        raw / A =
            (2 * (M * N) ^ 2 * (W : ℝ) * (x ^ a) ^ 2 *
              (Real.log x ^ J) ^ 2 / x) / (Bx * B ^ 39) := by
          dsimp only [raw, A]
          rw [hpow, hlogpow]
          field_simp [hBx.ne', hB.ne', hx0.ne', hWR.ne']
        _ ≤ 2 * (M * N) ^ 2 * (W : ℝ) * (x ^ a) ^ 2 *
            (Real.log x ^ J) ^ 2 / x :=
          div_le_self
            (div_nonneg
              (mul_nonneg
                (mul_nonneg
                  (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (M * N)))
                    (Nat.cast_nonneg W)) (sq_nonneg (x ^ a)))
                (sq_nonneg (Real.log x ^ J))) hx0.le) hden
        _ ≤ 2 * (M * N) ^ 2 * Real.log x * (x ^ a) ^ 2 *
            (Real.log x ^ J) ^ 2 / x :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hWlog
                  (mul_nonneg (by norm_num) (sq_nonneg (M * N))))
                (sq_nonneg (x ^ a))) (sq_nonneg (Real.log x ^ J))) hx0.le
        _ = _ := crt_power_identity (M * N) x a J hx0
    have hCRTsmall : |S - x / (W : ℝ) * mean| ≤ (ε / 2) * A :=
      hCRT.trans ((div_le_iff₀ hA).mp (hrawNorm.trans hsmall))
    have huScaled : ∀ s, |u s| ≤ (ρ₀ * N) / B := by
      intro s
      have heq : N / Bx = (ρ₀ * N) / B := by
        rw [hscale']
        field_simp [hBx.ne', hρ.ne']
      exact (huBound s).trans_eq heq
    have hpMean := (hp.2 u z huMem hzMem huScaled hzBound 0).2.2
    have hbridge := selberg40_auxiliary_exact_period_bridge
      (𝓗 := 𝓗) (h𝓗_card := h𝓗_card) i x κ hx hκ u z huMem hzMem
    rcases hbridge with ⟨_, _, _, _, _, _, _, _, _, hAffine⟩
    have hmeanEq :
        (1 / (q : ℝ)) * (∑ n ∈ Finset.range q,
          (L (0 + W * n + h i) * C (0 + W * n)) ^ 2) = mean := hAffine 0
    change |(1 / (q : ℝ)) * (∑ n ∈ Finset.range q,
      (L (0 + W * n + h i) * C (0 + W * n)) ^ 2) - harmonic| ≤
        (ε * ρ₀ / 2) / B ^ 40 at hpMean
    rw [hmeanEq] at hpMean
    have hdenom : B ^ 40 = ρ₀ * (Bx * B ^ 39) := by
      rw [show (40 : ℕ) = 39 + 1 from rfl, pow_succ, hscale']
      ring
    have hscaleError : (ε * ρ₀ / 2) / B ^ 40 = (ε / 2) / (Bx * B ^ 39) := by
      rw [hdenom]
      field_simp [hρ.ne', hBx.ne', hB.ne']
    have hmeanInterval : |x / (W : ℝ) * mean - x / (W : ℝ) * harmonic| ≤
        (ε / 2) * A := by
      rw [← mul_sub, abs_mul, abs_of_pos hxW]
      calc
        _ ≤ x / (W : ℝ) * ((ε * ρ₀ / 2) / B ^ 40) :=
          mul_le_mul_of_nonneg_left hpMean hxW.le
        _ = (ε / 2) * A := by rw [hscaleError]; dsimp only [A]; ring
    change |S - x / (W : ℝ) * mean| ≤ raw ∧
      |S - x / (W : ℝ) * harmonic| ≤ ε * A
    refine ⟨hCRT, ?_⟩
    calc
      |S - x / (W : ℝ) * harmonic| ≤
          |S - x / (W : ℝ) * mean| +
            |x / (W : ℝ) * mean - x / (W : ℝ) * harmonic| := abs_sub_le _ _ _
      _ ≤ (ε / 2) * A + (ε / 2) * A := add_le_add hCRTsmall hmeanInterval
      _ = ε * A := by ring
  · filter_upwards [hnormalization] with x hn
    intro ρ h W R Bx B P q J
    rcases hn with ⟨hx, hBx1, hB1, _, _⟩
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hBx : 0 < Bx := zero_lt_one.trans_le hBx1
    have hB : 0 < B := zero_lt_one.trans_le hB1
    have hW : 0 < W := presieving_pos 𝓗 x
    have hWR : (0 : ℝ) < W := by exact_mod_cast hW
    refine ⟨hBx, hB, ?_⟩
    intro u z hu hz huBound hzBound Du Dz L C mean harmonic b
    have hz0 : z = 0 := by
      ext r
      by_contra hzr
      have hr : r ∈ z.support := Finsupp.mem_support_iff.mpr hzr
      have hp : (1 : ℝ) ≤ ((∏ j, r j : ℕ) : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero (hz r hr).1.ne_zero)
      have hlt : x ^ r_c < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hx (lt_of_not_ge hrc)
      exact (not_lt_of_ge hp) ((hz r hr).2.2.trans_lt hlt)
    have hDz : Dz = ∅ := by
      simp only [Dz, hz0, Finsupp.support_zero, Finset.biUnion_empty]
    have hC (n : ℕ) : C n = 0 := by
      dsimp only [C]
      rw [hDz, Finset.sum_empty]
    have hperiodZero :
        (∑ n ∈ Finset.range q, (L (n + h i) * C n) ^ 2) = 0 := by
      simp [hC]
    have hmeanZero : mean = 0 := by
      dsimp only [mean]
      rw [hperiodZero, mul_zero]
    have hharmonicZero : harmonic = 0 := by
      dsimp only [harmonic]
      rw [hz0, Finsupp.sum_zero_index, mul_zero]
    have hintervalZero :
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          if Nat.ModEq W n b then (L (n + h i) * C n) ^ 2 else 0) = 0 := by
      simp [hC]
    constructor
    · rw [hintervalZero, hmeanZero, mul_zero, sub_self, abs_zero]
      exact mul_nonneg
        (mul_nonneg
          (div_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M)) (sq_nonneg N))
            (mul_nonneg (sq_nonneg Bx) (pow_nonneg hB.le 78)))
          (Real.rpow_nonneg hx0.le _)) (pow_nonneg (Real.log_nonneg hx.le) (2 * J))
    · rw [hintervalZero, hharmonicZero, mul_zero, sub_self, abs_zero]
      exact mul_nonneg hε.le
        (div_nonneg (div_nonneg (div_nonneg hx0.le hWR.le) hBx.le)
          (pow_nonneg hB.le 39))

set_option maxHeartbeats 4000000 in

theorem selbergCoefficient_weighted_erase
    (i : Fin 40) (y : (Fin 40 → ℕ) →₀ ℝ) (d : Fin 39 → ℕ) :
    let z : (Fin 39 → ℕ) →₀ ℝ :=
      y.sum (fun r yr => Finsupp.single (fun j => r (i.succAbove j))
        (yr / ((r i).totient : ℝ)))
    selbergCoefficient z d = selbergCoefficient y (i.insertNth 1 d) := by
  classical
  intro z
  have hprodR :
      (∏ j : Fin 40, (i.insertNth (α := fun _ => ℕ) 1 d j : ℝ)) =
        ∏ j : Fin 39, (d j : ℝ) := by
    rw [Fin.prod_univ_succAbove _ i]
    simp
  have hsum :
      z.sum (fun r yr =>
        if ∀ j, d j ∣ r j then yr / (∏ j, ((r j).totient : ℝ)) else 0) =
      y.sum (fun r yr =>
        if ∀ j, d j ∣ r (i.succAbove j) then
          (yr / ((r i).totient : ℝ)) /
            (∏ j : Fin 39, ((r (i.succAbove j)).totient : ℝ)) else 0) := by
    dsimp only [z]
    rw [Finsupp.sum_sum_index (fun r => by simp)
      (fun r a b => by split_ifs <;> simp [add_div])]
    simp
  unfold selbergCoefficient
  rw [Fin.prod_insertNth, one_mul, hprodR]
  refine congrArg (fun t => (ArithmeticFunction.moebius (∏ i, d i) : ℝ) *
    (∏ i, (d i : ℝ)) * t) ?_
  refine Eq.trans ?_ (Eq.trans hsum ?_)
  · apply Finsupp.sum_congr
    intro r hr
    split_ifs <;> rfl
  · apply Finsupp.sum_congr
    intro r hr
    simp [Fin.forall_iff_succAbove i,
      Fin.prod_univ_succAbove (fun j : Fin 40 => ((r j).totient : ℝ)) i, div_div]

open Classical in
theorem selbergCoefficient_mem_divisorClosure
    {ι : Type*} [Fintype ι] (y : (ι → ℕ) →₀ ℝ) (d : ι → ℕ)
    (hd : selbergCoefficient y d ≠ 0) :
    d ∈ y.support.biUnion (fun r => Fintype.piFinset (fun j => (r j).divisors)) := by
  unfold selbergCoefficient Finsupp.sum at hd
  obtain ⟨r, hr, hterm⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hd).2
  have hdata := ite_ne_right_iff.mp hterm
  have hden : (∏ j, ((r j).totient : ℝ)) ≠ 0 :=
    (div_ne_zero_iff.mp hdata.2).2
  apply Finset.mem_biUnion.mpr
  refine ⟨r, hr, Fintype.mem_piFinset.mpr ?_⟩
  intro j
  refine Nat.mem_divisors.mpr ⟨hdata.1 j, ?_⟩
  intro hzero
  exact (Finset.prod_ne_zero_iff.mp hden j (Finset.mem_univ j)) (by simp [hzero])

open Classical in
theorem selberg_divisor_sum_weighted_erase
    (i : Fin 40) (y : (Fin 40 → ℕ) →₀ ℝ) (h : Fin 40 → ℕ) (n : ℕ) :
    let z : (Fin 39 → ℕ) →₀ ℝ :=
      y.sum (fun r yr => Finsupp.single (fun j => r (i.succAbove j))
        (yr / ((r i).totient : ℝ)))
    let D := y.support.biUnion
      (fun r => Fintype.piFinset (fun j => (r j).divisors))
    let E := z.support.biUnion
      (fun r => Fintype.piFinset (fun j => (r j).divisors))
    (∑ d ∈ D,
        if d i = 1 ∧ (∀ j, d j ∣ n + h j) then selbergCoefficient y d else 0) =
      ∑ d ∈ E,
        if ∀ j, d j ∣ n + h (i.succAbove j) then selbergCoefficient z d else 0 := by
  intro z D E
  let f (d : Fin 39 → ℕ) : ℝ :=
    if ∀ j, d j ∣ n + h (i.succAbove j) then selbergCoefficient z d else 0
  let g (d : Fin 40 → ℕ) : ℝ :=
    if d i = 1 ∧ (∀ j, d j ∣ n + h j) then selbergCoefficient y d else 0
  have hcoeff (d : Fin 39 → ℕ) :
      selbergCoefficient z d = selbergCoefficient y (i.insertNth 1 d) :=
    selbergCoefficient_weighted_erase i y d
  have hterm (d : Fin 39 → ℕ) : f d = g (i.insertNth 1 d) := by
    simp [f, g, Fin.forall_iff_succAbove i, hcoeff]
  symm
  change (∑ d ∈ E, f d) = ∑ d ∈ D, g d
  refine Finset.sum_bij_ne_zero (fun d _ _ => i.insertNth 1 d) ?_ ?_ ?_ ?_
  · intro d _ hd
    simpa only [D, Finset.mem_biUnion, Fintype.mem_piFinset] using
      selbergCoefficient_mem_divisorClosure y (i.insertNth 1 d)
        (hcoeff d ▸ (ite_ne_right_iff.mp hd).2)
  · intro d _ _ e _ _ heq
    exact Fin.insertNth_right_injective (α := fun _ => ℕ) (p := i) (1 : ℕ) heq
  · intro d _ hd
    obtain ⟨⟨hdi, _⟩, hyne⟩ := ite_ne_right_iff.mp hd
    let e : Fin 39 → ℕ := fun j => d (i.succAbove j)
    have hrecover : i.insertNth 1 e = d :=
      Fin.insertNth_eq_iff.mpr ⟨hdi.symm, rfl⟩
    have hzne : selbergCoefficient z e ≠ 0 := by
      rw [hcoeff e, hrecover]
      exact hyne
    have hfe : f e ≠ 0 := by
      rw [hterm e, hrecover]
      exact hd
    refine ⟨e, ?_, hfe, hrecover⟩
    simpa only [E, Finset.mem_biUnion, Fintype.mem_piFinset] using
      selbergCoefficient_mem_divisorClosure z e hzne
  · intro d _ _
    exact hterm d

theorem canonical_erased_profile_sum
    (i : Fin 40) (Q : Finset ℕ) (f : (Fin 40 → ℕ) → ℝ) (r : Fin 39 → ℕ) :
    let T := (Fintype.piFinset (fun _ : Fin 40 => Q)).filter
      (fun t => Squarefree (∏ j, t j))
    let y : (Fin 40 → ℕ) →₀ ℝ := ∑ t ∈ T, Finsupp.single t (f t)
    (y.sum (fun t yt => Finsupp.single (fun j => t (i.succAbove j))
      (yt / ((t i).totient : ℝ)))) r =
        ∑ s ∈ Q,
          if Squarefree (s * ∏ j, r j) ∧ (∀ j, r j ∈ Q) then
            f (i.insertNth s r) / (s.totient : ℝ) else 0 := by
  classical
  intro T y
  dsimp only [y]
  rw [Finsupp.sum_finsetSum _ _ _ (fun t => by simp)
    (fun t a b => by simp [add_div, Finsupp.single_add])]
  simp only [Finsupp.sum_single_index, Finsupp.single_zero, zero_div,
    Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hrecover (t : Fin 40 → ℕ)
      (ht : (fun j => t (i.succAbove j)) = r) : t = i.insertNth (t i) r :=
    Fin.eq_insertNth_iff.mpr ⟨rfl, ht⟩
  refine Finset.sum_bij (fun t _ => t i) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨htT, htr⟩ := Finset.mem_filter.mp ht
    obtain ⟨htQ, htSq⟩ := Finset.mem_filter.mp htT
    have hQ := Fintype.mem_piFinset.mp htQ
    refine Finset.mem_filter.mpr ⟨hQ i, ?_, ?_⟩
    · rw [hrecover t htr, Fin.prod_insertNth] at htSq
      exact htSq
    · intro j
      rw [← htr]
      exact hQ (i.succAbove j)
  · intro t ht u hu htu
    calc
      t = i.insertNth (t i) r := hrecover t (Finset.mem_filter.mp ht).2
      _ = i.insertNth (u i) r := by rw [htu]
      _ = u := (hrecover u (Finset.mem_filter.mp hu).2).symm
  · intro s hs
    obtain ⟨hsQ, hsSq, hrQ⟩ := Finset.mem_filter.mp hs
    refine ⟨i.insertNth s r, ?_, by simp⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      rw [Fin.forall_iff_succAbove i]
      simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
        And.intro hsQ hrQ
    · simpa only [Fin.prod_insertNth] using hsSq
    · exact Fin.insertNth_comp_succAbove i s r
  · intro t ht
    rw [← hrecover t (Finset.mem_filter.mp ht).2]

open Classical in
theorem selberg40_canonical_erased_face
    {𝓗 : Finset ℕ} {h𝓗_card : 𝓗.card = 40}
    (i : Fin 40) (κ M : ℝ) (hκ : 0 < κ) (hM : 0 ≤ M) :
    let ρ : ℝ := 2624989 / 10000000
    let h : Fin 40 → ℕ :=
      𝓗.orderEmbOfFin h𝓗_card
    ∀ᶠ x : ℝ in Filter.atTop,
      let W := presievingModulus 𝓗 x
      let R := x ^ ρ
      let B := fragmentNormalization W R
      let P := fragmentPrimes W R κ
      let q := ∏ p ∈ P, p
      let T := (Fintype.piFinset (fun _ : Fin 40 => q.divisors)).filter
        (fun r => Squarefree (∏ j, r j))
      1 < x ∧ 0 < B ∧
        ∀ F : (Fin 40 → MeasureTheory.FiniteMeasure ℝ) → ℝ,
          (∀ X, |F X| ≤ M) →
          let y : (Fin 40 → ℕ) →₀ ℝ :=
            ∑ r ∈ T, Finsupp.single r
              (F (fun j => primeLogConfiguration R (r j)) / B ^ 40)
          let z : (Fin 39 → ℕ) →₀ ℝ :=
            y.sum (fun r yr => Finsupp.single (fun j => r (i.succAbove j))
              (yr / ((r i).totient : ℝ)))
          let D := y.support.biUnion
            (fun r => Fintype.piFinset (fun j => (r j).divisors))
          let E := z.support.biUnion
            (fun r => Fintype.piFinset (fun j => (r j).divisors))
          (∀ r : Fin 40 → ℕ,
            y r = if r ∈ T then
              F (fun j => primeLogConfiguration R (r j)) / B ^ 40
            else 0) ∧
          (∀ r : Fin 39 → ℕ,
            z r = B⁻¹ ^ 40 *
              ∑ s ∈ q.divisors,
                if Squarefree (s * ∏ j, r j) ∧ (∀ j, r j ∈ q.divisors) then
                  F (i.insertNth (primeLogConfiguration R s)
                    (fun j => primeLogConfiguration R (r j))) /
                      (s.totient : ℝ)
                else 0) ∧
          (∀ d : Fin 39 → ℕ,
            selbergCoefficient z d = selbergCoefficient y (i.insertNth 1 d)) ∧
          (∀ n : ℕ,
            (∑ d ∈ D,
                if d i = 1 ∧ (∀ j, d j ∣ n + h j) then selbergCoefficient y d else 0) =
              ∑ d ∈ E,
                if ∀ j, d j ∣ n + h (i.succAbove j) then selbergCoefficient z d else 0) ∧
          (∀ r ∈ z.support,
            Squarefree (∏ j, r j) ∧ (∀ j, r j ∈ q.divisors) ∧
              ∃ s ∈ y.support, (fun j => s (i.succAbove j)) = r) ∧
          (∀ r : Fin 39 → ℕ,
            |z r| ≤ M * harmonicFragmentMass W R κ / B ^ 40 ∧
              |z r| ≤ (M * (Real.exp Real.eulerMascheroniConstant * κ + 1)) / B ^ 39) := by
  intro ρ h
  have hρ : 0 < ρ := by norm_num [ρ]
  have hm := harmonic_fragment_normalizer_tendsto 𝓗 ρ κ hρ hκ
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hm.eventually_le_const (lt_add_one _)] with x hx hm
  intro W R B P q T
  have hW : 0 < W := presieving_pos 𝓗 x
  have hB : 0 < B := by
    apply mul_pos
    · exact div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) (by exact_mod_cast hW)
    · exact Real.log_pos (Real.one_lt_rpow hx hρ)
  refine ⟨hx, hB, ?_⟩
  intro F hF y z D E
  have hy (r : Fin 40 → ℕ) :
      y r = if r ∈ T then
        F (fun j => primeLogConfiguration R (r j)) / B ^ 40 else 0 := by
    simp [y, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hyT (r : Fin 40 → ℕ) (hr : r ∈ y.support) : r ∈ T := by
    by_contra hnot
    exact (Finsupp.mem_support_iff.mp hr) (by rw [hy, ite_eq_right hnot])
  have hzSum (r : Fin 39 → ℕ) :
      z r = B⁻¹ ^ 40 *
        ∑ s ∈ q.divisors,
          if Squarefree (s * ∏ j, r j) ∧ (∀ j, r j ∈ q.divisors) then
            F (i.insertNth (primeLogConfiguration R s)
              (fun j => primeLogConfiguration R (r j))) /
                (s.totient : ℝ) else 0 := by
    have hsum := canonical_erased_profile_sum i q.divisors
      (fun t => F (fun j => primeLogConfiguration R (t j)) / B ^ 40) r
    change z r = _ at hsum
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    split_ifs
    · have hconfiguration :
          (fun j => primeLogConfiguration R
            (i.insertNth (α := fun _ => ℕ) s r j)) =
            i.insertNth (primeLogConfiguration R s)
              (fun j => primeLogConfiguration R (r j)) := by
        apply Fin.eq_insertNth_iff.mpr
        simp [funext_iff, Fin.removeNth_apply]
      rw [hconfiguration]
      simp only [div_eq_mul_inv, inv_pow]
      ac_rfl
    · simp
  have hzProject (r : Fin 39 → ℕ) (hr : r ∈ z.support) :
      ∃ s ∈ y.support, (fun j => s (i.succAbove j)) = r := by
    have hmem := Finsupp.support_sum hr
    obtain ⟨s, hs, hsr⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨s, hs,
      (Finset.mem_singleton.mp (Finsupp.support_single_subset hsr)).symm⟩
  have hzBound (r : Fin 39 → ℕ) :
      |z r| ≤ M * harmonicFragmentMass W R κ / B ^ 40 := by
    have hnonneg : 0 ≤ B⁻¹ ^ 40 := by positivity
    rw [hzSum, abs_mul, abs_of_nonneg hnonneg]
    calc
      _ ≤ B⁻¹ ^ 40 *
          ∑ s ∈ q.divisors,
            |if Squarefree (s * ∏ j, r j) ∧ (∀ j, r j ∈ q.divisors) then
              F (i.insertNth (primeLogConfiguration R s)
                (fun j => primeLogConfiguration R (r j))) /
                  (s.totient : ℝ) else 0| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hnonneg
      _ ≤ B⁻¹ ^ 40 * ∑ s ∈ q.divisors, M / (s.totient : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hnonneg
        apply Finset.sum_le_sum
        intro s hs
        simp only [abs_ite, abs_div, Nat.abs_cast, abs_zero]
        split_ifs
        · exact div_le_div_of_nonneg_right (hF _) (Nat.cast_nonneg _)
        · exact div_nonneg hM (Nat.cast_nonneg _)
      _ = M * harmonicFragmentMass W R κ / B ^ 40 := by
        change B⁻¹ ^ 40 * (∑ s ∈ q.divisors, M / (s.totient : ℝ)) =
          M * (∑ s ∈ q.divisors, (s.totient : ℝ)⁻¹) / B ^ 40
        simp only [div_eq_mul_inv, ← Finset.mul_sum, inv_pow]
        ac_rfl
  refine ⟨hy, hzSum, selbergCoefficient_weighted_erase i y,
    selberg_divisor_sum_weighted_erase i y h, ?_, ?_⟩
  · intro r hr
    obtain ⟨s, hs, hsr⟩ := hzProject r hr
    obtain ⟨hsQ, hsSq⟩ := Finset.mem_filter.mp (hyT s hs)
    have hQ := Fintype.mem_piFinset.mp hsQ
    refine ⟨?_, ?_, s, hs, hsr⟩
    · rw [← hsr]
      apply hsSq.squarefree_of_dvd
      rw [Fin.prod_univ_succAbove _ i]
      exact dvd_mul_left _ _
    · intro j
      rw [← hsr]
      exact hQ (i.succAbove j)
  · intro r
    refine ⟨hzBound r, (hzBound r).trans ?_⟩
    calc
      M * harmonicFragmentMass W R κ / B ^ 40 =
          (M * (harmonicFragmentMass W R κ / B)) / B ^ 39 := by
        rw [show B ^ 40 = B * B ^ 39 from pow_succ' B 39, div_mul_eq_div_div,
          mul_div_assoc]
      _ ≤ (M * (Real.exp Real.eulerMascheroniConstant * κ + 1)) / B ^ 39 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hM)
          (pow_nonneg hB.le _)

end PrimeGap186.PhysicalIntegralBridge

section
open Set

end

section
open Set
open scoped ContDiff

end

namespace PrimeGap186.PhysicalIntegralBridge

section
open Set
open scoped ContDiff

theorem measure_frontier_superlevel_eq_zero {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    (μ : Measure E) (f : E → ℝ) (t : ℝ)
    (hf : ∀ᵐ z ∂μ, ContinuousAt f z) (ht : μ {z | f z = t} = 0) :
    μ (frontier {z | t ≤ f z}) = 0 := by
  have he : ∀ᵐ z ∂μ, f z ≠ t := by
    apply ae_iff.mpr
    simpa only [ne_eq, not_not, Set.ofPred_mem_eq] using ht
  have hn : ∀ᵐ z ∂μ, z ∉ frontier {z | t ≤ f z} := by
    filter_upwards [hf, he] with z hz hz'
    rcases lt_or_gt_of_ne hz' with h | h
    · have hi : z ∈ interior ({z | t ≤ f z}ᶜ) := mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hz (isOpen_Iio.mem_nhds h)) (by
          intro v hv hh; exact (not_le_of_gt (show f v < t from hv)) hh))
      have := (mem_interior_iff_notMem_frontier (interior_subset hi)).mp hi
      simpa only [frontier_compl] using this
    · have hi : z ∈ interior {z | t ≤ f z} := mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hz (isOpen_Ioi.mem_nhds h)) (by
          intro v hv; exact le_of_lt (show t < f v from hv)))
      exact (mem_interior_iff_notMem_frontier (interior_subset hi)).mp hi
  simpa only [not_not, Set.ofPred_mem_eq] using (ae_iff.mp hn)

theorem tendsto_integral_of_weak_convergence {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hw : Tendsto μ l (𝓝 ν)) (f : E → ℝ) (hf : Measurable f)
    (hb : Bornology.IsBounded (Set.range f))
    (hc : ∀ᵐ z ∂(ν : Measure E), ContinuousAt f z) :
    Tendsto (fun x => ∫ z, f z ∂(μ x : Measure E)) l (𝓝 (∫ z, f z ∂(ν : Measure E))) := by
  classical
  obtain ⟨C, _hC, hCb⟩ := hb.exists_pos_norm_le
  have hfB (z) : ‖f z‖ ≤ C := hCb _ ⟨z, rfl⟩
  let u := fun z => f z + C
  have um : Measurable u := hf.add_const _
  have u0 z : 0 ≤ u z := by
    have := hfB z; rw [Real.norm_eq_abs] at this
    dsimp [u]
    linarith [neg_le_of_abs_le this]
  have uM z : u z ≤ 2*C := by
    have := hfB z; rw [Real.norm_eq_abs] at this
    dsimp [u]; linarith [le_of_abs_le this]
  have fi (η : Measure E) [IsFiniteMeasure η] : Integrable f η :=
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hfB)
  have ui (η : Measure E) [IsFiniteMeasure η] : Integrable u η :=
    (fi η).add (integrable_const C)
  have uc : ∀ᵐ z ∂(ν : Measure E), ContinuousAt u z := hc.mono
    (fun _ h => h.add continuousAt_const)
  have lev : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (2*C)),
      (ν : Measure E) (frontier {z | t ≤ u z}) = 0 := by
    have exc := (Measure.countable_meas_level_set_pos (μ := (ν : Measure E)) um).ae_notMem
      (volume : Measure ℝ)
    filter_upwards [ae_restrict_of_ae exc] with t h
    exact measure_frontier_superlevel_eq_zero _ u t uc (not_lt.mp h |>.antisymm (bot_le))
  have meas (η : Measure E) [IsFiniteMeasure η] : Measurable
      (fun t : ℝ => η.real {z | t ≤ u z}) :=
    Antitone.measurable (fun _ _ h => ENNReal.toReal_mono
      (measure_ne_top _ _) (measure_mono (fun _ hv => le_trans h hv)))
  have hl : Tendsto (fun x => ∫ t in Ioc (0 : ℝ) (2*C),
      (μ x : Measure E).real {z | t ≤ u z}) l
      (𝓝 (∫ t in Ioc (0 : ℝ) (2*C), (ν : Measure E).real {z | t ≤ u z})) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    · exact Eventually.of_forall (fun x => (meas _).aestronglyMeasurable)
    · refine Eventually.of_forall (fun x => .of_forall (fun t => ?_))
      have h0 : 0 ≤ (μ x : Measure E).real {z | t ≤ u z} := by positivity
      rw [Real.norm_of_nonneg h0]
      have hx : (μ x : Measure E) Set.univ = 1 := measure_univ
      simpa only [measureReal_def, hx, ENNReal.toReal_one] using
        ENNReal.toReal_mono (by simp : (μ x : Measure E) Set.univ ≠ ⊤)
          (measure_mono (subset_univ {z | t ≤ u z}) :
            (μ x : Measure E) {z | t ≤ u z} ≤ (μ x : Measure E) Set.univ)
    · exact integrable_const 1
    · filter_upwards [lev] with t ht
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw ht)
  have hlU : Tendsto (fun x => ∫ z, u z ∂(μ x : Measure E)) l
      (𝓝 (∫ z, u z ∂(ν : Measure E))) := by
    simpa only [(ui _).integral_eq_integral_Ioc_meas_le
        (Filter.Eventually.of_forall u0) (Filter.Eventually.of_forall uM)] using hl
  simpa only [u, integral_add (fi _) (integrable_const C), integral_const,
    probReal_univ, one_smul, add_sub_cancel_right] using hlU.sub_const C

theorem measure_pi_nnreal_smul {E : Type*} [MeasurableSpace E] (n : ℕ)
    (P : Measure E) [IsFiniteMeasure P] (b : ℝ≥0) :
    Measure.pi (fun _ : Fin n => b • P) =
      ((b : ℝ≥0∞) ^ n) • Measure.pi (fun _ : Fin n => P) := by
  apply Measure.pi_eq
  intro t ht
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Measure.coe_nnreal_smul_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem tendsto_integral_pi_smul {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E]
    (n : ℕ) (P : ℝ → ProbabilityMeasure E) (P₀ : ProbabilityMeasure E)
    (b : ℝ → ℝ≥0) (b₀ : ℝ≥0) (hb₀ : b₀ ≠ 0)
    (hP : Tendsto P atTop (𝓝 P₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (f : (Fin n → E) → ℝ) (hf : Measurable f)
    (hfB : Bornology.IsBounded (Set.range f))
    (hfC : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => b₀ • (P₀ : Measure E)), ContinuousAt f z) :
    Tendsto
      (fun x => ∫ z, f z ∂Measure.pi (fun _ : Fin n => b x • (P x : Measure E))) atTop
      (𝓝 (∫ z, f z ∂Measure.pi (fun _ : Fin n => b₀ • (P₀ : Measure E)))) := by
  have hw : Tendsto (fun x => ProbabilityMeasure.pi (fun _ : Fin n => P x)) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin n => P₀))) :=
    (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 (fun _ => hP))
  have hc : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => (P₀ : Measure E)), ContinuousAt f z := by
    rw [measure_pi_nnreal_smul] at hfC
    exact (Measure.ae_ennreal_smul_measure_iff
      (pow_ne_zero _ (by exact_mod_cast hb₀))).mp hfC
  have hw' := tendsto_integral_of_weak_convergence hw f hf hfB hc
  have hs := (((NNReal.continuous_coe.tendsto b₀).comp hb).pow n).mul hw'
  simpa only [measure_pi_nnreal_smul, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.coe_toReal, smul_eq_mul, Function.comp_def, ProbabilityMeasure.toMeasure_pi] using hs

open Classical in
theorem measure_pi_sum_dirac_eq {E α : Type*} [MeasurableSpace E] (n : ℕ)
    (Q : Finset α) (w : α → ℝ≥0) (u : α → E) :
    Measure.pi (fun _ : Fin n => (∑ s ∈ Q, w s • Measure.dirac (u s))) =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Q),
        (∏ j, w (r j)) • Measure.dirac (fun j => u (r j)) := by
  apply Measure.pi_eq
  intro t ht
  have htp : MeasurableSet (Set.univ.pi t) := MeasurableSet.univ_pi ht
  simp only [sum_apply, Measure.coe_nnreal_smul_apply,
    Measure.dirac_apply' _ htp, Measure.dirac_apply' _ (ht _)]
  simp_rw [show (Set.univ : Set (Fin n)) = (Finset.univ : Finset (Fin n)) from (by ext; simp),
    Set.indicator_pi_one_apply]
  simp_rw [ENNReal.ofNNReal_finsetProd]
  have hp (z : Fin n → α) := Finset.prod_mul_distrib
    (s := (Finset.univ : Finset (Fin n)))
    (f := fun i : Fin n => (w (z i) : ℝ≥0∞)) (g := fun i => (t i).indicator 1 (u (z i)))
  simp_rw [← hp]
  exact Eq.symm (Finset.prod_univ_sum _
    (fun j : Fin n => fun z : α => (w z : ℝ≥0∞) * (t j).indicator 1 (u z)))

open Classical in
theorem integral_mix_pi {E α : Type*} [MeasurableSpace E]
    (n : ℕ) (Q : Finset α) (w : α → ℝ≥0) (u : α → E) (f : (Fin n → E) → ℝ)
    (hf : StronglyMeasurable f) :
    (∫ z, f z ∂Measure.pi (fun _ : Fin n => ∑ s ∈ Q, w s • Measure.dirac (u s))) =
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Q),
      (∏ j, (w (r j) : ℝ)) * f (fun j => u (r j)) := by
  rw [measure_pi_sum_dirac_eq n Q, integral_finsetSum_measure]
  · simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_prod,
      integral_dirac' _ _ hf]
  · intro r _
    exact (integrable_dirac' hf (by finiteness)).smul_measure_nnreal

theorem harmonicConfigurationMass_map_fragmentBandMasses_eq_sum_dirac {m : ℕ}
    (a : Fin (m + 2) → ℝ) (W : ℕ) (R κ : ℝ) :
    ((harmonicConfigurationMass W R κ).map
      (fragmentBandMasses a) : Measure (Fin (m + 1) → ℝ)) =
      ∑ s ∈ (∏ p ∈ fragmentPrimes W R κ, p).divisors,
        ((Nat.totient s : ℝ)⁻¹).toNNReal •
          Measure.dirac (fragmentBandMasses a
            (primeLogConfiguration R s)) := by
  apply Measure.ext
  intro t ht
  rw [FiniteMeasure.toMeasure_map, Measure.map_apply
    (measurable_fragmentBandMasses a) ht]
  let atom (s : ℕ) : FiniteMeasure (FiniteMeasure ℝ) :=
    ⟨Measure.dirac (primeLogConfiguration R s), inferInstance⟩
  have ha (s : ℕ) :
      (((((s.totient : ℝ)⁻¹).toNNReal • atom s) : FiniteMeasure (FiniteMeasure ℝ)) :
        Measure (FiniteMeasure ℝ)) =
          ((s.totient : ℝ)⁻¹).toNNReal •
            Measure.dirac (primeLogConfiguration R s) := by
    rw [FiniteMeasure.toMeasure_smul]
    rfl
  change ((↑(∑ s ∈ (∏ p ∈ fragmentPrimes W R κ, p).divisors,
      ((s.totient : ℝ)⁻¹).toNNReal • atom s) : Measure (FiniteMeasure ℝ))
        (fragmentBandMasses a ⁻¹' t)) = _
  rw [FiniteMeasure.toMeasure_sum]
  simp_rw [sum_apply, ha, Measure.coe_nnreal_smul_apply,
    Measure.dirac_apply' _ ((measurable_fragmentBandMasses a) ht),
    Measure.dirac_apply' _ ht]
  rfl

theorem fragmentNormalization_pos (H : Finset ℕ) (x R : ℝ) (hR : 1 < R) :
    0 < fragmentNormalization (presievingModulus H x) R := by
  have hw : 0 < presievingModulus H x := presieving_pos H x
  exact mul_pos (div_pos (by exact_mod_cast Nat.totient_pos.mpr hw)
    (by exact_mod_cast hw)) (Real.log_pos hR)

theorem tendsto_harmonic_pi_sum {m : ℕ}
    (H : Finset ℕ) (ρ κ : ℝ) (a : Fin (m + 2) → ℝ)
    (hρ : 0 < ρ) (hκ : 0 < κ) (ha : StrictMono a) (ha0 : a 0 = 0)
    (ha1 : a (Fin.last (m + 1)) = κ) (n : ℕ)
    (K : (Fin n → Fin (m + 1) → ℝ) → ℝ)
    (hK : Measurable K) (hKb : Bornology.IsBounded (Set.range K))
    (hKc : ∀ᵐ Y ∂Measure.pi (fun _ : Fin n =>
      ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
        Measure.map (fragmentBandMasses a) (fragmentLaw κ)),
      ContinuousAt K Y) :
    let R : ℝ → ℝ := fun x => x ^ ρ
    let W := presievingModulus H
    let B : ℝ → ℝ := fun x => fragmentNormalization (W x) (R x)
    let q : ℝ → Finset ℕ := fun x =>
      (∏ p ∈ fragmentPrimes (W x) (R x) κ, p).divisors
    let u : ℝ → ℕ → Fin (m + 1) → ℝ := fun x s => fragmentBandMasses a
      (primeLogConfiguration (R x) s)
    Filter.Tendsto (fun x : ℝ => (B x ^ n)⁻¹ *
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n => q x), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
          K (fun j => u x (r j))) Filter.atTop
      (𝓝 (∫ Y, K Y ∂Measure.pi (fun _ : Fin n =>
        ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
          Measure.map (fragmentBandMasses a) (fragmentLaw κ)))) := by
  classical
  intro R W B q u
  let P : ProbabilityMeasure (FiniteMeasure ℝ) :=
    ⟨fragmentLaw κ, fragmentLaw_isProbabilityMeasure κ⟩
  let L := P.toFiniteMeasure.map (fragmentBandMasses a)
  let P₀ := L.normalize
  let V : ℝ → FiniteMeasure (Fin (m + 1) → ℝ) := fun x =>
    (harmonicConfigurationMass (W x) (R x) κ).map (fragmentBandMasses a)
  let b : ℝ → ℝ≥0 := fun x =>
    (harmonicFragmentMass (W x) (R x) κ / B x).toNNReal
  let b₀ : ℝ≥0 := (Real.exp Real.eulerMascheroniConstant * κ).toNNReal
  have hL : P₀.toFiniteMeasure = L := by
    dsimp [P₀, L]
    rw [FiniteMeasure.normalize_map _ P.toFiniteMeasure_ne_zero
      (measurable_fragmentBandMasses a),
      ProbabilityMeasure.toFiniteMeasure_normalize_eq_self]
    apply FiniteMeasure.toMeasure_injective
    rfl
  have hν : ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
          Measure.map (fragmentBandMasses a) (fragmentLaw κ) =
        b₀ • (P₀ : Measure (Fin (m + 1) → ℝ)) := by
    have hP₀ : (P₀ : Measure (Fin (m + 1) → ℝ)) = (L : Measure (Fin (m + 1) → ℝ)) :=
      congrArg (fun z : FiniteMeasure (Fin (m + 1) → ℝ) => (z : Measure (Fin (m + 1) → ℝ))) hL
    rw [hP₀]
    change (ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ)) •
      (Measure.map (fragmentBandMasses a) (P : Measure _)) =
      (b₀ : ℝ≥0∞) • (Measure.map (fragmentBandMasses a) (P : Measure _))
    have hb : (b₀ : ℝ≥0∞) = ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (mul_pos (Real.exp_pos _) hκ).le]
      congr 1
      apply Subtype.ext
      simp [b₀, Real.toNNReal_of_nonneg (mul_pos (Real.exp_pos _) hκ).le]
    rw [← hb]
  have hw := harmonic_fragment_band_vector_tendsto
    H ρ κ a hρ hκ ha ha0 ha1
  have hp : Tendsto (fun x => (V x).normalize) atTop (𝓝 P₀) := hw.fst_nhds
  have hb : Tendsto b atTop (𝓝 b₀) := tendsto_real_toNNReal
    (harmonic_fragment_normalizer_tendsto H ρ κ hρ hκ)
  have hb0 : b₀ ≠ 0 := by
    apply ne_of_gt
    exact Real.toNNReal_pos.mpr (mul_pos (Real.exp_pos _) hκ)
  rw [hν] at hKc ⊢
  have ht := tendsto_integral_pi_smul n (fun x => (V x).normalize) P₀ b b₀ hb0 hp hb K hK hKb hKc
  apply ht.congr'
  filter_upwards [(tendsto_rpow_atTop hρ).eventually_gt_atTop 1] with x hx
  have hB : 0 < B x := fragmentNormalization_pos H x (R x) hx
  have hVm : (V x).mass.toReal = harmonicFragmentMass (W x) (R x) κ := by
    dsimp [V]
    rw [FiniteMeasure.mass_map_of_aemeasurable _
        (measurable_fragmentBandMasses a).aemeasurable,
      harmonicConfigurationMass_mass]
  have heq : (b x) • ( (V x).normalize : Measure (Fin (m + 1) → ℝ)) =
      ((B x)⁻¹).toNNReal • (V x : Measure (Fin (m + 1) → ℝ)) := by
    have ht' := FiniteMeasure.inv_toNNReal_smul_eq_mass_div_smul_normalize (V x) (B x)
    apply Eq.symm
    have ht'' := congrArg (fun z : FiniteMeasure (Fin (m + 1) → ℝ) =>
      (z : Measure (Fin (m + 1) → ℝ))) ht'
    simpa only [FiniteMeasure.toMeasure_smul,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hVm, b]
      using ht''
  calc
    _ = (∫ z, K z ∂Measure.pi (fun _ : Fin n =>
      ((B x)⁻¹).toNNReal • (∑ s ∈ q x,
        ((Nat.totient s : ℝ)⁻¹).toNNReal • Measure.dirac (u x s)))) := by
      congr 2
      apply funext
      intro j
      rw [heq]
      rw [harmonicConfigurationMass_map_fragmentBandMasses_eq_sum_dirac]
    _ = _ := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [integral_mix_pi n _ _ _ K hK.stronglyMeasurable]
      simp only [NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.mpr hB.le),
        Real.coe_toNNReal _ (inv_nonneg.mpr (Nat.cast_nonneg _)), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow, ← Finset.mul_sum,
        mul_assoc]

open Classical in
theorem exists_shared_prime_of_not_squarefree_prod {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (r : ι → ℕ)
    (hr : ∀ j, r j ∈ (∏ p ∈ S, p).divisors) (h : ¬ Squarefree (∏ j, r j)) :
    ∃ j k, j ≠ k ∧ ∃ p ∈ S, p ∣ r j ∧ p ∣ r k := by
  by_contra! hn
  apply h
  have hq : Squarefree (∏ p ∈ S, p) := squarefree_prime_prod S hS
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro j _ k _ hjk
    apply Nat.coprime_iff_isRelPrime.mp
    apply Nat.coprime_of_dvd
    intro p hp hj hk
    have hpd : p ∣ ∏ q ∈ S, q := dvd_trans hj (Nat.mem_divisors.mp (hr j)).1
    have hpS : p ∈ S := by
      rw [← Nat.primeFactors_prod hS]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hq.ne_zero⟩
    exact hn j k hjk p hpS hj hk
  · intro j _
    exact hq.squarefree_of_dvd (Nat.mem_divisors.mp (hr j)).1

theorem reciprocal_totient_product_sum_shared_prime_eq_div_sq {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (j k : ι) (hjk : j ≠ k)
    (p : ℕ) (hpS : p ∈ S) :
    let Q := (∏ p ∈ S, p).divisors
    let M : ℝ := ∑ s ∈ Q, (Nat.totient s : ℝ)⁻¹
    (∑ r ∈ Fintype.piFinset (fun _ : ι => Q),
      (∏ l, (Nat.totient (r l) : ℝ)⁻¹) *
        (if p ∣ r j ∧ p ∣ r k then 1 else 0)) = M ^ (Fintype.card ι) / (p : ℝ) ^ 2 := by
  classical
  intro Q M
  let A := ({j, k} : Finset ι)
  let u := fun l s => if l ∈ A then
      (Nat.totient s : ℝ)⁻¹ * (if p ∣ s then (1 : ℝ) else 0) else (Nat.totient s : ℝ)⁻¹
  have hu (l : ι) (s : ℕ) : u l s =
      (Nat.totient s : ℝ)⁻¹ * (if l ∈ A → p ∣ s then 1 else 0) := by
    by_cases hl : l ∈ A <;> simp [u, hl]
  have hv (r : ι → ℕ) : (∏ l, u l (r l)) = (∏ l, (Nat.totient (r l) : ℝ)⁻¹) *
      (if p ∣ r j ∧ p ∣ r k then 1 else 0) := by
    simp only [hu, Finset.prod_mul_distrib, Fintype.prod_boole]
    simp [A, or_imp, forall_and]
  simp_rw [← hv]
  rw [Finset.sum_prod_piFinset]
  have hs (l : ι) : (∑ d ∈ Q, u l d) = M * (if l ∈ A then (p : ℝ)⁻¹ else 1) := by
    by_cases hl : l ∈ A
    · simp only [u, hl, ↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, marked_reciprocal_totient_sum S hS hpS]
      simp only [M, Q, div_eq_mul_inv]
    · simp [u, hl, M]
  simp_rw [hs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_ite_mem_eq]
  simp [A, hjk, pow_two, div_eq_mul_inv, mul_inv_rev]

theorem bad_configuration_indicator_le_shared_prime_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (ok : (ι → ℕ) → Prop) [DecidablePred ok]
    (hwit : ∀ r, (∀ j, r j ∈ (∏ p ∈ S, p).divisors) → ¬ ok r →
      ∃ j k, j ≠ k ∧ ∃ p ∈ S, p ∣ r j ∧ p ∣ r k)
    (r : ι → ℕ) (hr : r ∈ Fintype.piFinset (fun _ : ι => (∏ p ∈ S, p).divisors)) :
    (if ok r then (0 : ℝ) else 1) ≤
      ∑ j, ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k),
        ∑ p ∈ S, (if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0) := by
  classical
  have non (j k) (p) : 0 ≤ (if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  by_cases hh : ok r
  · simp only [ite_eq_left hh]
    exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ =>
      Finset.sum_nonneg (fun p _ => non j k p)))
  · rw [ite_eq_right hh]
    obtain ⟨j,k,hne,p,hpS,hj,hk⟩ := hwit r (Fintype.mem_piFinset.mp hr) hh
    calc
      (1 : ℝ) = (if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0) := (ite_eq_left ⟨hj,hk⟩).symm
      _ ≤ ∑ p ∈ S, if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun z : ℕ => if z ∣ r j ∧ z ∣ r k then (1 : ℝ) else 0)
          (fun _ _ => non j k _) hpS
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k),
          ∑ p ∈ S, if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0 := Finset.single_le_sum
            (f := fun b => ∑ p ∈ S, if p ∣ r j ∧ p ∣ r b then (1 : ℝ) else 0)
            (by intro b _; exact Finset.sum_nonneg (fun p _ => non j b p))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      _ ≤ ∑ j, ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k),
          ∑ p ∈ S, if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0 := Finset.single_le_sum
            (f := fun b => ∑ k ∈ Finset.univ.filter (fun k : ι => b ≠ k),
              ∑ p ∈ S, if p ∣ r b ∧ p ∣ r k then (1 : ℝ) else 0)
            (by intro b _; exact Finset.sum_nonneg (fun k _ => Finset.sum_nonneg
                (fun p _ => non b k p))) (Finset.mem_univ j)

theorem sum_shared_prime_weights_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    let Q := (∏ p ∈ S, p).divisors
    let T := Fintype.piFinset (fun _ : ι => Q)
    let M := (∑ s ∈ Q, (Nat.totient s : ℝ)⁻¹)
    (∑ r ∈ T, (∏ l, (Nat.totient (r l) : ℝ)⁻¹) *
      (∑ j, ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k), ∑ p ∈ S,
        (if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0))) ≤
      (Fintype.card ι : ℝ) ^ 2 * M ^ (Fintype.card ι) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
  classical
  intro Q T M
  have h0 : 0 ≤ M := Finset.sum_nonneg fun s _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  calc
    _ = ∑ j, ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k), ∑ p ∈ S,
        ∑ r ∈ T, (∏ l, (Nat.totient (r l) : ℝ)⁻¹) *
          (if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      funext j
      rw [Finset.sum_comm]
      congr 1
      funext k
      rw [Finset.sum_comm]
    _ = ∑ j, ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k), ∑ p ∈ S,
        M ^ (Fintype.card ι) / (p : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro p hp
      exact reciprocal_totient_product_sum_shared_prime_eq_div_sq S hS j k
        (Finset.mem_filter.mp hk).2 p hp
    _ ≤ ∑ j : ι, ∑ _k : ι, ∑ p ∈ S, M ^ (Fintype.card ι) / (p : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun k : ι => j ≠ k) Finset.univ)
        (by intro k _ _; exact Finset.sum_nonneg (fun p _ =>
          div_nonneg (pow_nonneg h0 _) (sq_nonneg _)))
    _ = _ := by simp [div_eq_mul_inv, ← Finset.mul_sum, pow_two]; ring

theorem harmonic_restriction_error_le_shared_prime_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (ok : (ι → ℕ) → Prop) [DecidablePred ok]
    (hwit : ∀ r, (∀ j, r j ∈ (∏ p ∈ S, p).divisors) → ¬ ok r →
      ∃ j k, j ≠ k ∧ ∃ p ∈ S, p ∣ r j ∧ p ∣ r k)
    (f : (ι → ℕ) → ℝ) (C : ℝ) (hf : ∀ r, ‖f r‖ ≤ C) :
    let Q := (∏ p ∈ S, p).divisors
    let T := Fintype.piFinset (fun _ : ι => Q)
    let M := (∑ s ∈ Q, (Nat.totient s : ℝ)⁻¹)
    ‖(∑ r ∈ T, (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * (if ok r then f r else 0)) -
      (∑ r ∈ T, (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * f r)‖ ≤
      C * (Fintype.card ι : ℝ) ^ 2 * M ^ (Fintype.card ι) * ∑ p ∈ S, 1 / (p : ℝ) ^ 2 := by
  classical
  intro Q T M
  have C0 : 0 ≤ C := (norm_nonneg (f (fun _ => 1))).trans (hf _)
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ T, ‖(∏ j, (Nat.totient (r j) : ℝ)⁻¹) * (if ok r then f r else 0) -
          (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * f r‖ := norm_sum_le _ _
    _ ≤ C * (∑ r ∈ T, (∏ l, (Nat.totient (r l) : ℝ)⁻¹) *
        (∑ j, ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k),
          ∑ p ∈ S, (if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      have hp : 0 ≤ ∏ j, (Nat.totient (r j) : ℝ)⁻¹ := Finset.prod_nonneg
        (fun j _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      by_cases hgood : ok r
      · simp only [ite_eq_left hgood, sub_self, norm_zero]
        apply mul_nonneg C0
        apply mul_nonneg hp
        apply Finset.sum_nonneg; intro j hj
        apply Finset.sum_nonneg; intro k hk
        exact Finset.sum_nonneg (fun p _ => by split_ifs <;> norm_num)
      · simp only [ite_eq_right hgood, mul_zero, zero_sub, norm_neg, norm_mul]
        rw [Real.norm_eq_abs, abs_of_nonneg hp]
        calc
          _ ≤ (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * C := by gcongr; exact hf r
          _ = C * (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * 1 := by ring
          _ ≤ _ := by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
              (by simpa only [ite_eq_right hgood] using
                bad_configuration_indicator_le_shared_prime_count S ok hwit r hr)
                (mul_nonneg C0 hp)
    _ ≤ _ := by
      have hz := mul_le_mul_of_nonneg_left (sum_shared_prime_weights_le (ι := ι) S hS) C0
      simpa only [T, Q, M, mul_assoc] using hz

theorem fragmentPrimes_sum_inv_sq_le_presieved_prime_tail (H : Finset ℕ) (x R κ : ℝ) :
    (∑ p ∈ fragmentPrimes (presievingModulus H x)
        R κ, 1 / (p : ℝ) ^ 2) ≤
      ∑' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ presievingModulus H x
        then 1 / (p : ℝ) ^ 2 else 0 := by
  classical
  let g : ℕ → ℝ := fun p => if Nat.Prime p ∧
      ¬ p ∣ presievingModulus H x then 1/(p : ℝ) ^ 2 else 0
  have hsum : Summable (fun p : ℕ => 1 / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun _ => by dsimp [g]; split_ifs <;> positivity)
    (fun p => by dsimp [g]; split_ifs <;> simp)
    hsum
  calc
    _ = ∑ p ∈ fragmentPrimes (presievingModulus H x)
        R κ, g p := by
      apply Finset.sum_congr rfl
      intro p hp
      have h := Finset.mem_filter.mp hp
      simp [g, Nat.prime_of_mem_primesLE h.1, h.2]
    _ ≤ _ := hg.sum_le_tsum _ fun p _ => by dsimp [g]; split_ifs <;> positivity

open Classical in
theorem normalized_harmonic_restriction_error_le {n : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (ok : (Fin n → ℕ) → Prop) [DecidablePred ok]
    (hok : ∀ r, (∀ j, r j ∈ (∏ p ∈ S, p).divisors) → ¬ ok r →
      ∃ j k, j ≠ k ∧ ∃ p ∈ S, p ∣ r j ∧ p ∣ r k)
    (K : (Fin n → ℕ) → ℝ) (C : ℝ) (hK : ∀ r, ‖K r‖ ≤ C)
    (B : ℝ) (hB : 0 < B) :
    ‖(B ^ n)⁻¹ * (∑ r ∈ Fintype.piFinset (fun _ : Fin n => (∏ p ∈ S, p).divisors),
      (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * (if ok r then K r else 0)) -
     (B ^ n)⁻¹ * (∑ r ∈ Fintype.piFinset (fun _ : Fin n => (∏ p ∈ S, p).divisors),
      (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * K r)‖ ≤
      (B ^ n)⁻¹ * (C * (Fintype.card (Fin n) : ℝ) ^ 2 *
        ((∑ d ∈ (∏ p ∈ S, p).divisors, (d.totient : ℝ)⁻¹)) ^ n *
        ∑ p ∈ S, 1/(p : ℝ) ^ 2) := by
  rw [← mul_sub, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hB.le _))]
  classical
  exact mul_le_mul_of_nonneg_left (by simpa only [Fintype.card_fin] using
    (harmonic_restriction_error_le_shared_prime_tail (ι := Fin n) S hS ok hok K C hK))
    (inv_nonneg.mpr (pow_nonneg hB.le _))

theorem tendsto_restricted_harmonic_pi_sum {m n : ℕ}
    (Hs : Finset ℕ) (ρ κ : ℝ) (a : Fin (m + 2) → ℝ)
    (hρ : 0 < ρ) (hκ : 0 < κ) (ha : StrictMono a) (ha0 : a 0 = 0)
    (ha1 : a (Fin.last (m + 1)) = κ)
    (ok : (Fin n → ℕ) → Prop) [DecidablePred ok]
    (hok : ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      ∀ r, (∀ j, r j ∈ (∏ p ∈ S, p).divisors) → ¬ ok r →
        ∃ j k, j ≠ k ∧ ∃ p ∈ S, p ∣ r j ∧ p ∣ r k)
    (K : (Fin n → Fin (m + 1) → ℝ) → ℝ)
    (hK : Measurable K) (hKb : Bornology.IsBounded (Set.range K))
    (hKc : ∀ᵐ Y ∂Measure.pi (fun _ : Fin n =>
      ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
        Measure.map (fragmentBandMasses a) (fragmentLaw κ)),
      ContinuousAt K Y) :
    let R : ℝ → ℝ := fun x => x ^ ρ
    let W := presievingModulus Hs
    let B : ℝ → ℝ := fun x => fragmentNormalization (W x) (R x)
    let q : ℝ → Finset ℕ := fun x =>
      (∏ p ∈ fragmentPrimes (W x) (R x) κ, p).divisors
    let u : ℝ → ℕ → Fin (m + 1) → ℝ := fun x s => fragmentBandMasses a
      (primeLogConfiguration (R x) s)
    Filter.Tendsto (fun x : ℝ => (B x ^ n)⁻¹ *
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n => q x), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
        (if ok r then K (fun j => u x (r j)) else 0)) Filter.atTop
      (𝓝 (∫ Y, K Y ∂Measure.pi (fun _ : Fin n =>
        ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
          Measure.map (fragmentBandMasses a) (fragmentLaw κ)))) := by
  classical
  intro R W B q u
  obtain ⟨C, Cpos, hC⟩ := hKb.exists_pos_norm_le
  let good := fun x : ℝ => (B x ^ n)⁻¹ *
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => q x), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
      (if ok r then K (fun j => u x (r j)) else 0)
  let full := fun x : ℝ => (B x ^ n)⁻¹ *
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => q x), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
       K (fun j => u x (r j))
  have hfull : Tendsto full atTop
      (𝓝 (∫ Y, K Y ∂Measure.pi (fun _ : Fin n =>
        ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
          Measure.map (fragmentBandMasses a) (fragmentLaw κ)))) :=
    tendsto_harmonic_pi_sum Hs ρ κ a hρ hκ ha ha0 ha1 n K hK hKb hKc
  let M := fun x => harmonicFragmentMass (W x) (R x) κ
  let tail := fun x => ∑' p : ℕ,
      if Nat.Prime p ∧ ¬ p ∣ W x then 1/(p : ℝ) ^ 2 else 0
  let err := fun x => C * (Fintype.card (Fin n) : ℝ) ^ 2 * (M x / B x) ^ n * tail x
  have ht : Tendsto err atTop (𝓝 0) := by
    have h := ((harmonic_fragment_normalizer_tendsto
      Hs ρ κ hρ hκ).pow n).const_mul (C * (Fintype.card (Fin n) : ℝ) ^ 2)
    simpa only [err, M, W, R, B, mul_zero] using
      h.mul (presieved_prime_square_tail_tendsto Hs)
  have hd : ∀ᶠ x : ℝ in atTop, ‖good x - full x‖ ≤ err x := by
    filter_upwards [(tendsto_rpow_atTop hρ).eventually_gt_atTop 1] with x hx
    have hB := fragmentNormalization_pos Hs x (R x) hx
    let S := fragmentPrimes (W x) (R x) κ
    have hS : ∀ p ∈ S, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have hpnt := normalized_harmonic_restriction_error_le S hS ok (hok S hS)
      (fun r => K fun j => u x (r j)) C (fun r => hC _ ⟨_, rfl⟩) (B x) hB
    change ‖good x - full x‖ ≤ _
    have ht' : (∑ p ∈ S, 1/(p : ℝ) ^ 2) ≤ tail x :=
    fragmentPrimes_sum_inv_sq_le_presieved_prime_tail Hs x (R x) κ
    have MM : 0 ≤ M x := Finset.sum_nonneg (fun s _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    calc
      _ ≤ (B x ^ n)⁻¹ * (C * (Fintype.card (Fin n) : ℝ) ^ 2 * M x ^ n *
              ∑ p ∈ S, 1/(p : ℝ) ^ 2) := hpnt
      _ ≤ (B x ^ n)⁻¹ * (C * (Fintype.card (Fin n) : ℝ) ^ 2 * M x ^ n * tail x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht'
          (mul_nonneg (mul_nonneg Cpos.le (sq_nonneg _)) (pow_nonneg MM n)))
          (inv_nonneg.mpr (pow_nonneg hB.le n))
      _ = err x := by simp only [err, div_pow]; ring
  have hz : Tendsto (fun x => good x - full x) atTop (𝓝 0) := squeeze_zero_norm' hd ht
  simpa [good, sub_add_cancel] using hz.add hfull

theorem sum_pi_snoc {n : ℕ} (Q : Finset ℕ) (f : (Fin (n + 1) → ℕ) → ℝ) :
    (∑ u ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Q), f u) =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Q), ∑ s ∈ Q, f (Fin.snoc r s) := by
  classical
  have hf : Fintype.piFinset (fun _ : Fin (n + 1) => Q) =
      { r ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Q) | True } := by simp
  rw [hf, Finset.filter_piFinset_eq_map_snocEquiv
    (fun _ : Fin (n + 1) => Q) (fun _ => True)]
  simp only [Finset.filter_true, Finset.sum_map, Finset.sum_product]
  rw [Finset.sum_comm]
  change (∑ x ∈ Fintype.piFinset (fun _ : Fin n => Q), ∑ s ∈ Q, f (Fin.snoc x s)) = _
  rfl

theorem squarefree_prod_of_squarefree_mul_prod {n : ℕ} (r : Fin n → ℕ) (s : ℕ) :
    Squarefree (s * ∏ j, r j) → Squarefree (∏ j, r j) := fun h =>
  h.squarefree_of_dvd (dvd_mul_left _ _)

open Classical in
theorem harmonic_sum_snoc_insertNth {n : ℕ} {E : Type*} (Q : Finset ℕ) (i : Fin (n + 1))
    (u : ℕ → E) (G : (Fin n → E) → ℝ) (F : (Fin (n + 1) → E) → ℝ) :
    (∑ t ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Q),
      (∏ j, (Nat.totient (t j) : ℝ)⁻¹) *
        (if Squarefree (∏ j, t j) then G (fun j => u (t j.castSucc)) *
            F (fun l => u (i.insertNth (α := fun _ => ℕ) (t (Fin.last n))
              (Fin.init t) l)) else 0)) =
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Q),
      (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
        (if Squarefree (∏ j, r j) then G (fun j => u (r j)) else 0) *
          ∑ a ∈ Q, (a.totient : ℝ)⁻¹ *
            (if Squarefree (a * ∏ j, r j) then
              F (fun l => u (i.insertNth (α := fun _ => ℕ) a r l)) else 0) := by
  rw [sum_pi_snoc Q]
  simp only [Fin.prod_snoc, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last]
  apply Finset.sum_congr rfl
  intro r _
  have hprod (b : ℕ) : (∏ j, (Nat.totient (Fin.snoc (α := fun _ => ℕ) r b j) : ℝ)⁻¹) =
      (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * (Nat.totient b : ℝ)⁻¹ := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [hprod]
  by_cases h : Squarefree (b * ∏ j, r j)
  · have hr : Squarefree (∏ j, r j) := squarefree_prod_of_squarefree_mul_prod r b h
    simp only [hr, h, mul_comm (∏ j : Fin n, r j) b, ite_true]
    ring
  · have h' : ¬ Squarefree ((∏ j, r j) * b) := by simpa [mul_comm] using h
    by_cases hr : Squarefree (∏ j, r j) <;> simp [h, h', hr]

open Classical in
theorem harmonic_sum_snoc_snoc_insertNth {n : ℕ} {E : Type*} (Q : Finset ℕ) (i : Fin (n + 1))
    (u : ℕ → E) (F F' : (Fin (n + 1) → E) → ℝ) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin (n + 1 + 1) => Q),
      (∏ j, (Nat.totient (v j) : ℝ)⁻¹) *
        (if Squarefree (∏ j : Fin (n + 1), v j.castSucc) ∧
              Squarefree ((∏ j : Fin n, v j.castSucc.castSucc) * v (Fin.last (n + 1))) then
           F (fun l => u (i.insertNth (α := fun _ => ℕ) (v (Fin.last n).castSucc)
              (Fin.init (Fin.init v)) l)) *
           F' (fun l => u (i.insertNth (α := fun _ => ℕ) (v (Fin.last (n + 1)))
               (Fin.init (Fin.init v)) l)) else 0)) =
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Q), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
      (∑ a ∈ Q, (a.totient : ℝ)⁻¹ *
          (if Squarefree (a * ∏ j, r j) then
              F (fun l => u (i.insertNth (α := fun _ => ℕ) a r l)) else 0)) *
      (∑ b ∈ Q, (b.totient : ℝ)⁻¹ *
          (if Squarefree (b * ∏ j, r j) then
            F' (fun l => u (i.insertNth (α := fun _ => ℕ) b r l)) else 0)) := by
  rw [sum_pi_snoc Q]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]
  rw [sum_pi_snoc Q]
  simp only [Fin.prod_snoc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]
  apply Finset.sum_congr rfl
  intro r _
  have hprod (a b : ℕ) : (∏ j, (Nat.totient (Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) r a) b j) : ℝ)⁻¹) =
      ((∏ j, (Nat.totient (r j) : ℝ)⁻¹) * (a.totient : ℝ)⁻¹) * (b.totient : ℝ)⁻¹ := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [hprod]
  rw [mul_assoc, Finset.mul_sum]
  conv_rhs =>
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases h : Squarefree (b * ∏ j, r j) <;> by_cases h' : Squarefree (c * ∏ j, r j) <;>
    simp only [h, h', mul_comm (∏ j : Fin n, r j), ite_true, ite_false,
      and_true, and_false] <;> ring

theorem sum_four_linear_terms {α : Type*} (T : Finset α) (f0 f1 f2 f3 : α → ℝ)
    (c d e : ℝ) :
    c * (∑ i ∈ T, f0 i) + d * (∑ i ∈ T, f1 i) + d * (∑ i ∈ T, f2 i) + e * (∑ i ∈ T, f3 i) =
      ∑ i ∈ T, (c * f0 i + d * f1 i + d * f2 i + e * f3 i) := by
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem polarized_harmonic_sum_expansion {E : Type*} (i : Fin 40) (Q : Finset ℕ)
    (B : ℝ) (hB : B ≠ 0) (U : ℕ → E)
    (G G' : (Fin 39 → E) → ℝ) (F F' : (Fin 40 → E) → ℝ) :
    let T39 := (Fintype.piFinset (fun _ : Fin 39 => Q)).filter
      (fun r => Squarefree (∏ j, r j))
    let T40 := (Fintype.piFinset (fun _ : Fin 40 => Q)).filter
      (fun r => Squarefree (∏ j, r j))
    let w := fun K : (Fin 39 → E) → ℝ =>
      ∑ r ∈ T39, Finsupp.single r (K (fun j => U (r j)) / B ^ 39)
    let y := fun K : (Fin 40 → E) → ℝ =>
      ∑ r ∈ T40, Finsupp.single r (K (fun j => U (r j)) / B ^ 40)
    let erase := fun v : (Fin 40 → ℕ) →₀ ℝ =>
      v.sum (fun r vr => Finsupp.single (fun j => r (i.succAbove j))
        (vr / ((r i).totient : ℝ)))
    let z := w G + erase (y F)
    let z' := w G' + erase (y F')
    B ^ 39 * z.sum (fun r zr => zr * z' r / ∏ j, ((r j).totient : ℝ)) =
      (B ^ 39)⁻¹ * (∑ r ∈ Fintype.piFinset (fun _ : Fin 39 => Q),
        (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
          (if Squarefree (∏ j, r j) then G (fun j => U (r j))*G' (fun j => U (r j)) else 0)) +
      (B ^ 40)⁻¹ * (∑ t ∈ Fintype.piFinset (fun _ : Fin 40 => Q),
        (∏ j, (Nat.totient (t j) : ℝ)⁻¹) *
          (if Squarefree (∏ j, t j) then
            G (fun j => U (t j.castSucc)) *
              F' (fun l => U (i.insertNth (α := fun _ => ℕ) (t (Fin.last 39))
                (Fin.init t) l)) else 0)) +
      (B ^ 40)⁻¹ * (∑ t ∈ Fintype.piFinset (fun _ : Fin 40 => Q),
        (∏ j, (Nat.totient (t j) : ℝ)⁻¹) *
          (if Squarefree (∏ j, t j) then
            G' (fun j => U (t j.castSucc)) *
            F (fun l => U (i.insertNth (α := fun _ => ℕ) (t (Fin.last 39))
              (Fin.init t) l)) else 0)) +
      (B ^ 41)⁻¹ * (∑ v ∈ Fintype.piFinset (fun _ : Fin 41 => Q),
        (∏ j, (Nat.totient (v j) : ℝ)⁻¹) *
          (if Squarefree (∏ j : Fin 40, v j.castSucc) ∧
              Squarefree ((∏ j : Fin 39, v j.castSucc.castSucc) * v (Fin.last 40)) then
            F (fun l => U (i.insertNth (α := fun _ => ℕ) (v (Fin.last 39).castSucc)
                (Fin.init (Fin.init v)) l)) *
            F' (fun l => U (i.insertNth (α := fun _ => ℕ) (v (Fin.last 40))
              (Fin.init (Fin.init v)) l))
          else 0)) := by
  classical
  intro T39 T40 w y e z z'
  let Ret := Fintype.piFinset (fun _ : Fin 39 => Q)
  let tw := fun r : Fin 39 → ℕ => ∏ j, (Nat.totient (r j) : ℝ)⁻¹
  let D := fun r : Fin 39 → ℕ => ∏ j, r j
  let A := fun (K : (Fin 39 → E) → ℝ) (r : Fin 39 → ℕ) =>
    if Squarefree (D r) then K (fun j => U (r j)) else 0
  let Z := fun (K : (Fin 40 → E) → ℝ) (r : Fin 39 → ℕ) (s : ℕ) =>
    K (fun l => U (i.insertNth (α := fun _ => ℕ) s r l))
  let S := fun (K : (Fin 40 → E) → ℝ) (r : Fin 39 → ℕ) =>
    ∑ s ∈ Q, (s.totient : ℝ)⁻¹ * (if Squarefree (s * D r) then Z K r s else 0)
  have Wv (K) (r : Fin 39 → ℕ) : w K r =
      if r ∈ Ret then A K r / B ^ 39 else 0 := by
    dsimp [w, T39, A, D]
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_filter, Fintype.mem_piFinset]
    have ret (r : Fin 39 → ℕ) : (r ∈ Ret) ↔ ∀ j, r j ∈ Q := Fintype.mem_piFinset
    by_cases hr : r ∈ Ret
    · have h : ∀ j, r j ∈ Q := ret r |>.mp hr
      by_cases hsq : Squarefree (∏ j : Fin 39, r j) <;>
        simp [hr, h, hsq]
    · have h : ¬ ∀ j, r j ∈ Q := by simpa only [ret] using hr
      simp [hr, h]
  have Ev (K) (r : Fin 39 → ℕ) : e (y K) r =
      if r ∈ Ret then S K r / B ^ 40 else 0 := by
    rw [canonical_erased_profile_sum i Q (fun t => K (fun j => U (t j))/B ^ 40) r]
    have ret : (∀ j, r j ∈ Q) ↔ r ∈ Ret := Fintype.mem_piFinset.symm
    by_cases hr : r ∈ Ret
    · rw [ite_eq_left hr]
      simp_rw [ret, hr, and_true, S, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s hs
      by_cases ht : Squarefree (s * D r)
      · simp [ht, D, Z]
        ring
      · simp [ht, D]
    · rw [ite_eq_right hr]
      simp_rw [ret, hr, and_false, ite_false, Finset.sum_const_zero]
  have Zv (K KK) (r : Fin 39 → ℕ) : (w K + e (y KK)) r =
      if r ∈ Ret then A K r / B ^ 39 + S KK r / B ^ 40 else 0 := by
    rw [Finsupp.add_apply, Wv, Ev]
    by_cases hr : r ∈ Ret <;> simp [hr]
  have zs (K KK) : (w K + e (y KK)).support ⊆ Ret := by
    intro r hr
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hr) (by rw [Zv, ite_eq_right hn])
  let expr0 := (∑ r ∈ Ret, tw r *
      (if Squarefree (D r) then G (fun j => U (r j))*G' (fun j => U (r j)) else 0))
  let expr1 := (∑ r ∈ Ret, tw r * A G r * S F' r)
  let expr2 := (∑ r ∈ Ret, tw r * A G' r * S F r)
  let expr3 := (∑ r ∈ Ret, tw r * S F r * S F' r)
  have ind1 := harmonic_sum_snoc_insertNth Q i U G F'
  have ind2 := harmonic_sum_snoc_insertNth Q i U G' F
  have ind3 := harmonic_sum_snoc_snoc_insertNth Q i U F F'
  rw [ind1, ind2, ind3]
  dsimp only [z, z']
  change B ^ 39 * _ = (B ^ 39)⁻¹ * expr0 + (B ^ 40)⁻¹ * expr1 +
    (B ^ 40)⁻¹ * expr2 + (B ^ 41)⁻¹ * expr3
  dsimp only [expr0, expr1, expr2, expr3]
  rw [sum_four_linear_terms]
  rw [Finsupp.sum_of_support_subset _ (zs G F) _ (by simp)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Zv, ite_eq_left hr]
  have hpow : B ^ 39 ≠ 0 := pow_ne_zero _ hB
  dsimp only [tw, D]
  simp only [A]
  have htinv : (∏ j, (Nat.totient (r j) : ℝ)⁻¹) = (∏ j, (Nat.totient (r j) : ℝ))⁻¹ := by
    rw [Finset.prod_inv_distrib]
  rw [htinv]
  rw [div_eq_mul_inv, show B ^ 40 = B ^ 39 * B by ring, show B ^ 41 = B ^ 39 * B ^ 2 by ring]
  simp only [mul_inv_rev]
  by_cases hh : Squarefree (∏ j : Fin 39, r j)
  · simp only [D, hh, ite_eq_left]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    simp only [mul_inv_rev]
    field_simp [hpow, hB] ; ring
  · simp only [D, hh, ite_false, zero_div, zero_add, mul_zero, zero_mul, add_zero]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [hpow, hB]

theorem measurePreserving_insertNth {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Measure E) [SigmaFinite μ] (i : Fin (n + 1)) :
    MeasurePreserving (fun p : (Fin n → E) × E => i.insertNth p.2 p.1)
      ((Measure.pi (fun _ : Fin n => μ)).prod μ) (Measure.pi (fun _ : Fin (n + 1) => μ)) := by
  convert ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i).symm).comp
    (Measure.measurePreserving_swap (μ := Measure.pi (fun _ : Fin n => μ)) (ν := μ)) using 1
  ext p j
  rfl

theorem measurePreserving_init_last {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Measure E) [SigmaFinite μ] :
    MeasurePreserving (fun v : Fin (n + 1) → E => (Fin.init v, v (Fin.last n)))
      (Measure.pi (fun _ : Fin (n + 1) => μ)) ((Measure.pi (fun _ : Fin n => μ)).prod μ) := by
  convert (Measure.measurePreserving_swap (μ := μ) (ν := Measure.pi (fun _ : Fin n => μ))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)) using 1
  ext v
  · simp [MeasurableEquiv.piFinSuccAbove,
      Fin.insertNthEquiv, Fin.init]
  · rfl

theorem exists_shared_prime_of_not_squarefree_overlapping_products {n : ℕ}
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (v : Fin (n + 1 + 1) → ℕ) (hv : ∀ j : Fin (n + 1 + 1), v j ∈ (∏ p ∈ S, p).divisors)
    (hbad : ¬ (Squarefree (∏ j : Fin (n + 1), v j.castSucc) ∧
          Squarefree ((∏ j : Fin n, v j.castSucc.castSucc) * v (Fin.last (n + 1))))) :
      ∃ j k, j ≠ k ∧ ∃ p ∈ S, p ∣ v j ∧ p ∣ v k := by
  classical
  rcases not_and_or.mp hbad with h | h
  · obtain ⟨j, k, hne, p, hp, hj, hk⟩ :=
      exists_shared_prime_of_not_squarefree_prod S hS
        (fun j : Fin (n + 1) => v j.castSucc) (fun j => hv _) h
    exact ⟨j.castSucc, k.castSucc, Fin.castSucc_inj.ne.mpr hne, p, hp, hj, hk⟩
  · let e : Fin (n + 1) → Fin (n + 1 + 1) := (Fin.castSucc (Fin.last n)).succAbove
    have heq (j : Fin (n + 1)) : v (e j) = Fin.snoc (α := fun _ => ℕ)
        (fun b : Fin n => v b.castSucc.castSucc) (v (Fin.last (n + 1))) j := by
      cases j using Fin.lastCases with
      | last =>
        change v ((Fin.last n).castSucc.succAbove (Fin.last n)) = _
        rw [Fin.succAbove_castSucc_self, Fin.snoc_last]
        rfl
      | cast j =>
        simp only [Fin.snoc_castSucc]
        change v ((Fin.last n).castSucc.succAbove j.castSucc) = v j.castSucc.castSucc
        rw [Fin.succAbove_castSucc_of_lt (Fin.last n) j.castSucc (Fin.castSucc_lt_last j)]
    obtain ⟨j, k, hjk, p, hp, hj, hk⟩ := exists_shared_prime_of_not_squarefree_prod S hS
      (Fin.snoc (α := fun _ => ℕ) (fun b : Fin n => v b.castSucc.castSucc) (v (Fin.last (n + 1))))
      (fun j => by rw [← heq]; exact hv _)
      (by simpa only [Fin.prod_snoc] using h)
    exact ⟨e j, e k, Fin.succAbove_right_injective.ne hjk, p, hp,
      by rwa [← heq] at hj, by rwa [← heq] at hk⟩

theorem integrable_of_measurable_of_bounded_range {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (f : E → ℝ) (hf : Measurable f)
    (hb : Bornology.IsBounded (Set.range f)) : Integrable f μ := by
  obtain ⟨C, _, hC⟩ := hb.exists_pos_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall
    (fun t => hC _ ⟨t, rfl⟩))

theorem isBounded_range_mul_comp {D A A' : Type*} {f : A → ℝ} {g : A' → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (hg : Bornology.IsBounded (Set.range g))
    (u : D → A) (v : D → A') :
    Bornology.IsBounded (Set.range (fun x => f (u x) * g (v x))) := by
  apply (isBounded_mul hf hg).subset
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨u x, rfl⟩, _, ⟨v x, rfl⟩, rfl⟩

theorem integral_product_of_sums_with_marginals {Y E : Type*} [MeasurableSpace Y]
    [MeasurableSpace E]
    (η : Measure Y) (ν : Measure E) [SFinite η] [SFinite ν]
    (g g' : Y → ℝ) (f f' : Y × E → ℝ)
    (ig : Integrable (fun y => g y * g' y) η)
    (ih : Integrable (fun p : Y × E => g p.1 * f' p) (η.prod ν))
    (ih' : Integrable (fun p : Y × E => f p * g' p.1) (η.prod ν))
    (ihh : Integrable (fun p : (Y × E) × E => f p.1 * f' (p.1.1,p.2))
      ((η.prod ν).prod ν)) :
    (∫ y, (g y + ∫ t, f (y,t) ∂ν) * (g' y + ∫ t, f' (y,t) ∂ν) ∂η) =
      (∫ y, g y * g' y ∂η) +
        (∫ p : Y × E, g p.1 * f' p ∂η.prod ν) +
        (∫ p : Y × E, f p * g' p.1 ∂η.prod ν) +
        ∫ p : (Y × E) × E, f p.1 * f' (p.1.1,p.2) ∂(η.prod ν).prod ν := by
  have eqgp : (∫ p : Y × E, g p.1 * f' p ∂η.prod ν) =
      (∫ r, g r * (∫ t, f' (r, t) ∂ν) ∂η) := by
    rw [integral_prod _ ih]
    simp only [integral_const_mul]
  have eqpg : (∫ p : Y × E, f p * g' p.1 ∂η.prod ν) =
      (∫ r, (∫ t, f (r, t) ∂ν) * g' r ∂η) := by
    rw [integral_prod _ ih']
    simp only [integral_mul_const]
  have aux (p : Y × E) : (∫ t, f p * f' (p.1,t) ∂ν) = f p * (∫ t, f' (p.1,t) ∂ν) :=
    integral_const_mul _ _
  have ep : Integrable (fun p : Y × E => f p * (∫ t, f' (p.1,t) ∂ν)) (η.prod ν) := by
    convert ihh.integral_prod_left using 1
    exact (funext aux).symm
  have eqpp : (∫ p : (Y × E) × E, f p.1 * f' (p.1.1,p.2) ∂(η.prod ν).prod ν) =
      ∫ r, (∫ s, f (r, s) ∂ν) * (∫ t, f' (r, t) ∂ν) ∂η := by
    rw [integral_prod _ ihh, integral_congr_ae (.of_forall aux), integral_prod _ ep]
    simp only [integral_mul_const]
  have ieqgp := ih.integral_prod_left
  have ieqpg := ih'.integral_prod_left
  simp only [integral_const_mul] at ieqgp
  simp only [integral_mul_const] at ieqpg
  have ieqpp := ep.integral_prod_left
  simp only [integral_mul_const] at ieqpp
  rw [eqgp, eqpg, eqpp]
  calc
    _ = (∫ y, (g y * g' y + g y * (∫ t, f' (y, t) ∂ν)) +
        ((∫ t, f (y, t) ∂ν) * g' y + (∫ s, f (y, s) ∂ν) * (∫ t, f' (y, t) ∂ν)) ∂η) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by ring)
    _ = _ := by
      simpa only [Pi.add_apply, integral_add ig ieqgp, integral_add ieqpg ieqpp,
        (add_assoc)] using integral_add (ig.add ieqgp) (ieqpg.add ieqpp)

theorem insertNth_comp {α β : Type*} {n : ℕ} (i : Fin (n + 1))
    (U : α → β) (x : α) (f : Fin n → α) :
    i.insertNth (α := fun _ => β) (U x) (fun j => U (f j)) =
      (fun j => U (i.insertNth (α := fun _ => α) x f j)) := by
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [Fin.insertNth_apply_same]
  · ext j
    simp [Fin.removeNth]

theorem integral_pi_product_of_sums_with_marginals {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] (i : Fin 40)
    (G G' : (Fin 39 → E) → ℝ) (F F' : (Fin 40 → E) → ℝ)
    (hG : Measurable G) (hG' : Measurable G') (hF : Measurable F) (hF' : Measurable F')
    (hbG : Bornology.IsBounded (Set.range G)) (hbG' : Bornology.IsBounded (Set.range G'))
    (hbF : Bornology.IsBounded (Set.range F)) (hbF' : Bornology.IsBounded (Set.range F')) :
    (∫ y, (G y + ∫ t, F (i.insertNth t y) ∂ν) *
      (G' y + ∫ t, F' (i.insertNth t y) ∂ν) ∂Measure.pi (fun _ : Fin 39 => ν)) =
        (∫ y, G y * G' y ∂Measure.pi (fun _ : Fin 39 => ν)) +
        (∫ v, G (Fin.init v) * F' (i.insertNth (v (Fin.last 39)) (Fin.init v))
          ∂Measure.pi (fun _ : Fin 40 => ν)) +
        (∫ v, G' (Fin.init v) * F (i.insertNth (v (Fin.last 39)) (Fin.init v))
          ∂Measure.pi (fun _ : Fin 40 => ν)) +
        (∫ v, F (i.insertNth (v (Fin.last 39).castSucc) (Fin.init (Fin.init v))) *
             F' (i.insertNth (v (Fin.last 40)) (Fin.init (Fin.init v)))
          ∂Measure.pi (fun _ : Fin 41 => ν)) := by
  let Y := Fin 39 → E
  let η := Measure.pi (fun _ : Fin 39 => ν)
  let J : Y × E → (Fin 40 → E) := fun p => i.insertNth p.2 p.1
  have jp : MeasurePreserving J ((Measure.pi (fun _ : Fin 39 => ν)).prod ν)
       (Measure.pi (fun _ : Fin 40 => ν)) := measurePreserving_insertNth ν i
  have dp : MeasurePreserving (fun r : Fin 40 → E => (Fin.init r, r (Fin.last 39)))
      (Measure.pi (fun _ : Fin 40 => ν)) (η.prod ν) := measurePreserving_init_last ν
  have d2p : MeasurePreserving
      (fun r : Fin 41 → E => ((Fin.init (Fin.init r), r (Fin.last 39).castSucc), r (Fin.last 40)))
      (Measure.pi (fun _ : Fin 41 => ν)) ((η.prod ν).prod ν) := by
    convert ((measurePreserving_init_last (n := 39) ν).prod (MeasurePreserving.id ν)).comp
      (measurePreserving_init_last (n := 40) ν) using 1
    rfl
  have jm : Measurable J := jp.measurable
  have dm : Measurable (fun r : Fin 40 → E => (Fin.init r, r (Fin.last 39))) := dp.measurable
  have d2m : Measurable (fun r : Fin 41 → E => ((Fin.init (Fin.init r),
      r (Fin.last 39).castSucc), r (Fin.last 40))) := d2p.measurable
  let gp : Y × E → ℝ := fun p => G p.1 * F' (J p)
  let pg : Y × E → ℝ := fun p => G' p.1 * F (J p)
  let pp : (Y × E) × E → ℝ := fun p => F (J p.1) * F' (J (p.1.1,p.2))
  have mp : Measurable pp := (hF.comp (jm.comp measurable_fst)).mul
    (hF'.comp (jm.comp (by fun_prop)))
  have bpm := isBounded_range_mul_comp hbF hbF' (J ∘ Prod.fst) (fun p => J (p.1.1,p.2))
  have mi : Integrable gp (η.prod ν) := integrable_of_measurable_of_bounded_range _ _
    ((hG.comp measurable_fst).mul (hF'.comp jm)) (isBounded_range_mul_comp hbG hbF' Prod.fst J)
  have mi' : Integrable (fun p : Y × E => F (J p) * G' p.1) (η.prod ν) :=
    integrable_of_measurable_of_bounded_range _ _
      ((hF.comp jm).mul (hG'.comp measurable_fst)) (isBounded_range_mul_comp hbF hbG' J Prod.fst)
  have md : Integrable pp ((η.prod ν).prod ν) :=
    integrable_of_measurable_of_bounded_range _ _ mp bpm
  have c := integral_product_of_sums_with_marginals η ν G G' (F ∘ J) (F' ∘ J)
    (integrable_of_measurable_of_bounded_range _ _ (hG.mul hG')
      (isBounded_range_mul_comp hbG hbG' id id)) mi mi' md
  have cg : (∫ p, gp p ∂η.prod ν) =
       (∫ r, gp (Fin.init r, r (Fin.last 39)) ∂Measure.pi (fun _ : Fin 40 => ν)) := by
    rw [← dp.map_eq]
    exact integral_map_of_stronglyMeasurable dm (show StronglyMeasurable gp from
      ((hG.comp measurable_fst).mul (hF'.comp jm)).stronglyMeasurable)
  have cg' : (∫ p, pg p ∂η.prod ν) =
       (∫ r, pg (Fin.init r, r (Fin.last 39)) ∂Measure.pi (fun _ : Fin 40 => ν)) := by
    rw [← dp.map_eq]
    exact integral_map_of_stronglyMeasurable dm (show StronglyMeasurable pg from
      ((hG'.comp measurable_fst).mul (hF.comp jm)).stronglyMeasurable)
  have cq : (∫ p, pp p ∂(η.prod ν).prod ν) =
       (∫ r, pp ((Fin.init (Fin.init r), r (Fin.last 39).castSucc), r (Fin.last 40))
        ∂Measure.pi (fun _ : Fin 41 => ν)) := by
    rw [← d2p.map_eq]
    exact integral_map_of_stronglyMeasurable d2m mp.stronglyMeasurable
  have flip : (∫ p : Y × E, F (J p) * G' p.1 ∂η.prod ν) = ∫ p, pg p ∂η.prod ν :=
    integral_congr_ae (.of_forall fun p => mul_comm (F (J p)) (G' p.1))
  change (∫ y, (G y + ∫ t, F (i.insertNth t y) ∂ν) *
      (G' y + ∫ t, F' (i.insertNth t y) ∂ν) ∂η) = (∫ y, G y * G' y ∂η) +
      (∫ p, gp p ∂η.prod ν) + (∫ p, (fun u => F (J u) * G' u.1) p ∂η.prod ν) +
      (∫ p, pp p ∂(η.prod ν).prod ν) at c
  rw [flip, cg, cg', cq] at c
  exact c

theorem tendsto_mixed_harmonic_sum {m : ℕ} (Hs : Finset ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (i : Fin 40) (κ : ℝ) (hκ : 0 < κ) (a : Fin (m + 2) → ℝ) (ha : StrictMono a)
    (ha0 : a 0 = 0) (haLast : a (Fin.last (m + 1)) = κ) (G : (Fin 39 → Fin (m + 1) → ℝ) → ℝ)
    (F : (Fin 40 → Fin (m + 1) → ℝ) → ℝ) (hG : Measurable G) (hF : Measurable F)
    (hbG : Bornology.IsBounded (Set.range G)) (hbF : Bornology.IsBounded (Set.range F)) :
    let ν : Measure (Fin (m + 1) → ℝ) := ENNReal.ofReal
        (Real.exp Real.eulerMascheroniConstant * κ) •
          Measure.map (fragmentBandMasses a) (fragmentLaw κ)
    (∀ᵐ X ∂Measure.pi (fun _ : Fin 39 => ν), ContinuousAt G X) →
    (∀ᵐ X ∂Measure.pi (fun _ : Fin 40 => ν), ContinuousAt F X) →
    let W := presievingModulus Hs
    let R := fun x : ℝ => x ^ ρ
    let B := fun x : ℝ => fragmentNormalization (W x) (R x)
    let Q := fun x : ℝ => (∏ p ∈ fragmentPrimes (W x) (R x) κ, p).divisors
    let U := fun x : ℝ => fun s : ℕ =>
      fragmentBandMasses a (primeLogConfiguration (R x) s)
    Tendsto (fun x : ℝ => ((B x) ^ 40)⁻¹ * (∑ t ∈ Fintype.piFinset (fun _ : Fin 40 => Q x),
        (∏ j, (Nat.totient (t j) : ℝ)⁻¹) *
          (if Squarefree (∏ j, t j) then
            G (fun j => U x (t j.castSucc)) *
            F (fun l => U x (i.insertNth (α := fun _ => ℕ) (t (Fin.last 39))
              (Fin.init t) l)) else 0))) atTop
      (𝓝 (∫ v, G (Fin.init v) * F (i.insertNth (v (Fin.last 39)) (Fin.init v))
          ∂Measure.pi (fun _ : Fin 40 => ν))) := by
  intro ν cG cF W R B Q U
  let E := Fin (m + 1) → ℝ
  let Y := Fin 39 → E
  let : IsProbabilityMeasure (fragmentLaw κ) :=
    fragmentLaw_isProbabilityMeasure κ
  let : IsFiniteMeasure ν := by
    dsimp [ν]
    exact (Measure.map (fragmentBandMasses a)
      (fragmentLaw κ)).smul_finite (by simp)
  let η := Measure.pi (fun _ : Fin 39 => ν)
  let η' := Measure.pi (fun _ : Fin 40 => ν)
  let J : Y × E → (Fin 40 → E) := fun p => i.insertNth p.2 p.1
  have jmeas : Measurable J := by dsimp [J]; fun_prop
  have jc : Continuous J := by dsimp [J]; fun_prop
  have jp : MeasurePreserving J (η.prod ν) η' := measurePreserving_insertNth ν i
  let d : (Fin 40 → E) → Y × E := fun r => (Fin.init r, r (Fin.last 39))
  have dmeas : Measurable d := by dsimp [d]; fun_prop
  have dc : Continuous d := by dsimp [d]; fun_prop
  have dp : MeasurePreserving d η' (η.prod ν) := measurePreserving_init_last ν
  let g : Y × E → ℝ := fun p => G p.1 * F (J p)
  have gm : Measurable g := (hG.comp measurable_fst).mul (hF.comp jmeas)
  have gb : Bornology.IsBounded (Set.range g) := isBounded_range_mul_comp hbG hbF Prod.fst J
  have gc : ∀ᵐ p ∂η.prod ν, ContinuousAt g p := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := η) (ν := ν)).tendsto_ae.eventually cG,
      jp.quasiMeasurePreserving.tendsto_ae.eventually cF] with p hp hq
    exact (hp.comp continuous_fst.continuousAt).mul (hq.comp jc.continuousAt)
  have gcD : ∀ᵐ r ∂η', ContinuousAt (g ∘ d) r := by
    filter_upwards [dp.quasiMeasurePreserving.tendsto_ae.eventually gc] with t ht
    exact ht.comp dc.continuousAt
  have bcom : Bornology.IsBounded (Set.range (g ∘ d)) :=
    gb.subset (Set.range_comp_subset_range d g)
  have hid (x : ℝ) (r : Fin 40 → ℕ) : ((g ∘ d) (fun j => U x (r j))) =
        (G (fun j => U x (r j.castSucc)) *
          F (fun l => U x (i.insertNth (α := fun _ => ℕ) (r (Fin.last 39)) (Fin.init r) l))) := by
    dsimp only [g, d, J, Function.comp_apply]
    simp only [Fin.init_def, insertNth_comp]
  have h := tendsto_restricted_harmonic_pi_sum (n := 40) Hs ρ κ a hρ hκ ha ha0 haLast
    (fun r : Fin 40 → ℕ => Squarefree (∏ j, r j)) (fun S hS r hr h =>
      exists_shared_prime_of_not_squarefree_prod S hS r hr h)
    (g ∘ d) (gm.comp dmeas) bcom gcD
  apply h.congr'
  exact Filter.Eventually.of_forall (fun x => by
    change ((B x) ^ 40)⁻¹ *
      (∑ t ∈ Fintype.piFinset (fun _ : Fin 40 => Q x), (∏ j, (Nat.totient (t j) : ℝ)⁻¹) *
        (if Squarefree (∏ j, t j) then (g ∘ d) (fun j => U x (t j)) else 0)) = _
    simp only [hid x])

theorem measurable_bounded_ae_continuous_insertNth_product {m n : ℕ}
    (ν : Measure (Fin (m + 1) → ℝ)) [IsFiniteMeasure ν] (i : Fin (n + 1))
    (F F' : (Fin (n + 1) → Fin (m + 1) → ℝ) → ℝ)
    (hF : Measurable F) (hF' : Measurable F')
    (hbF : Bornology.IsBounded (Set.range F)) (hbF' : Bornology.IsBounded (Set.range F'))
    (cF : ∀ᵐ X ∂Measure.pi (fun _ : Fin (n + 1) => ν), ContinuousAt F X)
    (cF' : ∀ᵐ X ∂Measure.pi (fun _ : Fin (n + 1) => ν), ContinuousAt F' X) :
    let g := fun v => F (i.insertNth (v (Fin.last n).castSucc) (Fin.init (Fin.init v))) *
              F' (i.insertNth (v (Fin.last (n + 1))) (Fin.init (Fin.init v)))
    Measurable g ∧ Bornology.IsBounded (Set.range g) ∧
      ∀ᵐ v ∂Measure.pi (fun _ : Fin (n + 1 + 1) => ν), ContinuousAt g v := by
  intro g
  let E := Fin (m + 1) → ℝ
  let Y := Fin n → E
  let η := Measure.pi (fun _ : Fin (n + 1) => ν)
  let η0 := Measure.pi (fun _ : Fin n => ν)
  let J : Y × E → (Fin (n + 1) → E) := fun p => i.insertNth p.2 p.1
  have jmeas : Measurable J := by dsimp [J]; fun_prop
  have jc : Continuous J := by dsimp [J]; fun_prop
  have jp : MeasurePreserving J ((Measure.pi (fun _ : Fin n => ν)).prod ν) η :=
    measurePreserving_insertNth ν i
  let d2 : (Fin (n + 1 + 1) → E) → (Y × E) × E := fun x =>
     ((Fin.init (Fin.init x), x (Fin.last n).castSucc), x (Fin.last (n + 1)))
  have d2m : Measurable d2 := by dsimp [d2]; fun_prop
  have d2c : Continuous d2 := by dsimp [d2]; fun_prop
  have d2p : MeasurePreserving d2 (Measure.pi (fun _ : Fin (n + 1 + 1) => ν))
      ((η0.prod ν).prod ν) := by
    convert ((measurePreserving_init_last (n := n) ν).prod (MeasurePreserving.id ν)).comp
      (measurePreserving_init_last (n := (n + 1)) ν) using 1
    rfl
  let sk : (Y × E) × E → Y × E := fun q => (q.1.1, q.2)
  have skC : Continuous sk := by dsimp [sk]; fun_prop
  have skM : Measurable sk := by dsimp [sk]; fun_prop
  have skp : MeasureTheory.QuasiMeasurePreserving sk ((η0.prod ν).prod ν) (η0.prod ν) := by
    convert (MeasureTheory.QuasiMeasurePreserving.prodMap
        (Measure.quasiMeasurePreserving_fst (μ := η0) (ν := ν))
        (MeasureTheory.QuasiMeasurePreserving.id ν)) using 1
    rfl
  let pp : (Y × E) × E → ℝ := fun q => F (J q.1) * F' (J (sk q))
  have ppm : Measurable pp := (hF.comp (jmeas.comp measurable_fst)).mul
    (hF'.comp (jmeas.comp skM))
  have ppb := isBounded_range_mul_comp hbF hbF' (J ∘ Prod.fst) (J ∘ sk)
  have mc : ∀ᵐ p ∂η0.prod ν, ContinuousAt (F ∘ J) p := by
    filter_upwards [jp.quasiMeasurePreserving.tendsto_ae.eventually cF] with p hp
    exact hp.comp jc.continuousAt
  have mc' : ∀ᵐ p ∂η0.prod ν, ContinuousAt (F' ∘ J) p := by
    filter_upwards [jp.quasiMeasurePreserving.tendsto_ae.eventually cF'] with p hp
    exact hp.comp jc.continuousAt
  have cpP : ∀ᵐ r ∂((η0.prod ν).prod ν), ContinuousAt pp r := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := η0.prod ν) (ν :=
      ν)).tendsto_ae.eventually mc,
      skp.tendsto_ae.eventually mc'] with p hp hq
    exact (hp.comp continuous_fst.continuousAt).mul (hq.comp skC.continuousAt)
  have hppD : ∀ᵐ r ∂Measure.pi (fun _ : Fin (n + 1 + 1) => ν), ContinuousAt (pp ∘ d2) r := by
    filter_upwards [d2p.quasiMeasurePreserving.tendsto_ae.eventually cpP] with t ht
    exact ht.comp d2c.continuousAt
  have bcom : Bornology.IsBounded (Set.range (pp ∘ d2)) :=
    ppb.subset (Set.range_comp_subset_range d2 pp)
  change Measurable (pp ∘ d2) ∧ Bornology.IsBounded (Set.range (pp ∘ d2)) ∧
    ∀ᵐ r ∂Measure.pi (fun _ : Fin (n + 1 + 1) => ν), ContinuousAt (pp ∘ d2) r
  exact ⟨ppm.comp d2m, bcom, hppD⟩

theorem sum_insertNth_product_map_eq {E : Type*} {n : ℕ} (i : Fin (n + 1))
    (F F' : (Fin (n + 1) → E) → ℝ)
    (V : ℕ → E) (Q : Finset ℕ) :
    (∑ r ∈ Fintype.piFinset (fun _ : Fin (n + 1 + 1) => Q), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
      (if Squarefree (∏ j : Fin (n + 1), r j.castSucc) ∧
          Squarefree ((∏ j : Fin n, r j.castSucc.castSucc) * r (Fin.last (n + 1))) then
        (F (fun l => V (i.insertNth (α := fun _ => ℕ) (r (Fin.last n).castSucc)
                (Fin.init (Fin.init r)) l)) *
            F' (fun l => V (i.insertNth (α := fun _ => ℕ) (r (Fin.last (n + 1)))
                (Fin.init (Fin.init r)) l))) else 0)) =
    (∑ r ∈ Fintype.piFinset (fun _ : Fin (n + 1 + 1) => Q), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
      (if Squarefree (∏ j : Fin (n + 1), r j.castSucc) ∧
          Squarefree ((∏ j : Fin n, r j.castSucc.castSucc) * r (Fin.last (n + 1))) then
        (F (i.insertNth (V (r (Fin.last n).castSucc)) (Fin.init (Fin.init (fun j => V (r j))))) *
            F' (i.insertNth (V (r (Fin.last (n + 1)))) (Fin.init (Fin.init (fun j => V (r j))))))
        else 0)) := by
  simp only [Fin.init_def, insertNth_comp]

theorem tendsto_double_marginal_harmonic_sum {m n : ℕ} (Hs : Finset ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (i : Fin (n + 1)) (κ : ℝ) (hκ : 0 < κ) (a : Fin (m + 2) → ℝ) (ha : StrictMono a)
    (ha0 : a 0 = 0) (haLast : a (Fin.last (m + 1)) = κ)
    (F F' : (Fin (n + 1) → Fin (m + 1) → ℝ) → ℝ) (hF : Measurable F) (hF' : Measurable F')
    (hbF : Bornology.IsBounded (Set.range F)) (hbF' : Bornology.IsBounded (Set.range F')) :
    let ν : Measure (Fin (m + 1) → ℝ) := ENNReal.ofReal
        (Real.exp Real.eulerMascheroniConstant * κ) •
          Measure.map (fragmentBandMasses a) (fragmentLaw κ)
    (∀ᵐ X ∂Measure.pi (fun _ : Fin (n + 1) => ν), ContinuousAt F X) →
    (∀ᵐ X ∂Measure.pi (fun _ : Fin (n + 1) => ν), ContinuousAt F' X) →
    let W := presievingModulus Hs
    let R := fun x : ℝ => x ^ ρ
    let B := fun x : ℝ => fragmentNormalization (W x) (R x)
    let Q := fun x : ℝ => (∏ p ∈ fragmentPrimes (W x) (R x) κ, p).divisors
    let U := fun x : ℝ => fun s : ℕ =>
      fragmentBandMasses a (primeLogConfiguration (R x) s)
    Tendsto (fun x : ℝ => ((B x) ^ (n + 1 + 1))⁻¹ *
      (∑ v ∈ Fintype.piFinset (fun _ : Fin (n + 1 + 1) => Q x),
        (∏ j, (Nat.totient (v j) : ℝ)⁻¹) *
          (if Squarefree (∏ j : Fin (n + 1), v j.castSucc) ∧
              Squarefree ((∏ j : Fin n, v j.castSucc.castSucc) * v (Fin.last (n + 1))) then
            F (fun l => U x (i.insertNth (α := fun _ => ℕ) (v (Fin.last n).castSucc)
                (Fin.init (Fin.init v)) l)) *
            F' (fun l => U x (i.insertNth (α := fun _ => ℕ) (v (Fin.last (n + 1)))
              (Fin.init (Fin.init v)) l)) else 0))) atTop
        (𝓝 (∫ v, F (i.insertNth (v (Fin.last n).castSucc) (Fin.init (Fin.init v))) *
             F' (i.insertNth (v (Fin.last (n + 1))) (Fin.init (Fin.init v)))
          ∂Measure.pi (fun _ : Fin (n + 1 + 1) => ν))) := by
  intro ν cF cF' W R B Q U
  let : IsProbabilityMeasure (fragmentLaw κ) :=
    fragmentLaw_isProbabilityMeasure κ
  let : IsFiniteMeasure ν := by
    dsimp [ν]
    exact (Measure.map (fragmentBandMasses a)
      (fragmentLaw κ)).smul_finite (by simp)
  let g := fun v : Fin (n + 1 + 1) → Fin (m + 1) → ℝ =>
    F (i.insertNth (v (Fin.last n).castSucc) (Fin.init (Fin.init v))) *
             F' (i.insertNth (v (Fin.last (n + 1))) (Fin.init (Fin.init v)))
  obtain ⟨pm, pb, pcont⟩ := measurable_bounded_ae_continuous_insertNth_product ν i F F' hF hF'
    hbF hbF' cF cF'
  have h := tendsto_restricted_harmonic_pi_sum (n := n + 1 + 1) Hs ρ κ a hρ hκ ha ha0 haLast
    (fun v : Fin (n + 1 + 1) → ℕ => Squarefree (∏ j : Fin (n + 1), v j.castSucc) ∧
      Squarefree ((∏ j : Fin n, v j.castSucc.castSucc) * v (Fin.last (n + 1))))
    exists_shared_prime_of_not_squarefree_overlapping_products
    g pm pb pcont
  refine h.congr' ?_
  exact Filter.Eventually.of_forall (fun x => by
    change (((B x) ^ (n + 1 + 1))⁻¹ * _) = (((B x) ^ (n + 1 + 1))⁻¹ * _)
    congr 1
    exact (sum_insertNth_product_map_eq i F F' (U x) (Q x)).symm)

theorem tendsto_polarized_harmonic_sum
    {m : ℕ} (Hs : Finset ℕ) (ρ : ℝ) (hρ : 0 < ρ) (i : Fin 40) (κ : ℝ) (hκ : 0 < κ)
    (a : Fin (m + 2) → ℝ) (ha : StrictMono a)
    (ha0 : a 0 = 0) (haLast : a (Fin.last (m + 1)) = κ)
    (G G' : (Fin 39 → Fin (m + 1) → ℝ) → ℝ)
    (F F' : (Fin 40 → Fin (m + 1) → ℝ) → ℝ)
    (hG : Measurable G) (hG' : Measurable G')
    (hF : Measurable F) (hF' : Measurable F')
    (hbG : Bornology.IsBounded (Set.range G))
    (hbG' : Bornology.IsBounded (Set.range G'))
    (hbF : Bornology.IsBounded (Set.range F))
    (hbF' : Bornology.IsBounded (Set.range F')) :
    let ν : Measure (Fin (m + 1) → ℝ) := ENNReal.ofReal
        (Real.exp Real.eulerMascheroniConstant * κ) •
          Measure.map (fragmentBandMasses a) (fragmentLaw κ)
    (∀ᵐ X ∂Measure.pi (fun _ : Fin 39 => ν), ContinuousAt G X) →
    (∀ᵐ X ∂Measure.pi (fun _ : Fin 39 => ν), ContinuousAt G' X) →
    (∀ᵐ X ∂Measure.pi (fun _ : Fin 40 => ν), ContinuousAt F X) →
    (∀ᵐ X ∂Measure.pi (fun _ : Fin 40 => ν), ContinuousAt F' X) →
    let W := presievingModulus Hs
    let R := fun x : ℝ => x ^ ρ
    let B := fun x : ℝ => fragmentNormalization (W x) (R x)
    let Q := fun x : ℝ => (∏ p ∈ fragmentPrimes (W x) (R x) κ, p).divisors
    let U := fun x : ℝ => fun s : ℕ =>
      fragmentBandMasses a (primeLogConfiguration (R x) s)
    let HH := fun y => G y + ∫ t, F (i.insertNth t y) ∂ν
    let HH' := fun y => G' y + ∫ t, F' (i.insertNth t y) ∂ν
    Tendsto (fun x : ℝ =>
      ((B x) ^ 39)⁻¹ * (∑ t ∈ Fintype.piFinset (fun _ : Fin 39 => Q x),
        (∏ j, (Nat.totient (t j) : ℝ)⁻¹) *
          (if Squarefree (∏ j, t j) then
            G (fun j => U x (t j)) * G' (fun j => U x (t j)) else 0)) +
      ((B x) ^ 40)⁻¹ * (∑ t ∈ Fintype.piFinset (fun _ : Fin 40 => Q x),
        (∏ j, (Nat.totient (t j) : ℝ)⁻¹) *
          (if Squarefree (∏ j, t j) then
            G (fun j => U x (t j.castSucc)) *
            F' (fun l => U x (i.insertNth (α := fun _ => ℕ) (t (Fin.last 39))
              (Fin.init t) l)) else 0)) +
      ((B x) ^ 40)⁻¹ * (∑ t ∈ Fintype.piFinset (fun _ : Fin 40 => Q x),
        (∏ j, (Nat.totient (t j) : ℝ)⁻¹) *
          (if Squarefree (∏ j, t j) then
            G' (fun j => U x (t j.castSucc)) *
              F (fun l => U x (i.insertNth (α := fun _ => ℕ) (t (Fin.last 39))
                (Fin.init t) l)) else 0)) +
      ((B x) ^ 41)⁻¹ * (∑ v ∈ Fintype.piFinset (fun _ : Fin 41 => Q x),
        (∏ j, (Nat.totient (v j) : ℝ)⁻¹) *
          (if Squarefree (∏ j : Fin 40, v j.castSucc) ∧
              Squarefree ((∏ j : Fin 39, v j.castSucc.castSucc) * v (Fin.last 40)) then
            F (fun l => U x (i.insertNth (α := fun _ => ℕ) (v (Fin.last 39).castSucc)
                (Fin.init (Fin.init v)) l)) *
            F' (fun l => U x (i.insertNth (α := fun _ => ℕ) (v (Fin.last 40))
              (Fin.init (Fin.init v)) l)) else 0))) atTop
      (𝓝 (∫ y, HH y * HH' y ∂Measure.pi (fun _ : Fin 39 => ν))) := by
  classical
  intro ν cG cG' cF cF' W R B Q U HH HH'
  let : IsProbabilityMeasure (fragmentLaw κ) :=
    fragmentLaw_isProbabilityMeasure κ
  let : IsFiniteMeasure ν := by
    dsimp [ν]
    exact (Measure.map (fragmentBandMasses a)
      (fragmentLaw κ)).smul_finite (by simp)
  have cc : ∀ᵐ t ∂Measure.pi (fun _ : Fin 39 => ν), ContinuousAt (fun y => G y * G' y) t := by
    filter_upwards [cG, cG'] with t ht ht'
    exact ht.mul ht'
  have cb := isBounded_range_mul_comp hbG hbG' id id
  have h0 := tendsto_restricted_harmonic_pi_sum (n := 39) Hs ρ κ a hρ hκ ha ha0 haLast
    (fun r : Fin 39 → ℕ => Squarefree (∏ j, r j)) (fun S hS r hr h =>
      exists_shared_prime_of_not_squarefree_prod S hS r hr h)
    (fun y => G y * G' y) (hG.mul hG') cb cc
  have h1 := tendsto_mixed_harmonic_sum Hs ρ hρ i κ hκ a ha ha0 haLast G F' hG hF' hbG hbF' cG cF'
  have h2 := tendsto_mixed_harmonic_sum Hs ρ hρ i κ hκ a ha ha0 haLast G' F hG' hF hbG' hbF cG' cF
  have h3 := tendsto_double_marginal_harmonic_sum (n := 39) Hs ρ hρ i
    κ hκ a ha ha0 haLast F F' hF hF' hbF hbF' cF cF'
  have contr := integral_pi_product_of_sums_with_marginals ν i G G' F F'
    hG hG' hF hF' hbG hbG' hbF hbF'
  rw [contr]
  exact ((h0.add h1).add h2).add h3

open Classical in
theorem canonical_and_erased_polarized_harmonic_tendsto
    {𝓗 : Finset ℕ}
    {m : ℕ} (i : Fin 40) (κ : ℝ) (hκ : 0 < κ)
    (a : Fin (m + 2) → ℝ) (ha : StrictMono a)
    (ha0 : a 0 = 0) (haLast : a (Fin.last (m + 1)) = κ)
    (G G' : (Fin 39 → Fin (m + 1) → ℝ) → ℝ)
    (F F' : (Fin 40 → Fin (m + 1) → ℝ) → ℝ)
    (hG : Measurable G) (hG' : Measurable G')
    (hF : Measurable F) (hF' : Measurable F')
    (hbG : Bornology.IsBounded (Set.range G))
    (hbG' : Bornology.IsBounded (Set.range G'))
    (hbF : Bornology.IsBounded (Set.range F))
    (hbF' : Bornology.IsBounded (Set.range F')) :
    let ν : Measure (Fin (m + 1) → ℝ) :=
      ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
        Measure.map (fragmentBandMasses a)
          (fragmentLaw κ)
    (∀ᵐ X ∂Measure.pi (fun _ : Fin 39 => ν), ContinuousAt G X) →
    (∀ᵐ X ∂Measure.pi (fun _ : Fin 39 => ν), ContinuousAt G' X) →
    (∀ᵐ X ∂Measure.pi (fun _ : Fin 40 => ν), ContinuousAt F X) →
    (∀ᵐ X ∂Measure.pi (fun _ : Fin 40 => ν), ContinuousAt F' X) →
    let ρ : ℝ := 2624989 / 10000000
    let W : ℝ → ℕ := presievingModulus 𝓗
    let R : ℝ → ℝ := fun x => x ^ ρ
    let B : ℝ → ℝ := fun x => fragmentNormalization (W x) (R x)
    let q : ℝ → ℕ := fun x =>
      ∏ p ∈ fragmentPrimes (W x) (R x) κ, p
    let T39 : ℝ → Finset (Fin 39 → ℕ) := fun x =>
      (Fintype.piFinset (fun _ : Fin 39 => (q x).divisors)).filter
        (fun r => Squarefree (∏ j, r j))
    let T40 : ℝ → Finset (Fin 40 → ℕ) := fun x =>
      (Fintype.piFinset (fun _ : Fin 40 => (q x).divisors)).filter
        (fun r => Squarefree (∏ j, r j))
    let X : ℝ → ℕ → Fin (m + 1) → ℝ := fun x s =>
      fragmentBandMasses a
        (primeLogConfiguration (R x) s)
    let w : ((Fin 39 → Fin (m + 1) → ℝ) → ℝ) →
        ℝ → ((Fin 39 → ℕ) →₀ ℝ) := fun K x =>
      ∑ r ∈ T39 x, Finsupp.single r (K (fun j => X x (r j)) / B x ^ 39)
    let y : ((Fin 40 → Fin (m + 1) → ℝ) → ℝ) →
        ℝ → ((Fin 40 → ℕ) →₀ ℝ) := fun K x =>
      ∑ r ∈ T40 x, Finsupp.single r (K (fun j => X x (r j)) / B x ^ 40)
    let erase : ((Fin 40 → ℕ) →₀ ℝ) → ((Fin 39 → ℕ) →₀ ℝ) := fun v =>
      v.sum (fun r vr => Finsupp.single (fun j => r (i.succAbove j))
        (vr / ((r i).totient : ℝ)))
    let z : ℝ → ((Fin 39 → ℕ) →₀ ℝ) := fun x => w G x + erase (y F x)
    let z' : ℝ → ((Fin 39 → ℕ) →₀ ℝ) := fun x => w G' x + erase (y F' x)
    let H : (Fin 39 → Fin (m + 1) → ℝ) → ℝ := fun Y =>
      G Y + ∫ t : Fin (m + 1) → ℝ, F (i.insertNth t Y) ∂ν
    let H' : (Fin 39 → Fin (m + 1) → ℝ) → ℝ := fun Y =>
      G' Y + ∫ t : Fin (m + 1) → ℝ, F' (i.insertNth t Y) ∂ν
    Filter.Tendsto
      (fun x : ℝ => B x ^ 39 *
        (z x).sum (fun r zr => zr * z' x r / (∏ j, ((r j).totient : ℝ))))
      Filter.atTop
      (nhds (∫ Y : Fin 39 → Fin (m + 1) → ℝ, H Y * H' Y
        ∂Measure.pi (fun _ : Fin 39 => ν))) := by
  intro ν cG cG' cF cF' ρ W R B q Ta Tb X w y erase z z' H H'
  have hρ : 0 < ρ := by norm_num [ρ]
  have hlim := tendsto_polarized_harmonic_sum 𝓗 ρ hρ i κ hκ a ha ha0 haLast
      G G' F F' hG hG' hF hF' hbG hbG' hbF hbF' cG cG' cF cF'
  apply hlim.congr'
  filter_upwards [(tendsto_rpow_atTop hρ).eventually_gt_atTop 1] with x hx
  have hB : B x ≠ 0 := (fragmentNormalization_pos 𝓗 x (R x) hx).ne'
  exact (polarized_harmonic_sum_expansion i (q x).divisors (B x) hB (X x) G G' F F').symm

end

open Classical in
theorem selberg_divisor_root_abs_le_primeFactor_power
    {ι : Type*} [Fintype ι] (y : (ι → ℕ) →₀ ℝ)
    (D : Finset (ι → ℕ)) (v : ι → ℕ) (hv : ∀ i, v i ≠ 0)
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ d ∈ D,
      |selbergCoefficient y d| ≤
        K * ((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i : ℕ).totient : ℝ)) :
    |∑ d ∈ D, if ∀ i, d i ∣ v i then selbergCoefficient y d else 0| ≤
      K * ((2 : ℝ) ^ (∏ i, v i : ℕ).primeFactors.card) ^ (Fintype.card ι + 1) := by
  let N := ∏ i, v i
  let S := N.divisors.filter Squarefree
  let T := D.filter (fun d => (∀ i, d i ∣ v i) ∧ Squarefree (∏ i, d i))
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hv i)
  have hcardS : (S.card : ℝ) = (2 : ℝ) ^ N.primeFactors.card := by
    simpa [S, Nat.factors_eq] using
      (Nat.sum_divisors_filter_squarefree hN (f := fun _ => (1 : ℝ)))
  have htuple : T ⊆ Fintype.piFinset (fun _ : ι => S) := by
    intro d hd
    obtain ⟨_, hdiv, hsq⟩ := Finset.mem_filter.mp hd
    apply Fintype.mem_piFinset.mpr
    intro i
    have hdi : d i ∣ ∏ j, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr
        ⟨(hdiv i).trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i)), hN⟩,
        Squarefree.squarefree_of_dvd hdi hsq⟩
  have hcardT : (T.card : ℝ) ≤ (S.card : ℝ) ^ Fintype.card ι := by
    have hc := Finset.card_le_card htuple
    simpa using (Nat.cast_le.mpr hc : (T.card : ℝ) ≤ _)
  have hcoeff : ∀ d ∈ T, |selbergCoefficient y d| ≤ K * (S.card : ℝ) := by
    intro d hd
    obtain ⟨hdD, hdiv, hsq⟩ := Finset.mem_filter.mp hd
    have hprod : (∏ i, d i) ∣ N :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => hdiv i)
    have hsubset : (∏ i, d i : ℕ).divisors ⊆ S := by
      simpa only [S, Nat.divisors_filter_squarefree_of_squarefree hsq] using
        (Finset.filter_subset_filter Squarefree (Nat.divisors_subset_of_dvd hN hprod))
    calc
      |selbergCoefficient y d| ≤
          K * (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i : ℕ).totient : ℝ)) := by
        simpa only [mul_div_assoc] using hbound d hdD
      _ ≤ K * (((∏ i, d i : ℕ).divisors.card : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left
          (div_totient_le_card_divisors _) hK
      _ ≤ K * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsubset)) hK
  have hroot : (∑ d ∈ D, if ∀ i, d i ∣ v i then selbergCoefficient y d else 0) =
      ∑ d ∈ T, selbergCoefficient y d := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hs : Squarefree (∏ i, d i)
    · simp [hs]
    · simp [hs, selbergCoefficient,
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
  calc
    |∑ d ∈ D, if ∀ i, d i ∣ v i then selbergCoefficient y d else 0| =
        |∑ d ∈ T, selbergCoefficient y d| := congrArg abs hroot
    _ ≤ (T.card : ℝ) * (K * (S.card : ℝ)) := by
      simpa [Real.norm_eq_abs] using (norm_sum_le_of_le T (f := selbergCoefficient y) hcoeff)
    _ ≤ (S.card : ℝ) ^ Fintype.card ι * (K * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hcardT (mul_nonneg hK (Nat.cast_nonneg _))
    _ = K * ((2 : ℝ) ^ N.primeFactors.card) ^ (Fintype.card ι + 1) := by
      rw [pow_succ, hcardS]
      ring

open Classical in
theorem selberg_divisor_root_uniform_subpower
    {ι : Type*} [Fintype ι] (h : ι → ℕ)
    (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (y : (ι → ℕ) →₀ ℝ) (D : Finset (ι → ℕ)) (n : ℕ),
        n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ →
        (∀ d ∈ D,
          |selbergCoefficient y d| ≤
            K * ((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i : ℕ).totient : ℝ)) →
        |∑ d ∈ D, if ∀ i, d i ∣ n + h i then selbergCoefficient y d else 0| ≤
          C * x ^ ε := by
  let η : ℝ := ε / ((Fintype.card ι : ℝ) + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨C, hC, hCbound⟩ := exists_primeFactors_power_bound
    (a := (2 : ℝ) ^ (Fintype.card ι + 1)) (one_le_pow₀ (by norm_num)) hη
  let t : ℝ := (Fintype.card ι : ℝ) * η
  have ht : t ≤ ε := by
    dsimp [t, η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  refine ⟨(K + 1) * C * (3 : ℝ) ^ t, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop
    (max (1 : ℝ) ((Finset.univ.sup h : ℕ) : ℝ))] with x hx
  intro y D n hn hbound
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hnx : x ≤ (n : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.mp hn).1
  have hnx2 : (n : ℝ) ≤ 2 * x :=
    (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hn).2
  have hshift : ∀ i, (h i : ℝ) ≤ x := by
    intro i
    exact (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ i))).trans
      ((le_max_right _ _).trans hx)
  let v : ι → ℕ := fun i => n + h i
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    have hn0 : 0 < n := Nat.cast_pos.mp (hx0.trans_le hnx)
    exact (Nat.add_pos_left hn0 _).ne'
  have hvmax : ∀ i, (v i : ℝ) ≤ 3 * x := by
    intro i
    dsimp [v]
    push_cast
    linarith [hshift i]
  let N := ∏ i, v i
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hv i)
  have hprod : (N : ℝ) ≤ (3 * x) ^ Fintype.card ι := by
    calc
      (N : ℝ) = ∏ i, (v i : ℝ) := by simp [N]
      _ ≤ ∏ _i : ι, 3 * x :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hvmax i)
      _ = _ := by simp
  have hpw := Real.rpow_le_rpow (Nat.cast_nonneg N) hprod hη.le
  rw [← Real.rpow_natCast_mul (by positivity) (Fintype.card ι) η,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hx0.le] at hpw
  have hpw' : (N : ℝ) ^ η ≤ (3 : ℝ) ^ t * x ^ ε :=
    hpw.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 ht) (by positivity))
  calc
    |∑ d ∈ D, if ∀ i, d i ∣ n + h i then selbergCoefficient y d else 0| ≤
        K * ((2 : ℝ) ^ N.primeFactors.card) ^ (Fintype.card ι + 1) :=
      selberg_divisor_root_abs_le_primeFactor_power y D v hv K hK hbound
    _ ≤ K * (C * (N : ℝ) ^ η) := by
      rw [pow_right_comm]
      exact mul_le_mul_of_nonneg_left (hCbound N hN) hK
    _ ≤ K * (C * ((3 : ℝ) ^ t * x ^ ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpw' hC.le) hK
    _ = K * (C * (3 : ℝ) ^ t * x ^ ε) := by ring
    _ ≤ (K + 1) * (C * (3 : ℝ) ^ t * x ^ ε) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ((K + 1) * C * (3 : ℝ) ^ t) * x ^ ε := by ring

theorem weighted_primePower_error_le {S : Finset ℕ} {X : ℝ}
    {w : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hS : S ⊆ Finset.Ioc 0 ⌊X⌋₊) (hw : ∀ n ∈ S, |w n| ≤ M) :
    |∑ n ∈ S, (ArithmeticFunction.vonMangoldt n -
        (if Nat.Prime n then Real.log (n : ℝ) else 0)) * w n| ≤
      M * (Chebyshev.psi X - Chebyshev.theta X) := by
  classical
  have heq : (∑ n ∈ S, (ArithmeticFunction.vonMangoldt n -
      (if Nat.Prime n then Real.log (n : ℝ) else 0)) * w n) =
      ∑ n ∈ S.filter (fun n => ¬Nat.Prime n), ArithmeticFunction.vonMangoldt n * w n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hp : Nat.Prime n
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp]
  rw [heq]
  calc
    |∑ n ∈ S.filter (fun n => ¬Nat.Prime n), ArithmeticFunction.vonMangoldt n * w n| ≤
        ∑ n ∈ S.filter (fun n => ¬Nat.Prime n),
          |ArithmeticFunction.vonMangoldt n * w n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S.filter (fun n => ¬Nat.Prime n), ArithmeticFunction.vonMangoldt n * M := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_left (hw n (Finset.mem_filter.mp hn).1)
        ArithmeticFunction.vonMangoldt_nonneg
    _ = M * ∑ n ∈ S.filter (fun n => ¬Nat.Prime n),
        ArithmeticFunction.vonMangoldt n := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ M * ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬Nat.Prime n),
        ArithmeticFunction.vonMangoldt n := by
      apply mul_le_mul_of_nonneg_left _ hM
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset_filter _ hS
      · intro n _ _
        exact ArithmeticFunction.vonMangoldt_nonneg
    _ = M * (Chebyshev.psi X - Chebyshev.theta X) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]

open Classical in
theorem selberg_mixed_primePower_correction_uniform_log_saving
    {k : ℕ} (h : Fin (k + 1) → ℕ) (i : Fin (k + 1))
    (K₁ K₂ A : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (y : (Fin (k + 1) → ℕ) →₀ ℝ) (z : (Fin k → ℕ) →₀ ℝ)
        (D : Finset (Fin (k + 1) → ℕ)) (E : Finset (Fin k → ℕ))
        (W v : ℕ),
        (∀ d ∈ D,
          |selbergCoefficient y d| ≤
            K₁ * ((∏ j, d j : ℕ) : ℝ) / ((∏ j, d j : ℕ).totient : ℝ)) →
        (∀ e ∈ E,
          |selbergCoefficient z e| ≤
            K₂ * ((∏ j, e j : ℕ) : ℝ) / ((∏ j, e j : ℕ).totient : ℝ)) →
        let I := Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
        let Dface := D.filter (fun d => d i = 1)
        let outerRoot : ℕ → ℝ := fun n =>
          ∑ d ∈ D, if ∀ j, d j ∣ n + h j then selbergCoefficient y d else 0
        let faceRoot : ℕ → ℝ := fun n =>
          ∑ d ∈ Dface,
            if ∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)
            then selbergCoefficient y d else 0
        let innerRoot : ℕ → ℝ := fun n =>
          ∑ e ∈ E, if ∀ j, e j ∣ n + h (i.succAbove j)
            then selbergCoefficient z e else 0
        (Real.log x) ^ A / x *
          |∑ n ∈ I, if Nat.ModEq W n v then
            (ArithmeticFunction.vonMangoldt (n + h i) -
              (if Nat.Prime (n + h i) then Real.log ((n + h i : ℕ) : ℝ) else 0)) *
              (outerRoot n - faceRoot n) * innerRoot n else 0| ≤ ε := by
  intro ε hε
  obtain ⟨C₁, hC₁, hroot₁⟩ :=
    selberg_divisor_root_uniform_subpower h K₁ (1 / 8) hK₁ (by norm_num)
  obtain ⟨C₂, hC₂, hroot₂⟩ :=
    selberg_divisor_root_uniform_subpower (fun j => h (i.succAbove j))
      K₂ (1 / 8) hK₂ (by norm_num)
  obtain ⟨C₀, hC₀⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  let M := 2 * C₁ * C₂
  have hM : 0 ≤ M := by positivity
  let B := M * C * Real.sqrt 3
  have hB : 0 ≤ B := by positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 4)).def
    (div_pos hε (by positivity : 0 < B + 1))
  filter_upwards [hroot₁, hroot₂, Filter.eventually_ge_atTop (max (2 : ℝ) (h i : ℝ)),
    hlog] with x hx₁ hx₂ hx hxlog
  intro y z D E W v hy hz
  let I := Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
  let Dface := D.filter (fun d => d i = 1)
  let U : ℕ → ℝ := fun n =>
    ∑ d ∈ D, if ∀ j, d j ∣ n + h j then selbergCoefficient y d else 0
  let V : ℕ → ℝ := fun n =>
    ∑ d ∈ Dface, if ∀ j : Fin k, d (i.succAbove j) ∣ n + h (i.succAbove j)
      then selbergCoefficient y d else 0
  let T : ℕ → ℝ := fun n =>
    ∑ e ∈ E, if ∀ j, e j ∣ n + h (i.succAbove j) then selbergCoefficient z e else 0
  let w : ℕ → ℝ := fun n => if Nat.ModEq W n v then (U n - V n) * T n else 0
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hshift : (h i : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hface : ∀ n, V n =
      ∑ d ∈ Dface, if ∀ j, d j ∣ n + h j then selbergCoefficient y d else 0 := by
    intro n
    apply Finset.sum_congr rfl
    intro d hd
    have hdi := (Finset.mem_filter.mp hd).2
    simp only [Fin.forall_iff_succAbove i, hdi, one_dvd, true_and]
  have hw : ∀ n ∈ I, |w n| ≤ M * x ^ (1 / 4 : ℝ) := by
    intro n hn
    have hu : |U n| ≤ C₁ * x ^ (1 / 8 : ℝ) := by
      convert hx₁ y D n hn hy using 1
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => (ite_eq_ite _ _ _).mpr True.intro)
    have hv : |V n| ≤ C₁ * x ^ (1 / 8 : ℝ) := by
      rw [hface]
      convert hx₁ y Dface n hn (fun d hd => hy d (Finset.mem_filter.mp hd).1) using 1
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => (ite_eq_ite _ _ _).mpr True.intro)
    have ht : |T n| ≤ C₂ * x ^ (1 / 8 : ℝ) := by
      convert hx₂ z E n hn hz using 1
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => (ite_eq_ite _ _ _).mpr True.intro)
    have huv : |U n - V n| ≤ 2 * C₁ * x ^ (1 / 8 : ℝ) := by
      linarith [abs_sub (U n) (V n)]
    dsimp only [w]
    split_ifs
    · rw [abs_mul]
      calc
        |U n - V n| * |T n| ≤
            (2 * C₁ * x ^ (1 / 8 : ℝ)) * (C₂ * x ^ (1 / 8 : ℝ)) :=
          mul_le_mul huv ht (abs_nonneg _) (by positivity)
        _ = M * (x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ)) := by dsimp [M]; ring
        _ = M * x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    · simpa using mul_nonneg hM (Real.rpow_nonneg hx0.le (1 / 4))
  let S := I.image (fun n => n + h i)
  have hS : S ⊆ Finset.Ioc 0 ⌊3 * x⌋₊ := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hnlo : x ≤ (n : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.mp hn).1
    have hnhi : (n : ℝ) ≤ 2 * x :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hn).2
    apply Finset.mem_Ioc.mpr
    constructor
    · exact Nat.add_pos_left (Nat.cast_pos.mp (hx0.trans_le hnlo)) _
    · apply Nat.le_floor
      push_cast
      linarith
  have hwS : ∀ m ∈ S, |w (m - h i)| ≤ M * x ^ (1 / 4 : ℝ) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    simpa only [Nat.add_sub_cancel] using hw n hn
  have hsum : (∑ n ∈ I, if Nat.ModEq W n v then
      (ArithmeticFunction.vonMangoldt (n + h i) -
        (if Nat.Prime (n + h i) then Real.log ((n + h i : ℕ) : ℝ) else 0)) *
        (U n - V n) * T n else 0) =
      ∑ m ∈ S, (ArithmeticFunction.vonMangoldt m -
        (if Nat.Prime m then Real.log (m : ℝ) else 0)) * w (m - h i) := by
    dsimp only [S]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro n _
      simp only [Nat.add_sub_cancel, w, mul_ite, mul_zero, mul_assoc]
    · intro a _ b _ hab
      exact Nat.add_right_cancel hab
  have herr := weighted_primePower_error_le
    (mul_nonneg hM (Real.rpow_nonneg hx0.le (1 / 4))) hS hwS
  have hcheb : Chebyshev.psi (3 * x) - Chebyshev.theta (3 * x) ≤
      C * Real.sqrt (3 * x) :=
    (hC₀ (3 * x)).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.sqrt_nonneg _))
  have herr' : |∑ m ∈ S, (ArithmeticFunction.vonMangoldt m -
      (if Nat.Prime m then Real.log (m : ℝ) else 0)) * w (m - h i)| ≤
      B * x ^ (3 / 4 : ℝ) := by
    calc
      _ ≤ (M * x ^ (1 / 4 : ℝ)) * (C * Real.sqrt (3 * x)) :=
        herr.trans (mul_le_mul_of_nonneg_left hcheb (by positivity))
      _ = B * (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow x]
        dsimp [B]
        ring
      _ = B * x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have hlog0 : 0 ≤ (Real.log x) ^ A :=
    Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hlogbound : (Real.log x) ^ A ≤ ε / (B + 1) * x ^ (1 / 4 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlog0,
      abs_of_nonneg (Real.rpow_nonneg hx0.le (1 / 4))] using hxlog
  have hscale : ε / (B + 1) * B ≤ ε := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < B + 1)).mpr
    nlinarith
  change (Real.log x) ^ A / x * |∑ n ∈ I, if Nat.ModEq W n v then
    (ArithmeticFunction.vonMangoldt (n + h i) -
      (if Nat.Prime (n + h i) then Real.log ((n + h i : ℕ) : ℝ) else 0)) *
      (U n - V n) * T n else 0| ≤ ε
  rw [hsum, div_mul_eq_mul_div]
  apply (div_le_iff₀ hx0).mpr
  calc
    _ ≤ (ε / (B + 1) * x ^ (1 / 4 : ℝ)) * (B * x ^ (3 / 4 : ℝ)) :=
      mul_le_mul hlogbound herr' (abs_nonneg _) (by positivity)
    _ = (ε / (B + 1) * B) * (x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) := by ring
    _ = (ε / (B + 1) * B) * x := by rw [← Real.rpow_add hx0]; norm_num
    _ ≤ ε * x := mul_le_mul_of_nonneg_right hscale hx0.le

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

theorem selbergCoefficient_abs_le_totient_ratio
    {ι : Type*} [Fintype ι] (Q : ℕ) (hQ : Squarefree Q)
    (y : (ι → ℕ) →₀ ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hy : ∀ r ∈ y.support,
      Squarefree (∏ j, r j) ∧ ∀ j, r j ∣ Q)
    (hbound : ∀ r, |y r| ≤ B) (d : ι → ℕ) :
    let D : ℕ := ∏ j, d j
    |selbergCoefficient y d| ≤
      B * ((D : ℝ) / (D.totient : ℝ)) *
        (∑ r ∈ Q.divisors, (r.totient : ℝ)⁻¹) ^ Fintype.card ι := by
  classical
  intro D
  by_cases hD : Squarefree D
  · let S := y.support.filter (fun r => ∀ j, d j ∣ r j)
    let U := Fintype.piFinset (fun _ : ι => Q.divisors)
    let q : (ι → ℕ) → ι → ℕ := fun r j => r j / d j
    have hphiD : (D.totient : ℝ) = ∏ j, ((d j).totient : ℝ) := by
      have h := ArithmeticFunction.IsMultiplicative.map_prod d
        (f := (⟨Nat.totient, Nat.totient_zero⟩ : ArithmeticFunction ℕ))
        ⟨Nat.totient_one, fun {m n} hc => Nat.totient_mul hc⟩ Finset.univ
        (fun i _ j _ hij => coprime_of_squarefree_fintype_prod d hD hij)
      exact_mod_cast h
    have hsplit (r : ι → ℕ) (hr : r ∈ S) :
        (∏ j, ((r j).totient : ℝ)) =
          (D.totient : ℝ) * ∏ j, ((q r j).totient : ℝ) := by
      have hrs := (Finset.mem_filter.mp hr).1
      have hdr := (Finset.mem_filter.mp hr).2
      calc
        (∏ j, ((r j).totient : ℝ)) =
            ∏ j, (((d j).totient : ℝ) * ((q r j).totient : ℝ)) := by
          apply Finset.prod_congr rfl
          intro j _
          have hrec : d j * q r j = r j := Nat.mul_div_cancel' (hdr j)
          have hrj : Squarefree (r j) :=
            (hy r hrs).1.squarefree_of_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ j))
          have hc : Nat.Coprime (d j) (q r j) := by
            apply Nat.coprime_of_squarefree_mul
            rwa [hrec]
          exact_mod_cast
            (congrArg Nat.totient hrec).symm.trans (Nat.totient_mul hc)
        _ = (D.totient : ℝ) * ∏ j, ((q r j).totient : ℝ) := by
          rw [Finset.prod_mul_distrib, ← hphiD]
    have hq : Set.InjOn q (S : Set (ι → ℕ)) := by
      intro r hr s hs hrs
      funext j
      calc
        r j = d j * q r j :=
          (Nat.mul_div_cancel' ((Finset.mem_filter.mp hr).2 j)).symm
        _ = d j * q s j := by rw [hrs]
        _ = s j := Nat.mul_div_cancel' ((Finset.mem_filter.mp hs).2 j)
    have hqU : S.image q ⊆ U := Finset.image_subset_iff.mpr fun r hr => by
      apply Fintype.mem_piFinset.mpr
      intro j
      exact Nat.mem_divisors.mpr
        ⟨(Nat.div_dvd_of_dvd ((Finset.mem_filter.mp hr).2 j)).trans
          ((hy r (Finset.mem_filter.mp hr).1).2 j), hQ.ne_zero⟩
    have hweight :
        (∑ r ∈ S, ∏ j, ((q r j).totient : ℝ)⁻¹) ≤
          ∑ s ∈ U, ∏ j, ((s j).totient : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_injOn q hq hqU
      · intro r _
        exact le_rfl
      · intro s _ _
        exact Finset.prod_nonneg fun j _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    have hbox :
        (∑ s ∈ U, ∏ j, ((s j).totient : ℝ)⁻¹) =
          (∑ r ∈ Q.divisors, (r.totient : ℝ)⁻¹) ^ Fintype.card ι := by
      simpa [U] using (Finset.sum_prod_piFinset Q.divisors
        (fun (_ : ι) (r : ℕ) => (r.totient : ℝ)⁻¹))
    have hsum :
        y.sum (fun r yr =>
          if ∀ j, d j ∣ r j then yr / (∏ j, ((r j).totient : ℝ)) else 0) =
          ∑ r ∈ S, y r / (∏ j, ((r j).totient : ℝ)) := by
      simp only [S, Finset.sum_filter, Finsupp.sum]
    have hinner :
        |∑ r ∈ S, y r / (∏ j, ((r j).totient : ℝ))| ≤
          (B / (D.totient : ℝ)) *
            (∑ r ∈ Q.divisors, (r.totient : ℝ)⁻¹) ^ Fintype.card ι := by
      calc
        |∑ r ∈ S, y r / (∏ j, ((r j).totient : ℝ))| ≤
            ∑ r ∈ S, |y r / (∏ j, ((r j).totient : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ S,
            (B / (D.totient : ℝ)) * ∏ j, ((q r j).totient : ℝ)⁻¹ := by
          apply Finset.sum_le_sum
          intro r hr
          rw [abs_div, abs_of_nonneg
            (show 0 ≤ ∏ j, ((r j).totient : ℝ) from
              Finset.prod_nonneg (fun j _ => Nat.cast_nonneg ((r j).totient))), hsplit r hr]
          calc
            |y r| / ((D.totient : ℝ) * ∏ j, ((q r j).totient : ℝ)) ≤
                B / ((D.totient : ℝ) * ∏ j, ((q r j).totient : ℝ)) :=
              div_le_div_of_nonneg_right (hbound r)
                (mul_nonneg (Nat.cast_nonneg _)
                  (Finset.prod_nonneg fun j _ => Nat.cast_nonneg ((q r j).totient)))
            _ = (B / (D.totient : ℝ)) * ∏ j, ((q r j).totient : ℝ)⁻¹ := by
              simp only [Finset.prod_inv_distrib, div_mul_eq_div_mul_one_div, one_div]
        _ = (B / (D.totient : ℝ)) *
            ∑ r ∈ S, ∏ j, ((q r j).totient : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
        _ ≤ (B / (D.totient : ℝ)) *
            (∑ r ∈ Q.divisors, (r.totient : ℝ)⁻¹) ^ Fintype.card ι := by
          simpa only [hbox] using
            mul_le_mul_of_nonneg_left hweight (div_nonneg hB (Nat.cast_nonneg _))
    have hmu : |(ArithmeticFunction.moebius D : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hD
    calc
      |selbergCoefficient y d| =
          (D : ℝ) * |∑ r ∈ S, y r / (∏ j, ((r j).totient : ℝ))| := by
        unfold selbergCoefficient
        rw [hsum, ← Nat.cast_prod d Finset.univ, abs_mul, abs_mul, hmu,
          abs_of_nonneg (Nat.cast_nonneg D), one_mul]
      _ ≤ (D : ℝ) * ((B / (D.totient : ℝ)) *
          (∑ r ∈ Q.divisors, (r.totient : ℝ)⁻¹) ^ Fintype.card ι) :=
        mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg D)
      _ = B * ((D : ℝ) / (D.totient : ℝ)) *
          (∑ r ∈ Q.divisors, (r.totient : ℝ)⁻¹) ^ Fintype.card ι := by
        ring
  · have hmu : ArithmeticFunction.moebius (∏ j, d j) = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hD
    simpa only [selbergCoefficient, hmu, Int.cast_zero, zero_mul, abs_zero] using
      (show 0 ≤ B * ((D : ℝ) / (D.totient : ℝ)) *
        (∑ r ∈ Q.divisors, (r.totient : ℝ)⁻¹) ^ Fintype.card ι by positivity)

open Classical in
theorem selberg40_canonical_erased_coefficient_bound
    {𝓗 : Finset ℕ}
    (M : ℝ) (hM : 0 ≤ M) :
    let ρ : ℝ := 2624989 / 10000000
    let ξ₀ : ℝ := 19037 / 100000
    let κ : ℝ := ξ₀ / ρ
    let C : ℝ := Real.exp Real.eulerMascheroniConstant * κ + 1
    ∀ᶠ x : ℝ in Filter.atTop,
      let W := presievingModulus 𝓗 x
      let R := x ^ ρ
      let B := fragmentNormalization W R
      let M_R := harmonicFragmentMass W R κ
      let P := fragmentPrimes W R κ
      let Q := ∏ p ∈ P, p
      let T := (Fintype.piFinset (fun _ : Fin 40 => Q.divisors)).filter
        (fun r => Squarefree (∏ j, r j))
      1 < x ∧ 0 < B ∧ 0 < M_R ∧ M_R / B ≤ C ∧
        R ^ κ = x ^ ξ₀ ∧
        ∀ F : (Fin 40 → MeasureTheory.FiniteMeasure ℝ) → ℝ,
          (∀ X, |F X| ≤ M) →
          let y : (Fin 40 → ℕ) →₀ ℝ :=
            ∑ r ∈ T, Finsupp.single r
              (F (fun j => primeLogConfiguration R (r j)) / B ^ 40)
          (∀ d : Fin 40 → ℕ,
            let D : ℕ := ∏ j, d j
            |selbergCoefficient y d| ≤
                M * (M_R / B) ^ 40 * ((D : ℝ) / (D.totient : ℝ)) ∧
              |selbergCoefficient y d| ≤
                M * C ^ 40 * ((D : ℝ) / (D.totient : ℝ))) ∧
          ∀ i : Fin 40,
            let z : (Fin 39 → ℕ) →₀ ℝ :=
              y.sum (fun r yr => Finsupp.single (fun j => r (i.succAbove j))
                (yr / ((r i).totient : ℝ)))
            ∀ d : Fin 39 → ℕ,
              let D : ℕ := ∏ j, d j
              selbergCoefficient z d = selbergCoefficient y (i.insertNth 1 d) ∧
                |selbergCoefficient z d| ≤
                  M * (M_R / B) ^ 40 * ((D : ℝ) / (D.totient : ℝ)) ∧
                |selbergCoefficient z d| ≤
                  M * C ^ 40 * ((D : ℝ) / (D.totient : ℝ)) := by
  intro ρ ξ₀ κ C
  have hρ : 0 < ρ := by norm_num [ρ]
  have hκ : 0 < κ := by norm_num [κ, ξ₀, ρ]
  have hm := harmonic_fragment_normalizer_tendsto
    𝓗 ρ κ hρ hκ
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    hm.eventually_le_const (lt_add_one _)] with x hx hm
  intro W R B M_R P Q T
  have hW : 0 < W := presieving_pos 𝓗 x
  have hB : 0 < B := by
    apply mul_pos
    · exact div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) (by exact_mod_cast hW)
    · exact Real.log_pos (Real.one_lt_rpow hx hρ)
  have hQ : Squarefree Q :=
    squarefree_prime_prod P
      (fun _ hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1)
  have hmass_eq : M_R = ∑ r ∈ Q.divisors, (r.totient : ℝ)⁻¹ := rfl
  have hmass : 0 < M_R := by
    rw [hmass_eq]
    exact Finset.sum_pos' (fun r _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      ⟨1, Nat.one_mem_divisors.mpr hQ.ne_zero, by norm_num⟩
  change M_R / B ≤ C at hm
  have hcap : R ^ κ = x ^ ξ₀ := by
    change (x ^ ρ) ^ κ = x ^ ξ₀
    rw [← Real.rpow_mul (zero_lt_one.trans hx).le]
    norm_num [κ, ξ₀, ρ]
  refine ⟨hx, hB, hmass, hm, hcap, ?_⟩
  intro F hF y
  have hyIndicator : y = Finsupp.indicator T (fun r _ =>
      F (fun j => primeLogConfiguration R (r j)) / B ^ 40) :=
    (Finsupp.indicator_eq_sum_single T _).symm
  have hySupport (r : Fin 40 → ℕ) (hr : r ∈ y.support) :
      Squarefree (∏ j, r j) ∧ ∀ j, r j ∣ Q := by
    rw [hyIndicator] at hr
    obtain ⟨hrbox, hrsquarefree⟩ := Finset.mem_filter.mp
      (Finsupp.support_indicator_subset _ _ hr)
    exact ⟨hrsquarefree, fun j =>
      Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hrbox j)⟩
  have hyBound (r : Fin 40 → ℕ) : |y r| ≤ M / B ^ 40 := by
    rw [hyIndicator, Finsupp.indicator_apply]
    split_ifs
    · rw [abs_div, abs_of_pos (pow_pos hB 40)]
      exact div_le_div_of_nonneg_right (hF _) (pow_nonneg hB.le 40)
    · simpa only [abs_zero] using div_nonneg hM (pow_nonneg hB.le 40)
  have hbound40 (d : Fin 40 → ℕ) :
      let D : ℕ := ∏ j, d j
      |selbergCoefficient y d| ≤
          M * (M_R / B) ^ 40 * ((D : ℝ) / (D.totient : ℝ)) ∧
        |selbergCoefficient y d| ≤
          M * C ^ 40 * ((D : ℝ) / (D.totient : ℝ)) := by
    intro D
    have hfinite : |selbergCoefficient y d| ≤
        (M / B ^ 40) * ((D : ℝ) / (D.totient : ℝ)) * M_R ^ 40 := by
      rw [hmass_eq]
      dsimp only [D]
      simpa only [Fintype.card_fin] using
        selbergCoefficient_abs_le_totient_ratio Q hQ y (M / B ^ 40)
          (div_nonneg hM (pow_nonneg hB.le 40)) hySupport hyBound d
    have hratio : |selbergCoefficient y d| ≤
        M * (M_R / B) ^ 40 * ((D : ℝ) / (D.totient : ℝ)) :=
      hfinite.trans_eq (by simp only [div_eq_mul_inv]; ring)
    refine ⟨hratio, hratio.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg hmass.le hB.le) hm 40) hM)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine ⟨hbound40, ?_⟩
  intro i z d D
  have heq : selbergCoefficient z d = selbergCoefficient y (i.insertNth 1 d) :=
    selbergCoefficient_weighted_erase i y d
  refine ⟨heq, ?_⟩
  simpa only [heq, Fin.prod_insertNth, one_mul] using hbound40 (i.insertNth 1 d)

end PrimeGap186.PhysicalIntegralBridge
