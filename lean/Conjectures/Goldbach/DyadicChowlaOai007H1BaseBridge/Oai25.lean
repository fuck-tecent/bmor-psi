import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai06
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai08
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai13
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai20
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai22
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai23
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai24

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai25: 22 source units.
-/

namespace DyadicChowlaOai007

section MBoundsPrimeAlphabetSize
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma boundedPaddingDivisor_real_upper (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L)
    (q : ℕ) (hq : q ∈ boundedPaddingDivisors (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊) :
    (q : ℝ) ≤ Real.exp (100 * L ^ 2) := by
  have hr := (mem_filter.mp hq).1
  have hsq := retainedPrimeDivisor_squarefree (paddingPrimeSupply E L)
    (fun _ hp => paddingPrimeSupply_prime hp) hr
  have hpool := retainedPrimeDivisor_factors (paddingPrimeSupply E L)
    (fun _ hp => paddingPrimeSupply_prime hp) hr
  have hdeg : (q.primeFactors.card : ℝ) ≤ 100 * Real.log L :=
    (show (q.primeFactors.card : ℝ) ≤ (⌊100 * Real.log L⌋₊ : ℝ) by
      exact_mod_cast (mem_filter.mp hq).2).trans
        (Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg hL)))
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc
    _ = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    _ ≤ ∏ _p ∈ q.primeFactors, Real.exp L :=
      prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
        (fun p hp => paddingPrimeSupply_bounds E L (hpool hp))
    _ = Real.exp ((q.primeFactors.card : ℝ) * L) := by
      rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith

lemma boundedPaddingDivisors_card (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ((boundedPaddingDivisors (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊).card : ℝ) ≤
      Real.exp (100 * L ^ 2) := by
  let Q := boundedPaddingDivisors (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊
  let N := ⌊Real.exp (100 * L ^ 2)⌋₊
  have hp (q : Q) : 0 < q.val := retainedPrimeDivisor_pos (paddingPrimeSupply E L)
    (fun _ hp => paddingPrimeSupply_prime hp) (mem_filter.mp q.property).1
  have hq (q : Q) : q.val ≤ N :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mpr (boundedPaddingDivisor_real_upper E L hL _ q.property)
  let f : Q → Fin N := fun q => ⟨q.val - 1, by have := hp q; have := hq q; omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have he : a.val - 1 = b.val - 1 := congrArg Fin.val hab
    have ha := hp a
    have hb := hp b
    omega
  have hc : Q.card ≤ N := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  exact (show (Q.card : ℝ) ≤ N by exact_mod_cast hc).trans (Nat.floor_le (Real.exp_pos _).le)

lemma actual_prime_alphabet_size (E : Finset ℕ) (W L : ℝ) (hW : 1 ≤ W) (hL : 4800 ≤ L) :
    let J := primeSupplyCount W L
    let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
    let Q := boundedPaddingDivisors (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊
    (Fintype.card (((j : Fin J) → P j) × (Q × Bool)) : ℝ) ≤ Real.exp (L ^ 4) := by
  dsimp only
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := centeredPrimeBands E A W J
  have hA : 0 < A := Real.rpow_pos_of_pos (by linarith) _
  have hend : primeSupplyEndpoint A W J ≤ L := primeSupplyScale_endpoint W L (by linarith) (by linarith)
  have hd : Fintype.card ((j : Fin J) → P j) ≤ ⌊Real.exp (2 * L)⌋₊ := by
    apply primeTuple_card_le P (centeredPrimeBands_prime E A W J)
      (centeredPrimeBands_disjoint E A W J hA.le (by linarith))
    intro d
    exact centeredPrimeTuple_upper E A W L J hA hW hend (mem_image.mpr ⟨d, mem_univ _, rfl⟩)
  have hd' : (Fintype.card ((j : Fin J) → P j) : ℝ) ≤ Real.exp (2 * L) :=
    (show (Fintype.card ((j : Fin J) → P j) : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by exact_mod_cast hd).trans
      (Nat.floor_le (Real.exp_pos _).le)
  have hq := boundedPaddingDivisors_card E L (by linarith)
  have htwo : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ Real.exp (2 * L) * (Real.exp (100 * L ^ 2) * Real.exp L) := by gcongr
    _ = Real.exp (100 * L ^ 2 + 3 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hL2 : 103 ≤ L ^ 2 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ L ^ 2 - 103 by linarith) (sq_nonneg L)]

end TwoPointCorrelations
end MBoundsPrimeAlphabetSize

section MBoundsPrimePairCatalog
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma ProhibitedPrimeFamily.pair_cross_coprime {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (a b : data.pairs) : a.val.1.Coprime b.val.2 := by
  apply (Nat.disjoint_primeFactors (data.tuple_squarefree _ a.property).ne_zero
    (data.padding_squarefree _ b.property).ne_zero).mp
  exact data.disjoint.mono (data.tuple_pool _ a.property) (data.padding_pool _ b.property)

lemma ProhibitedPrimeFamily.pair_product_injective {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) :
    Function.Injective (fun a : data.pairs => a.val.1 * a.val.2) := by
  intro a b hab
  change a.val.1 * a.val.2 = b.val.1 * b.val.2 at hab
  have hdab : a.val.1 ∣ b.val.1 := (data.pair_cross_coprime a b).dvd_of_dvd_mul_right
    (hab ▸ dvd_mul_right a.val.1 a.val.2)
  have hdba : b.val.1 ∣ a.val.1 := (data.pair_cross_coprime b a).dvd_of_dvd_mul_right
    (hab.symm ▸ dvd_mul_right b.val.1 b.val.2)
  have hd : a.val.1 = b.val.1 := Nat.dvd_antisymm hdab hdba
  have hq : a.val.2 = b.val.2 := by
    rw [← hd] at hab
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (data.tuple_squarefree _ a.property).ne_zero) hab
  exact Subtype.ext (Prod.ext hd hq)

lemma ProhibitedPrimeFamily.pairs_card_le {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (B : ℕ)
    (hB : ∀ dq ∈ data.pairs, dq.1 * dq.2 ≤ B) : data.pairs.card ≤ B := by
  have hp (a : data.pairs) : 0 < a.val.1 * a.val.2 :=
    Nat.mul_pos (Nat.pos_of_ne_zero (data.tuple_squarefree _ a.property).ne_zero)
      (Nat.pos_of_ne_zero (data.padding_squarefree _ a.property).ne_zero)
  let f : data.pairs → Fin B := fun a =>
    ⟨a.val.1 * a.val.2 - 1, by have := hp a; have := hB _ a.property; omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply data.pair_product_injective
    change a.val.1 * a.val.2 = b.val.1 * b.val.2
    have he : a.val.1 * a.val.2 - 1 = b.val.1 * b.val.2 - 1 := congrArg Fin.val hab
    have ha := hp a
    have hb := hp b
    omega
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf

lemma paddingPairEligible_product_upper {L η : ℝ} {d q : ℕ}
    (hη : 0 < η) (hηone : η ≤ 1) (he : PaddingPairEligible L η d q) :
    d * q ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
  by_cases hz : d * q = 0
  · simp [hz]
  let j := paddingBin η 0 (Real.log (d * q : ℕ))
  have hj := (mem_paddingBinIndices_iff L η j hη).mp he.2
  have hx := (paddingBin_eq_iff η 0 (Real.log (d * q : ℕ)) j hη).mp rfl
  simp only [add_zero] at hx
  have hu : Real.log (d * q : ℕ) ≤ 100 * L + 1 := by
    nlinarith [hj.2, hx.2]
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  have hp : (0 : ℝ) < (d * q : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hu

lemma actualProhibitedPrimeFamily_pairs_card (h J M : ℕ) (E : Finset ℕ)
    (A W L η : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (hL : 1 ≤ L)
    (hη : 0 < η) (hηone : η ≤ 1)
    (he : ∀ d q, eligible d q → PaddingPairEligible L η d q) :
    ((actualProhibitedPrimeFamily h J M E A W L eligible hA hW hE).pairs.card : ℝ) ≤
      Real.exp (101 * L) := by
  let data := actualProhibitedPrimeFamily h J M E A W L eligible hA hW hE
  have hb : data.pairs.card ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
    apply data.pairs_card_le
    intro dq hdq
    have hm := (actualProhibitedPrimeFamily_pairs h J M E A W L eligible hA hW hE
      dq.1 dq.2).mp hdq
    exact paddingPairEligible_product_upper hη hηone (he _ _ hm.2.2.2)
  have hbr : (data.pairs.card : ℝ) ≤ (⌊Real.exp (100 * L + 1)⌋₊ : ℝ) := by exact_mod_cast hb
  exact (hbr.trans (Nat.floor_le (Real.exp_pos _).le)).trans
    (Real.exp_le_exp.mpr (by linarith))

end TwoPointCorrelations
end MBoundsPrimePairCatalog

section MBoundsPrimeTraceParameters
namespace TwoPointCorrelations

lemma prime_trace_degree_budget (W L : ℝ) (hW : 1 ≤ W) (hL : 1 ≤ L) :
    ((primeSupplyCount W L + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) ≤ 101 * Real.log L ∧
      (⌊100 * Real.log L⌋₊ : ℝ) ≤ 100 * Real.log L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hcount := primeSupplyCount_mul_bound W L (by linarith) hL
  have hprod : (primeSupplyCount W L : ℝ) ≤ primeSupplyCount W L * (6 * W) := by
    have hb := mul_le_mul_of_nonneg_left hW (show (0 : ℝ) ≤ primeSupplyCount W L by positivity)
    nlinarith
  have hj : (primeSupplyCount W L : ℝ) ≤ Real.log L := by
    nlinarith
  have hm : (⌊100 * Real.log L⌋₊ : ℝ) ≤ 100 * Real.log L := Nat.floor_le (by positivity)
  refine ⟨?_, hm⟩
  push_cast
  linarith

lemma prime_trace_endpoints (L : ℝ) (hL : 1 ≤ L) :
    1 ≤ ⌊Real.exp L⌋₊ ∧
      (⌊Real.exp L⌋₊ : ℝ) ≤ Real.exp L ∧
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ ⌈Real.exp (L ^ (199 / 200 : ℝ))⌉₊ ∧
      (⌊Real.exp (100 * L + 1)⌋₊ : ℝ) ≤ Real.exp (100 * L + 1) ∧
      (⌊Real.exp (2 * L)⌋₊ : ℝ) ≤ Real.exp (2 * L) := by
  refine ⟨?_, Nat.floor_le (Real.exp_pos _).le, Nat.le_ceil _,
    Nat.floor_le (Real.exp_pos _).le, Nat.floor_le (Real.exp_pos _).le⟩
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  simpa only [Nat.cast_one] using Real.one_le_exp (by linarith : 0 ≤ L)

end TwoPointCorrelations
end MBoundsPrimeTraceParameters

section MWalksCanonicalRetainedMass
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem ModFiveThetaInput.eventually_canonical_retained_mass
    (hprime : ModFiveThetaInput) (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (_hL : 1 ≤ L) (η : ℝ), 0 < η →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let V := ∏ j, primeHarmonicMass (P j)
      W ^ J ≤ V ∧
        paddingTiltNormalizer (paddingPrimeSupply E L) * V / 2 ≤
          totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η := by
  filter_upwards [hprime.eventually_actual_prime_supplies E W hW,
    hprime.eventually_totalPaddingBinMass E] with L hs hm
  intro hL η hη
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  have hp : ∀ j, ∀ p ∈ P j, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ j l, l ≠ j → Disjoint (P j) (P l) :=
    centeredPrimeBands_disjoint _ _ _ _ (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hmass (j : Fin J) : W ≤ primeHarmonicMass (P j) := by
    simpa only [primeHarmonicMass_eq_sum, P, centeredPrimeBands] using (hs.2.2 j.val).2.1
  constructor
  · calc
      W ^ J = ∏ _j : Fin J, W := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by linarith) (fun j _ => hmass j)
  · have ht := (hm (primeTupleDivisors P) η hη (fun d hd =>
        centeredPrimeTuple_log_bound (Real.rpow_pos_of_pos (by linarith) _) hW
          (primeSupplyScale_endpoint W L (by linarith) hL) hd)).1
    rw [primeTupleDivisors_mass P hp hd] at ht
    have he : (∏ j, ∑ p ∈ P j, 1 / (p : ℝ)) = ∏ j, primeHarmonicMass (P j) := by
      simp only [primeHarmonicMass_eq_sum]
    rw [he] at ht
    linarith

end TwoPointCorrelations
end MWalksCanonicalRetainedMass

section MWalksRetainedRowScale
namespace TwoPointCorrelations

open Filter

lemma primeSupplyCount_le_log (W L : ℝ) (hW : 1 ≤ W) (hL : 1 ≤ L) :
    (primeSupplyCount W L : ℝ) ≤ Real.log L := by
  have hb := primeSupplyCount_mul_bound W L (by linarith) hL
  have hJ : 0 ≤ (primeSupplyCount W L : ℝ) := Nat.cast_nonneg _
  nlinarith [Real.log_nonneg hL]

lemma retained_row_exponential_bound (W L : ℝ) (hW : 1 ≤ W) (hL : 1 ≤ L) :
    Real.exp (4 * primeSupplyCount W L) / L *
        (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ primeSupplyCount W L ≤
      Real.exp ((4 + 400 * Real.log 5 + Real.log (8 * W)) * Real.log L) := by
  have hLp : 0 < L := by linarith
  have hJ := primeSupplyCount_le_log W L hW hL
  have h8 : 1 ≤ 8 * W := by linarith
  have he : Real.exp (4 * primeSupplyCount W L) ≤ Real.exp (4 * Real.log L) :=
    Real.exp_le_exp.mpr (by linarith)
  have hp : (8 * W) ^ primeSupplyCount W L ≤ Real.exp (Real.log (8 * W) * Real.log L) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hJ (Real.log_nonneg h8))
  have h5 : (5 : ℝ) ^ (400 * Real.log L) = Real.exp ((400 * Real.log 5) * Real.log L) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  calc
    _ ≤ Real.exp (4 * primeSupplyCount W L) *
        (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ primeSupplyCount W L := by
      gcongr
      exact div_le_self (Real.exp_pos _).le hL
    _ ≤ Real.exp (4 * Real.log L) *
        Real.exp ((400 * Real.log 5) * Real.log L) *
        Real.exp (Real.log (8 * W) * Real.log L) := by
      rw [h5]
      gcongr
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

lemma eventually_retained_row_scale (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (4 * primeSupplyCount W L) / L *
        (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ primeSupplyCount W L ≤
          Real.exp (L / 4) := by
  let C := 4 + 400 * Real.log 5 + Real.log (8 * W)
  have hC : 0 ≤ C := by
    have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have h8 : 0 ≤ Real.log (8 * W) := Real.log_nonneg (by linarith)
    dsimp [C]
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_sublinear_log_cost 0 (4 * C) (by norm_num) (by positivity)] with L hL hb
  simp only [Real.rpow_zero, mul_one] at hb
  exact (retained_row_exponential_bound W L hW hL).trans
    (Real.exp_le_exp.mpr (by dsimp only [C] at hb ⊢; linarith))

lemma eventually_const_le_exp_quarter (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C ≤ Real.exp (L / 4) := by
  filter_upwards [eventually_ge_atTop (4 * |C|)] with L hL
  have ha := le_abs_self C
  have he := Real.add_one_le_exp (L / 4)
  linarith

end TwoPointCorrelations
end MWalksRetainedRowScale

section MBoundsPaddingBinCount
namespace TwoPointCorrelations

open Filter

lemma paddingBinIndices_card_linear (L η : ℝ) (hL : 1 ≤ L)
    (hη : 0 < η) (hηone : η ≤ 1) :
    ((paddingBinIndices L η).card : ℝ) ≤ 101 * L / η := by
  have hb := paddingBinIndices_card L η (by linarith) hη
  have hratio : 1 ≤ L / η := (one_le_div hη).mpr (by linarith)
  have he : 101 * L / η = 100 * L / η + L / η := by ring
  rw [he]
  linarith

lemma paddingBinIndices_card_polynomial (L W : ℝ) (hL : 101 ≤ L) (hW : 1 ≤ W) :
    ((paddingBinIndices L (Real.exp (-(primeSupplyCount W L : ℝ)))).card : ℝ) ≤
      Real.exp (3 * Real.log L) := by
  have hLp : 0 < L := by linarith
  have hLone : 1 ≤ L := by linarith
  have hJ := primeSupplyCount_le_log W L hW hLone
  have he : Real.exp (primeSupplyCount W L) ≤ L := by
    simpa only [Real.exp_log hLp] using Real.exp_le_exp.mpr hJ
  have hη : Real.exp (-(primeSupplyCount W L : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hb := paddingBinIndices_card_linear L (Real.exp (-(primeSupplyCount W L : ℝ)))
    hLone (Real.exp_pos _) hη
  calc
    _ ≤ 101 * L / Real.exp (-(primeSupplyCount W L : ℝ)) := hb
    _ = 101 * L * Real.exp (primeSupplyCount W L) := by rw [Real.exp_neg]; field_simp
    _ ≤ 101 * L * L := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ L ^ 3 := by
      have hx := mul_le_mul_of_nonneg_right hL (sq_nonneg L)
      nlinarith
    _ = _ := by
      rw [show 3 * Real.log L = (3 : ℕ) * Real.log L by norm_num,
        Real.exp_nat_mul, Real.exp_log hLp]

end TwoPointCorrelations
end MBoundsPaddingBinCount

section MBoundsQuantitativeParameterChoice
namespace TwoPointCorrelations

lemma two_pow_eq_exp (J : ℕ) : (2 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log 2) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  congr 1
  ring

lemma quantitative_small_terms (L W : ℝ) (J : ℕ) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hJ : 60 * (J : ℝ) ≤ Real.log L) :
    Real.exp J * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) ≤ Real.exp (-(J : ℝ)) ∧
    (2 : ℝ) ^ J * Real.exp (-4 * (J : ℝ)) ≤ Real.exp (-(J : ℝ)) ∧
    (2 : ℝ) ^ J * L ^ (-100 : ℝ) ≤ Real.exp (-(J : ℝ)) ∧
    (2 : ℝ) ^ J * Real.exp (-2 * W * J) ≤ Real.exp (-(J : ℝ)) := by
  have hLp : 0 < L := by linarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogtwo : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have htwo : (J : ℝ) * Real.log 2 ≤ J := by nlinarith
  have hWJ : (J : ℝ) ≤ W * J := by nlinarith
  rw [two_pow_eq_exp]
  simp only [Real.rpow_def_of_pos hLp]
  repeat rw [← Real.exp_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Real.exp_le_exp.mpr <;> nlinarith

lemma quantitative_spectral_term (C W : ℝ) (J : ℕ) (hC : 0 ≤ C) (hW : 0 < W)
    (hchoice : Real.exp 5 * (C / Real.sqrt W) ≤ Real.exp (-1)) :
    Real.exp (5 * (J : ℝ)) * (C / Real.sqrt W) ^ J ≤ Real.exp (-(J : ℝ)) := by
  have he : Real.exp (5 * (J : ℝ)) = (Real.exp 5) ^ J := by
    rw [mul_comm, Real.exp_nat_mul]
  rw [he, ← mul_pow]
  have hp := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by positivity)) hchoice J
  calc
    _ ≤ (Real.exp (-1)) ^ J := hp
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma primeSupplyCount_final_budget (L W : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W) :
    60 * (primeSupplyCount W L : ℝ) ≤ Real.log L := by
  have hj := primeSupplyCount_mul_bound W L (by linarith) hL
  have hJ0 : (0 : ℝ) ≤ primeSupplyCount W L := Nat.cast_nonneg _
  nlinarith

lemma primeSupplyCount_saving (L W : ℝ) (hL : 1 ≤ L) (_hW : 0 < W) :
    Real.exp (-(primeSupplyCount W L : ℝ)) ≤
      Real.exp 1 * L ^ (-(1 / (1200 * W)) : ℝ) := by
  have hLp : 0 < L := by linarith
  have hf := Nat.lt_floor_add_one (((1 / 200 : ℝ) * Real.log L) / (6 * W))
  have he : ((1 / 200 : ℝ) * Real.log L) / (6 * W) = Real.log L / (1200 * W) := by ring
  change ((1 / 200 : ℝ) * Real.log L) / (6 * W) < (primeSupplyCount W L : ℝ) + 1 at hf
  rw [he] at hf
  rw [Real.rpow_def_of_pos hLp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hz : Real.log L * (-(1 / (1200 * W))) = -(Real.log L / (1200 * W)) := by ring
  rw [hz]
  linarith

lemma exists_fixed_spectral_parameter (C : ℝ) (hC : 0 ≤ C) :
    ∃ W : ℝ, 10 ≤ W ∧ Real.exp 5 * (C / Real.sqrt W) ≤ Real.exp (-1) := by
  let a := Real.exp 6 * C + 4
  have ha : 4 ≤ a := by
    have hp := mul_nonneg (Real.exp_pos (6 : ℝ)).le hC
    dsimp only [a]
    linarith
  have hap : 0 < a := by linarith
  refine ⟨a ^ 2, by nlinarith, ?_⟩
  rw [Real.sqrt_sq hap.le, ← mul_div_assoc]
  apply (div_le_iff₀ hap).mpr
  have he : Real.exp (-1) * Real.exp 6 = Real.exp 5 := by
    rw [← Real.exp_add]
    norm_num
  dsimp [a]
  rw [mul_add, ← mul_assoc, he]
  linarith [Real.exp_pos (-1)]

end TwoPointCorrelations
end MBoundsQuantitativeParameterChoice

section MBoundsFinalErrorScale
namespace TwoPointCorrelations

open Filter

lemma eventually_rare_error_saving (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, Real.exp (-L ^ (9 / 10 : ℝ)) ≤
      Real.exp (-(primeSupplyCount W L : ℝ)) := by
  have hs := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hs] with L hL hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < L) _), one_mul] at hs
  apply Real.exp_le_exp.mpr
  have hj := primeSupplyCount_le_log W L hW hL
  linarith

lemma eventually_bin_error_saving (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      (L / Real.exp (-(primeSupplyCount W L : ℝ))) * Real.exp (-L) ≤
        Real.exp (-(primeSupplyCount W L : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_sublinear_log_cost 0 3 (by norm_num) (by norm_num)] with L hL hs
  simp only [Real.rpow_zero, mul_one] at hs
  have hLp : 0 < L := by linarith
  have hj := primeSupplyCount_le_log W L hW hL
  have he : L / Real.exp (-(primeSupplyCount W L : ℝ)) =
      Real.exp (Real.log L + (primeSupplyCount W L : ℝ)) := by
    rw [Real.exp_add, Real.exp_log hLp, Real.exp_neg, div_inv_eq_mul]
  rw [he, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

end TwoPointCorrelations
end MBoundsFinalErrorScale

section MBoundsLogSavingScale
namespace TwoPointCorrelations

lemma primeSupplyCount_log_saving (X W : ℝ) (A : ℕ) (hX : Real.exp 1 ≤ X)
    (hW : 0 < W) (hA : 0 < A) :
    Real.exp (-(primeSupplyCount W ((Real.log X) ^ (1 / (A : ℝ))) : ℝ)) ≤
      Real.exp 1 / (Real.log X) ^ (1 / (1200 * W * A) : ℝ) := by
  have hlog : 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX
  have hlogp : 0 < Real.log X := by linarith
  have hL : 1 ≤ (Real.log X) ^ (1 / (A : ℝ)) :=
    Real.one_le_rpow hlog (by positivity)
  have hp := primeSupplyCount_saving ((Real.log X) ^ (1 / (A : ℝ))) W hL hW
  apply hp.trans_eq
  rw [← Real.rpow_mul hlogp.le]
  have he : (1 / (A : ℝ)) * (-(1 / (1200 * W))) = -(1 / (1200 * W * A)) := by ring
  rw [he, Real.rpow_neg hlogp.le]
  rfl

lemma log_saving_exponent_pos (W : ℝ) (A : ℕ) (hW : 0 < W) (hA : 0 < A) :
    0 < (1 / (1200 * W * A) : ℝ) := by positivity

end TwoPointCorrelations
end MBoundsLogSavingScale

section MWalksRetainedBoundaryScale
namespace TwoPointCorrelations

lemma retained_boundary_error_bound (L D h l M N : ℝ)
    (hL : 8 ≤ L) (hD0 : 0 ≤ D) (_hh0 : 0 ≤ h) (_hl0 : 0 ≤ l)
    (hD : D ≤ Real.exp (L / 4)) (hh : h ≤ Real.exp (L / 4))
    (hl : l ≤ Real.exp (L / 4))
    (hMlo : Real.exp (103 * L) ≤ M) (hMhi : M ≤ 2 * Real.exp (103 * L))
    (hN : Real.exp (106 * L) ≤ N) :
    l * D * Real.exp (-(2 * ⌊L⌋₊ : ℕ)) +
        (h * Real.exp (100 * L + 1)) / M * D + 2 * M / N * D ≤
      3 * Real.exp (-L) := by
  have hMp : 0 < M := (Real.exp_pos _).trans_le hMlo
  have hNp : 0 < N := (Real.exp_pos _).trans_le hN
  have hfloor := Nat.lt_floor_add_one L
  have htail : Real.exp (-(2 * ⌊L⌋₊ : ℕ)) ≤ Real.exp (-(3 * L / 2)) := by
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hfirst : l * D * Real.exp (-(2 * ⌊L⌋₊ : ℕ)) ≤ Real.exp (-L) := by
    calc
      _ ≤ Real.exp (L / 4) * Real.exp (L / 4) * Real.exp (-(3 * L / 2)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsecond : (h * Real.exp (100 * L + 1)) / M * D ≤ Real.exp (-L) := by
    calc
      _ ≤ (Real.exp (L / 4) * Real.exp (100 * L + 1)) /
          Real.exp (103 * L) * Real.exp (L / 4) := by gcongr
      _ = Real.exp (1 - 5 * L / 2) := by
        rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hfour : (4 : ℝ) ≤ Real.exp (L / 2) := by
    have hx := Real.add_one_le_exp (L / 2)
    linarith
  have hthird : 2 * M / N * D ≤ Real.exp (-L) := by
    calc
      _ ≤ 2 * (2 * Real.exp (103 * L)) / Real.exp (106 * L) * Real.exp (L / 4) := by gcongr
      _ = 4 * Real.exp (-11 * L / 4) := by
        rw [show 2 * (2 * Real.exp (103 * L)) = 4 * Real.exp (103 * L) by ring,
          mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]
        congr 1
        ring_nf
      _ ≤ Real.exp (L / 2) * Real.exp (-11 * L / 4) :=
        mul_le_mul_of_nonneg_right hfour (Real.exp_pos _).le
      _ = Real.exp (-9 * L / 4) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  linarith

end TwoPointCorrelations
end MWalksRetainedBoundaryScale

section MWalksTupleRankWitness
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma ColumnWordPattern.finite_departure {α : Type*} [Fintype α]
    (w : ColumnWordPattern α) (hn : 0 < w.length) (h n : ℕ) (hn' : n ≤ w.length) :
    formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
        (fun t => (w.coefficient h t : ℝ)) n =
      formalDeparture w.label (fun t => (w.coefficient h t : ℝ)) n := by
  unfold formalDeparture
  apply sum_congr rfl
  intro t ht
  have htl : t < w.length := (mem_range.mp ht).trans_le hn'
  simp only [columnNatLabel, dite_eq_left htl]

theorem tuple_selected_pairs_observed {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (h : ℕ)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (S : Finset (EqualLabelPairs (fun i : perfect.erase cut =>
      (tupleColumnPattern w hR forward padding j).label i.val.val)))
    (hind : LinearIndependent ℝ (pairFamily (labelPairVectors
      (fun i : perfect.erase cut => (tupleColumnPattern w hR forward padding j).label i.val.val)
      (fun i => formalDeparture
        (columnNatLabel (fun i : Fin R => (tupleColumnPattern w hR forward padding j).label i.val) hR)
        (fun t => ((tupleColumnPattern w hR forward padding j).coefficient h t : ℝ)) i.val.val)) S)) :
    LinearIndependent ℝ (Sum.elim
      (fun p : S => formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ))
          p.val.val.2.1.val.val -
        formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ))
          p.val.val.2.2.val.val)
      (fun p : S => Pi.basisFun ℝ (patternClasses (w j))
        (patternCoordinate (w j) p.val.val.2.1.val))) := by
  apply (tuple_column_observed_rank_iff w hR forward padding j h
    (fun p : S => p.val.val.2.1.val.val) (fun p : S => p.val.val.2.2.val.val)
    (fun p : S => patternCoordinate (w j) p.val.val.2.1.val)).mpr
  have hs := selected_label_pairs_independent _ _ S hind
  convert hs using 1
  funext z
  rcases z with p | p
  · simp only [Sum.elim_inl]
    exact congrArg₂ (· - ·)
      (ColumnWordPattern.finite_departure (tupleColumnPattern w hR forward padding j)
        hR h _ (Nat.le_of_lt p.val.val.2.1.val.isLt)).symm
      (ColumnWordPattern.finite_departure (tupleColumnPattern w hR forward padding j)
        hR h _ (Nat.le_of_lt p.val.val.2.2.val.isLt)).symm
  · simp only [Sum.elim_inr]
    congr 1
    exact (tupleColumnPattern_label w hR forward padding j p.val.val.2.1.val).symm.trans
      p.val.property.1

theorem tuple_selected_pairs_reciprocal_sum {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (F : Finset (Fin R → P j))
    (hpattern : ∀ v ∈ F, ∀ a b, v a = v b ↔ w j a = w j b)
    (h Q D B H : ℕ) (hP : ∀ p ∈ P j, p.Prime)
    (hV : 0 < primeHarmonicMass (P j)) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (S : Finset (EqualLabelPairs (fun i : perfect.erase cut =>
      (tupleColumnPattern w hR forward padding j).label i.val.val)))
    (hind : LinearIndependent ℝ (pairFamily (labelPairVectors
      (fun i : perfect.erase cut => (tupleColumnPattern w hR forward padding j).label i.val.val)
      (fun i => formalDeparture
        (columnNatLabel (fun i : Fin R => (tupleColumnPattern w hR forward padding j).label i.val) hR)
        (fun t => ((tupleColumnPattern w hR forward padding j).coefficient h t : ℝ)) i.val.val)) S))
    (base : (patternClasses (w j) → P j) → ℤ)
    (hlit : ∀ x, patternResample (w j) x ∈ F → ∀ i ∈ perfect,
      ((x (patternCoordinate (w j) i)).val : ℤ) ∣ base x + wordDisplacement h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take i.val)) :
    (∑ v ∈ F, ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹) ≤
      primeHarmonicMass (P j) ^ (univ.image (w j)).card *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ S.card) := by
  have hs := tuple_selected_pairs_observed w hR forward padding j h perfect cut S hind
  have hb := tuple_column_high_rank_sum (ρ := S) w hR forward padding j F hpattern
    h Q D B H hP hV hH hlo hbound hq hd
    (fun p => p.val.val.2.1.val.val) (fun p => p.val.val.2.2.val.val)
    (fun p => patternCoordinate (w j) p.val.val.2.1.val)
    (fun p => Nat.le_of_lt p.val.val.2.1.val.isLt)
    (fun p => Nat.le_of_lt p.val.val.2.2.val.isLt) hs base
    (fun x hx p => hlit x hx _ (mem_erase.mp p.val.val.2.1.property).2) ?_
  · simpa only [Fintype.card_coe] using hb
  · intro x hx p
    have hew : w j p.val.val.2.1.val = w j p.val.val.2.2.val :=
      (tupleColumnPattern_label w hR forward padding j _).symm.trans
        ((p.val.property.1.trans p.val.property.2.symm).trans
          (tupleColumnPattern_label w hR forward padding j _))
    have hec : patternCoordinate (w j) p.val.val.2.1.val =
        patternCoordinate (w j) p.val.val.2.2.val := Subtype.ext hew
    rw [hec]
    exact hlit x hx _ (mem_erase.mp p.val.val.2.2.property).2

theorem tuple_not_low_rank_reciprocal_sum {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (F : Finset (Fin R → P j))
    (hpattern : ∀ v ∈ F, ∀ a b, v a = v b ↔ w j a = w j b)
    (h Q D B H : ℕ) (hP : ∀ p ∈ P j, p.Prime)
    (hV : 0 < primeHarmonicMass (P j)) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R) (r : ℕ)
    (hrank : ¬ColumnLowRank (tupleColumnPattern w hR forward padding j) hR h perfect cut r)
    (base : (patternClasses (w j) → P j) → ℤ)
    (hlit : ∀ x, patternResample (w j) x ∈ F → ∀ i ∈ perfect,
      ((x (patternCoordinate (w j) i)).val : ℤ) ∣ base x + wordDisplacement h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take i.val)) :
    (∑ v ∈ F, ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹) ≤
      primeHarmonicMass (P j) ^ (univ.image (w j)).card *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r) := by
  simp only [ColumnLowRank, not_forall, not_not] at hrank
  obtain ⟨S, hS, hind⟩ := hrank
  have hb := tuple_selected_pairs_reciprocal_sum w hR forward padding j F hpattern
    h Q D B H hP hV hH hlo hbound hq hd perfect cut S hind base hlit
  cases hS
  exact hb

end TwoPointCorrelations
end MWalksTupleRankWitness

section MWalksTupleRankCoordinate
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem tuple_rank_coordinate_sum {J R : ℕ} (P : Fin J → Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J R P)) (w : ColumnPrimeAssignment J R P)
    (j : Fin J)
    (hpattern : ∀ v ∈ F, ∀ a b, v j a = v j b ↔ w j a = w j b)
    (hR : 0 < R) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (h Q D B H r : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, p.Prime) (hV : 0 < primeHarmonicMass (P j))
    (hVU : primeHarmonicMass (P j) ≤ U) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ¬ColumnLowRank (tupleColumnPattern w hR forward padding j) hR h perfect cut r)
    (base : ColumnPrimeAssignment J R P → ℤ)
    (hlit : ∀ v ∈ F, ∀ i ∈ perfect, ((v j i).val : ℤ) ∣ base v +
      wordDisplacement h ((columnTupleWord v forward padding).take i.val)) :
    (∑ v ∈ (F.filter (fun v => outsideCoordinate j v = outsideCoordinate j w)).image
        (fun v => v j), ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹) ≤
      U ^ R * Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
        (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r) := by
  let G := (F.filter (fun z => outsideCoordinate j z = outsideCoordinate j w)).image (fun z => z j)
  have hupdate (v : Fin R → P j) (hv : v ∈ G) : Function.update w j v ∈ F := by
    obtain ⟨z, hz, hzv⟩ := mem_image.mp hv
    have he := update_eq_of_outside_eq j w z (mem_filter.mp hz).2.symm
    rw [hzv] at he
    rw [he]
    exact (mem_filter.mp hz).1
  have hp : ∀ v ∈ G, ∀ a b, v a = v b ↔ w j a = w j b := by
    intro v hv a b
    have ht := hpattern (Function.update w j v) (hupdate v hv) a b
    simpa only [Function.update_self] using ht
  have htest : ∀ y, patternResample (w j) y ∈ G → ∀ i ∈ perfect,
      ((y (patternCoordinate (w j) i)).val : ℤ) ∣
        base (Function.update w j (patternResample (w j) y)) +
          wordDisplacement h
            ((columnTupleWord (Function.update w j (patternResample (w j) y)) forward padding).take i.val) := by
    intro y hy i hi
    have hl := hlit _ (hupdate _ hy) i hi
    simpa only [Function.update_self, patternResample] using hl
  have hb := tuple_not_low_rank_reciprocal_sum w hR forward padding j G hp
    h Q D B H hP hV hH hlo hbound hq hd perfect cut r hrank
    (fun y => base (Function.update w j (patternResample (w j) y))) htest
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ hV.le hVU _).trans
    (pow_le_pow_right₀ hU (by
      simpa using (card_image_le (s := (univ : Finset (Fin R))) (f := w j))))

end TwoPointCorrelations
end MWalksTupleRankCoordinate

section MWalksTupleRankFiberSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem same_column_patterns_high_rank_sum {J R : ℕ} (P : Fin J → Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J R P)) (template : ColumnPrimeAssignment J R P)
    (hpattern : ∀ w ∈ F, ∀ j i k, w j i = w j k ↔ template j i = template j k)
    (hR : 0 < R) (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (h Q D B H r : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, p.Prime) (hV : 0 < primeHarmonicMass (P j))
    (hVU : primeHarmonicMass (P j) ≤ U) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ w ∈ F, ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ∀ w ∈ F,
      ¬ColumnLowRank (tupleColumnPattern w hR forward padding j) hR h perfect cut r)
    (base : ColumnPrimeAssignment J R P → ℤ)
    (hlit : ∀ w ∈ F, ∀ i ∈ perfect, ((w j i).val : ℤ) ∣ base w +
      wordDisplacement h ((columnTupleWord w forward padding).take i.val)) :
    (∑ w ∈ F, columnReciprocalWeight w) ≤
      (U ^ R * Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
        (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)) *
      ∏ l : {l : Fin J // l ≠ j},
        primeHarmonicMass (P l.val) ^ (univ.image (template l.val)).card := by
  let weight (l : Fin J) (v : Fin R → P l) : ℝ :=
    ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹
  let saving := Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
    (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)
  have hw : ∀ l v, 0 ≤ weight l v := by intros; dsimp [weight]; positivity
  have hfiber : ∀ x ∈ F.image (outsideCoordinate j),
      (∑ v ∈ (F.filter (fun w => outsideCoordinate j w = x)).image (fun w => w j),
        weight j v) ≤ U ^ R * saving := by
    intro x hx
    obtain ⟨w, hwF, rfl⟩ := mem_image.mp hx
    exact tuple_rank_coordinate_sum P F w j
      (fun v hv a b => (hpattern v hv j a b).trans (hpattern w hwF j a b).symm)
      hR forward padding h Q D B H r U hU hP hV hVU hH hlo hbound hq
      (hd w hwF) perfect cut (hrank w hwF) base hlit
  have hout := same_family_patterns_reciprocal_sum (fun l : {l : Fin J // l ≠ j} => P l.val)
    (F.image (outsideCoordinate j)) (outsideCoordinate j template) (by
      intro x hx l a b
      obtain ⟨w, hwF, rfl⟩ := mem_image.mp hx
      exact hpattern w hwF l.val a b)
  have hb := coordinate_fiber_sum_bound F j weight hw (U ^ R * saving) hfiber
  change (∑ w ∈ F, columnReciprocalWeight w) ≤
    (U ^ R * saving) * ∑ x ∈ F.image (outsideCoordinate j),
      ∏ l : {l : Fin J // l ≠ j}, ∏ p ∈ univ.image (x l), (p.val : ℝ)⁻¹ at hb
  have hn : 0 ≤ U ^ R * saving :=
    mul_nonneg (pow_nonneg (by linarith) _) (Real.sqrt_nonneg _)
  exact hb.trans (mul_le_mul_of_nonneg_left hout hn)

end TwoPointCorrelations
end MWalksTupleRankFiberSum

section MWalksHighRankFixedPadding
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma outside_column_mass_bound {J R : ℕ} (P : Fin J → Finset ℕ)
    (template : ColumnPrimeAssignment J R P) (j : Fin J) (U s : ℝ)
    (hU : 1 ≤ U) (hs : 0 ≤ s) (hmass : ∀ l, primeHarmonicMass (P l) ≤ U) :
    (U ^ R * s) * (∏ l : {l : Fin J // l ≠ j},
      primeHarmonicMass (P l.val) ^ (univ.image (template l.val)).card) ≤
        U ^ (R * J) * s := by
  have hp : (∏ l : {l : Fin J // l ≠ j},
      primeHarmonicMass (P l.val) ^ (univ.image (template l.val)).card) ≤
      ∏ _l : {l : Fin J // l ≠ j}, U ^ R := by
    apply prod_le_prod₀
    · intro l _
      exact pow_nonneg (by unfold primeHarmonicMass; positivity) _
    · intro l _
      exact (pow_le_pow_left₀ (by unfold primeHarmonicMass; positivity) (hmass l.val) _).trans
        (pow_le_pow_right₀ hU (by
          simpa using (card_image_le (s := (univ : Finset (Fin R))) (f := template l.val))))
  calc
    _ ≤ (U ^ R * s) * ∏ _l : {l : Fin J // l ≠ j}, U ^ R :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (pow_nonneg (by linarith) _) hs)
    _ = (∏ _l : Fin J, U ^ R) * s := by
      rw [← prod_subtype (univ.erase j) (by simp) (fun _ => U ^ R)]
      rw [← mul_prod_erase univ (fun _ : Fin J => U ^ R) (mem_univ j)]
      ring
    _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]

theorem high_rank_fixed_padding_sum {J R : ℕ} (P : Fin J → Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J R P))
    (hR : 0 < R) (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (h Q D B H r : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, p.Prime) (hV : 0 < primeHarmonicMass (P j))
    (hmass : ∀ l, primeHarmonicMass (P l) ≤ U) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ w ∈ F, ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ∀ w ∈ F,
      ¬ColumnLowRank (tupleColumnPattern w hR forward padding j) hR h perfect cut r)
    (base : ColumnPrimeAssignment J R P → ℤ)
    (hlit : ∀ w ∈ F, ∀ i ∈ perfect, ((w j i).val : ℤ) ∣ base w +
      wordDisplacement h ((columnTupleWord w forward padding).take i.val)) :
    (∑ w ∈ F, columnReciprocalWeight w) ≤
      (Fintype.card (CrudeColumnPatternCode J R) : ℝ) * U ^ (R * J) *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r) := by
  let fiber (c : CrudeColumnPatternCode J R) := F.filter (fun w =>
    ∀ l i k, decodeCrudeColumnPattern c l i k = decide (w l i = w l k))
  let saving := Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
    (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)
  have hsum : (∑ w ∈ F, columnReciprocalWeight w) ≤
      ∑ c, ∑ w ∈ fiber c, columnReciprocalWeight w := by
    calc
      _ ≤ ∑ w ∈ F, ∑ c : CrudeColumnPatternCode J R,
          if ∀ l i k, decodeCrudeColumnPattern c l i k = decide (w l i = w l k)
            then columnReciprocalWeight w else 0 := by
        apply sum_le_sum
        intro w hw
        obtain ⟨c, hc⟩ := crude_column_pattern_cover w
        have hs := single_le_sum (s := (univ : Finset (CrudeColumnPatternCode J R)))
          (f := fun d => if ∀ l i k, decodeCrudeColumnPattern d l i k = decide (w l i = w l k)
            then columnReciprocalWeight w else 0)
          (fun d _ => ite_nonneg (columnReciprocalWeight_nonneg _) le_rfl) (mem_univ c)
        simpa only [ite_eq_left hc] using hs
      _ = _ := by rw [sum_comm]; simp only [fiber, sum_filter]
  have hfiber (c : CrudeColumnPatternCode J R) :
      (∑ w ∈ fiber c, columnReciprocalWeight w) ≤ U ^ (R * J) * saving := by
    by_cases he : (fiber c).Nonempty
    · obtain ⟨v, hv⟩ := he
      have hp : ∀ w ∈ fiber c, ∀ l i k, w l i = w l k ↔ v l i = v l k := by
        intro w hw l i k
        exact decide_eq_decide.mp (((mem_filter.mp hw).2 l i k).symm.trans
          ((mem_filter.mp hv).2 l i k))
      have hb := same_column_patterns_high_rank_sum P (fiber c) v hp hR forward padding j
        h Q D B H r U hU hP hV (hmass j) hH hlo hbound hq
        (fun w hw => hd w (mem_filter.mp hw).1) perfect cut
        (fun w hw => hrank w (mem_filter.mp hw).1) base
        (fun w hw => hlit w (mem_filter.mp hw).1)
      exact hb.trans (outside_column_mass_bound P v j U saving hU (Real.sqrt_nonneg _) hmass)
    · simp only [not_nonempty_iff_eq_empty.mp he, sum_empty]
      exact mul_nonneg (pow_nonneg (by linarith) _) (Real.sqrt_nonneg _)
  apply hsum.trans
  calc
    _ ≤ ∑ _c : CrudeColumnPatternCode J R, U ^ (R * J) * saving :=
      sum_le_sum (fun c _ => hfiber c)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end TwoPointCorrelations
end MWalksHighRankFixedPadding

section MWalksHighRankPaddingSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma weighted_pair_second_fiber_sum_le {I Q : Type*} [DecidableEq I] [DecidableEq Q]
    (F : Finset (I × Q)) (b : Q → ℝ) (c : I → ℝ) (K : ℝ)
    (hb : ∀ q, 0 ≤ b q)
    (hfiber : ∀ q ∈ F.image Prod.snd,
      (∑ i ∈ (F.filter (fun a => a.2 = q)).image Prod.fst, c i) ≤ K) :
    (∑ a ∈ F, c a.1 * b a.2) ≤ K * ∑ q ∈ F.image Prod.snd, b q := by
  rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem Prod.snd ha)
    (fun a : I × Q => c a.1 * b a.2), mul_sum]
  apply sum_le_sum
  intro q hq
  let S := F.filter (fun a => a.2 = q)
  have hinj : Set.InjOn (Prod.fst : I × Q → I) S := by
    intro a ha d hd he
    exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hd).2.symm)
  calc
    _ = (∑ i ∈ S.image Prod.fst, c i) * b q := by
      rw [sum_mul, sum_image hinj]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ ≤ K * b q := mul_le_mul_of_nonneg_right (hfiber q hq) (hb q)

theorem high_rank_column_padding_sum {J R : ℕ} (P : Fin J → Finset ℕ) (Qp : Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J R P × (Fin R → ℕ)))
    (hR : 0 < R) (forward : Fin R → Bool) (j : Fin J)
    (h Q D B H r M : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, p.Prime) (hV : 0 < primeHarmonicMass (P j))
    (hmass : ∀ l, primeHarmonicMass (P l) ≤ U) (hQmass : primeHarmonicMass Qp ≤ U)
    (hH : 0 < H) (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ a ∈ F, ∀ i, a.2 i ≤ Q)
    (hd : ∀ a ∈ F, ∀ i, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D)
    (hsq : ∀ a ∈ F, ∀ i, Squarefree (a.2 i))
    (hpool : ∀ a ∈ F, ∀ i, (a.2 i).primeFactors ⊆ Qp)
    (hcount : ∀ a ∈ F, ∀ i, (a.2 i).primeFactors.card ≤ M)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ∀ a ∈ F,
      ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j) hR h perfect cut r)
    (base : ColumnPrimeAssignment J R P → (Fin R → ℕ) → ℤ)
    (hlit : ∀ a ∈ F, ∀ i ∈ perfect, ((a.1 j i).val : ℤ) ∣ base a.1 a.2 +
      wordDisplacement h ((columnTupleWord a.1 forward a.2).take i.val)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 *
      ∏ p ∈ paddingPrimeSupport a.2, (p : ℝ)⁻¹) ≤
      ((Fintype.card (CrudeColumnPatternCode J R) : ℝ) * U ^ (R * J) *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)) *
      ((∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ (R * M)) := by
  let K := (Fintype.card (CrudeColumnPatternCode J R) : ℝ) * U ^ (R * J) *
    Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
      (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfiber (q : Fin R → ℕ) (hqF : q ∈ F.image Prod.snd) :
      (∑ w ∈ (F.filter (fun a => a.2 = q)).image Prod.fst, columnReciprocalWeight w) ≤ K := by
    let G := (F.filter (fun a => a.2 = q)).image Prod.fst
    have hmem (w : ColumnPrimeAssignment J R P) (hw : w ∈ G) : (w, q) ∈ F := by
      obtain ⟨a, ha, haw⟩ := mem_image.mp hw
      have he : a = (w, q) := Prod.ext haw (mem_filter.mp ha).2
      exact he ▸ (mem_filter.mp ha).1
    obtain ⟨a, ha, haq⟩ := mem_image.mp hqF
    have hq' : ∀ i, q i ≤ Q := by simpa only [haq] using hq a ha
    exact high_rank_fixed_padding_sum P G hR forward q j h Q D B H r U hU
      hP hV hmass hH hlo hbound hq'
      (fun w hw => hd (w, q) (hmem w hw)) perfect cut
      (fun w hw => hrank (w, q) (hmem w hw)) (fun w => base w q)
      (fun w hw => hlit (w, q) (hmem w hw))
  have hpad := padding_catalog_reciprocal_sum R M Qp (F.image Prod.snd) U hU hQmass
    (by intro q hqF; obtain ⟨a, ha, rfl⟩ := mem_image.mp hqF; exact hsq a ha)
    (by intro q hqF; obtain ⟨a, ha, rfl⟩ := mem_image.mp hqF; exact hpool a ha)
    (by intro q hqF; obtain ⟨a, ha, rfl⟩ := mem_image.mp hqF; exact hcount a ha)
  have hb := weighted_pair_second_fiber_sum_le F
    (fun q => ∏ p ∈ paddingPrimeSupport q, (p : ℝ)⁻¹)
    columnReciprocalWeight K (fun _ => by positivity) hfiber
  exact hb.trans (mul_le_mul_of_nonneg_left hpad hK)

end TwoPointCorrelations
end MWalksHighRankPaddingSum

section MWalksHighRankCatalogCost
namespace TwoPointCorrelations

open Finset

theorem column_padding_catalog_cost_exp_bound (J R M : ℕ) (L Cj Cm U : ℝ)
    (hR : 1 ≤ R) (hL : 0 < L) (hlog : 1 ≤ Real.log L)
    (hJ : (J : ℝ) ≤ Cj * Real.log L) (hM : (M : ℝ) ≤ Cm * Real.log L)
    (hT : ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hU : 1 ≤ U) (hUP : U ≤ L ^ (2 : ℕ)) :
    ((Fintype.card (CrudeColumnPatternCode J R) : ℝ) * U ^ (R * J)) *
      ((∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) *
        U ^ (R * M)) ≤
      Real.exp ((3 + 7 * Cm + 4 * Cj) * R * (Real.log L) ^ 2) := by
  have hc := crude_column_pattern_count_bound J R L Cj hL hJ hRpoly
  have hp : U ^ (R * J) ≤ Real.exp (2 * Cj * R * (Real.log L) ^ 2) := by
    calc
      _ ≤ (L ^ (2 : ℕ)) ^ (R * J) := pow_le_pow_left₀ (by linarith) hUP _
      _ = Real.exp (((R * J : ℕ) : ℝ) * (2 * Real.log L)) := by
        rw [Real.exp_nat_mul]
        congr 1
        rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
          Real.exp_add, Real.exp_log hL]
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_left hJ
          (show 0 ≤ 2 * R * Real.log L by positivity)
        push_cast
        nlinarith
  have hslots : ((R * M : ℕ) : ℝ) ≤ Cm * R * Real.log L := by
    have hm := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    push_cast
    nlinarith
  have hpad := crude_numerical_cost_exp_bound R (R * M) 2 L Cm U hR hL hlog
    hslots hT hRpoly hU hUP
  calc
    _ ≤ (Real.exp (2 * Cj * R * (Real.log L) ^ 2) *
        Real.exp (2 * Cj * R * (Real.log L) ^ 2)) *
        Real.exp ((3 + 5 * Cm + 2 * Cm) * R * (Real.log L) ^ 2) := by
      exact mul_le_mul (mul_le_mul hc hp (by positivity) (Real.exp_pos _).le)
        hpad (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end TwoPointCorrelations
end MWalksHighRankCatalogCost

section MWalksHighRankActualDecay
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_actual_high_rank_decay (h : ℕ) (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (J R M Q D B H : ℕ) (P : Fin J → Finset ℕ) (Qp : Finset ℕ)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → ℕ)))
      (forward : Fin R → Bool) (j : Fin J) (perfect : Finset (Fin R)) (cut : Fin R)
      (base : ColumnPrimeAssignment J R P → (Fin R → ℕ) → ℤ)
      (weight : ColumnPrimeAssignment J R P × (Fin R → ℕ) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, primeHarmonicMass (P l) ≤ L ^ (2 : ℕ)) →
      primeHarmonicMass Qp ≤ L ^ (2 : ℕ) → 1 ≤ primeHarmonicMass (P j) →
      (∀ p ∈ P j, p.Prime) → (∀ p ∈ P j, H ≤ p) → (∀ p ∈ P j, p ≤ B) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (B : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, a.2 i ≤ Q) →
      (∀ a ∈ F, ∀ i, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ∀ i, Squarefree (a.2 i)) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors ⊆ Qp) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors.card ≤ M) →
      (∀ a ∈ F, ¬ColumnLowRank (tupleColumnPattern a.1 (by omega) forward a.2 j)
        (by change 0 < R; omega) h perfect cut ⌊L ^ (1 / 50 : ℝ)⌋₊) →
      (∀ a ∈ F, ∀ i ∈ perfect, ((a.1 j i).val : ℤ) ∣ base a.1 a.2 +
        wordDisplacement h ((columnTupleWord a.1 forward a.2).take i.val)) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∀ a ∈ F, weight a ≤ W) →
      (∑ a ∈ F, weight a * columnReciprocalWeight a.1 *
        ∏ p ∈ paddingPrimeSupport a.2, (p : ℝ)⁻¹) ≤
          Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  let K := Cw + 2 * (3 + 7 * Cm + 4 * Cj) + 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK2 : 2 ≤ K := by dsimp [K]; linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_rank_floor_bounds, eventually_column_minor_size_exp h,
    eventually_rank_log_budget 105 (by norm_num),
    eventually_high_rank_total K hK] with L hL hlog hr hminor hlogminor hdecay
  intro J R M Q D B H P Qp F forward j perfect cut base weight W
    hR hRL hJ hM hT hRp hmass hQmass hV hprime hlo hB hQ hD hBexp hH
    hq hd hsq hpool hcount hrank hlit hW hWexp hweight
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hU : 1 ≤ L ^ (2 : ℕ) := one_le_pow₀ hL
  have hHp : (0 : ℝ) < H := (Real.exp_pos _).trans_le hH
  have hHN : 0 < H := by exact_mod_cast hHp
  let r := ⌊L ^ (1 / 50 : ℝ)⌋₊
  let saving := Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
    (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)
  let cost := W * (((Fintype.card (CrudeColumnPatternCode J R) : ℝ) * (L ^ (2 : ℕ)) ^ (R * J)) *
    ((∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) *
      (L ^ (2 : ℕ)) ^ (R * M)))
  have hc : cost ≤ Real.exp (K * L * (Real.log L) ^ 2) := by
    have hb := column_padding_catalog_cost_exp_bound J R M L Cj Cm (L ^ (2 : ℕ))
      hR hLp hlog hJ hM hT hRp hU le_rfl
    have hb' : (3 + 7 * Cm + 4 * Cj) * R * (Real.log L) ^ 2 ≤
        2 * (3 + 7 * Cm + 4 * Cj) * L * (Real.log L) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hRL
        (show 0 ≤ (3 + 7 * Cm + 4 * Cj) * (Real.log L) ^ 2 by positivity)
      nlinarith
    calc
      cost ≤ Real.exp (Cw * L * (Real.log L) ^ 2) *
          Real.exp (2 * (3 + 7 * Cm + 4 * Cj) * L * (Real.log L) ^ 2) := by
        exact mul_le_mul hWexp (hb.trans (Real.exp_le_exp.mpr hb')) (by positivity) (by positivity)
      _ = Real.exp ((K - 2) * L * (Real.log L) ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [K]
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log L)])
  have hraw := high_rank_column_padding_sum P Qp F (by omega) forward j h Q D B H r M
    (L ^ (2 : ℕ)) hU hprime (zero_lt_one.trans_le hV) hmass hQmass hHN hlo hB
    hq hd hsq hpool hcount perfect cut hrank base hlit
  have htotal : (∑ a ∈ F, weight a * columnReciprocalWeight a.1 *
      ∏ p ∈ paddingPrimeSupport a.2, (p : ℝ)⁻¹) ≤ cost * saving := by
    calc
      _ ≤ W * (∑ a ∈ F, columnReciprocalWeight a.1 *
          ∏ p ∈ paddingPrimeSupport a.2, (p : ℝ)⁻¹) := by
        rw [mul_sum]
        apply sum_le_sum
        intro a ha
        have ha' := mul_le_mul_of_nonneg_right (hweight a ha)
          (mul_nonneg (columnReciprocalWeight_nonneg a.1) (by positivity :
            0 ≤ ∏ p ∈ paddingPrimeSupport a.2, (p : ℝ)⁻¹))
        simpa only [mul_assoc] using ha'
      _ ≤ _ := by
        have hb := mul_le_mul_of_nonneg_left hraw hW
        convert hb using 1; dsimp [cost, saving]; ring
  have hm := hlogminor _ (hminor R Q D B hRL hQ hD hBexp)
  have hm' : 1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ) ≤
      Real.exp (K * Real.log L) := hm.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hK2 (by linarith)))
  exact hdecay r (2 * R * (h * Q * D) * B) (primeHarmonicMass (P j)) H cost _
    hr.1 hr.2 hV hH hm' (by dsimp [cost]; positivity) hc htotal

end TwoPointCorrelations
end MWalksHighRankActualDecay

section MWalksTupleSlice
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma indexed_prime_product_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i j, j ≠ i → Disjoint (P i) (P j)) :
    Function.Injective (fun x : (i : ι) → P i => ∏ i, (x i).val) := by
  intro x y he
  change (∏ i, (x i).val) = ∏ i, (y i).val at he
  funext i
  apply Subtype.ext
  have hp := hprime i _ (x i).property
  have hd : (x i).val ∣ ∏ j, (y j).val := by
    rw [← he]
    exact dvd_prod_of_mem (fun j => (x j).val) (mem_univ i)
  obtain ⟨j, _, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun j => (y j).val)).mp hd
  have hv : (x i).val = (y j).val :=
    (Nat.prime_dvd_prime_iff_eq hp (hprime j _ (y j).property)).mp hdiv
  have hij : i = j := by
    by_contra hne
    exact disjoint_left.mp (hdisjoint i j (Ne.symm hne)) (x i).property
      (hv.symm ▸ (y j).property)
  subst j
  exact hv

noncomputable def primeTupleSlice {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J)) :
    Finset ℕ := univ.image (fun x : (i : I) → P i => ∏ i, (x i).val)

lemma primeTupleSlice_injective {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i j, j ≠ i → Disjoint (P i) (P j)) :
    Function.Injective (fun x : (i : I) → P i => ∏ i, (x i).val) :=
  indexed_prime_product_injective _ (fun i => hprime i)
    (fun i j hne => hdisjoint i j (fun he => hne (Subtype.ext he)))

lemma primeTupleSlice_mass {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i j, j ≠ i → Disjoint (P i) (P j)) :
    (∑ z ∈ primeTupleSlice P I, 1 / (z : ℝ)) = ∏ i : I, primeHarmonicMass (P i) := by
  rw [primeTupleSlice, sum_image]
  · calc
      _ = ∑ x : (i : I) → P i, ∏ i, ((x i).val : ℝ)⁻¹ := by
        apply sum_congr rfl
        intro x _
        simp only [Nat.cast_prod, one_div, prod_inv_distrib]
      _ = _ := by
        simpa only [primeHarmonicMass] using
          (Fintype.prod_sum (fun i : I => fun p : P i => (p.val : ℝ)⁻¹)).symm
  · exact fun x _ y _ he => primeTupleSlice_injective P I hprime hdisjoint he

lemma primeTupleSlice_pos {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime) {z : ℕ} (hz : z ∈ primeTupleSlice P I) :
    0 < z := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  exact prod_pos (fun i _ => (hprime i _ (x i).property).pos)

lemma primeTupleSlice_lower {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime) (H : ℝ)
    (hlarge : ∀ i, ∀ p ∈ P i, H ≤ (p : ℝ)) (hne : I.Nonempty)
    {z : ℕ} (hz : z ∈ primeTupleSlice P I) : H ≤ (z : ℝ) := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  obtain ⟨i, hi⟩ := hne
  have hp : (x ⟨i, hi⟩).val ≤ ∏ j, (x j).val :=
    Nat.le_of_dvd (prod_pos (fun j _ => (hprime j _ (x j).property).pos))
      (dvd_prod_of_mem (fun j : I => (x j).val) (mem_univ (⟨i, hi⟩ : I)))
  exact (hlarge i _ (x ⟨i, hi⟩).property).trans (by exact_mod_cast hp)

lemma primeTupleSlice_split_sum {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i j, j ≠ i → Disjoint (P i) (P j)) (F : ℕ → ℕ → ℂ) :
    (∑ x : (j : Fin J) → P j,
      F (∏ j : {j // j ∉ I}, (x j).val) (∏ i : I, (x i).val)) =
      ∑ y : (j : {j // j ∉ I}) → P j, ∑ z ∈ primeTupleSlice P I,
        F (∏ j, (y j).val) z := by
  let e := Equiv.piEquivPiSubtypeProd (fun j : Fin J => j ∈ I) (fun j => P j)
  calc
    _ = ∑ xy : ((i : I) → P i) × ((j : {j // j ∉ I}) → P j),
        F (∏ j, (xy.2 j).val) (∏ i, (xy.1 i).val) := by
      simpa only [e, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_mk] using
        (e.sum_comp (fun xy => F (∏ j, (xy.2 j).val) (∏ i, (xy.1 i).val)))
    _ = ∑ y : (j : {j // j ∉ I}) → P j, ∑ x : (i : I) → P i,
        F (∏ j, (y j).val) (∏ i, (x i).val) := by
      rw [Fintype.sum_prod_type, sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro y _
      rw [primeTupleSlice, sum_image]
      exact fun x _ y _ he => primeTupleSlice_injective P I hprime hdisjoint he

end TwoPointCorrelations
end MWalksTupleSlice

section MWalksTupleSliceSupport
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma prime_dvd_primeTupleSlice {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime) {z p : ℕ}
    (hz : z ∈ primeTupleSlice P I) (hp : p.Prime) (hd : p ∣ z) :
    ∃ i ∈ I, p ∈ P i := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff (fun i : I => (x i).val)).mp hd
  have he : p = (x i).val := (Nat.prime_dvd_prime_iff_eq hp
    (hprime i _ (x i).property)).mp hi
  exact ⟨i, i.property, he.symm ▸ (x i).property⟩

lemma primeTupleSlice_avoids {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime) (y : ℝ) (hy : 0 ≤ y)
    (hlarge : ∀ i, ∀ p ∈ P i, y < (p : ℝ)) {z : ℕ}
    (hz : z ∈ primeTupleSlice P I) : avoidsPrimeSet (sievePrimesUpTo y) z := by
  intro p hp hd
  obtain ⟨i, _, hi⟩ := prime_dvd_primeTupleSlice P I hprime hz
    (sievePrimesUpTo_prime y p hp) hd
  exact (not_lt_of_ge (sievePrimesUpTo_le y hy p hp)) (hlarge i p hi)

lemma primeTupleSlice_le_full_bound {J : ℕ} (P : Fin J → Finset ℕ)
    (I : Finset (Fin J)) (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hne : ∀ i, (P i).Nonempty) (B : ℝ)
    (hB : ∀ d ∈ primeTupleDivisors P, (d : ℝ) ≤ B)
    {z : ℕ} (hz : z ∈ primeTupleSlice P I) : (z : ℝ) ≤ B := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  let x' : (j : Fin J) → P j := fun j =>
    if hj : j ∈ I then x ⟨j, hj⟩ else ⟨(hne j).choose, (hne j).choose_spec⟩
  have he : (∏ i : I, (x i).val) = ∏ i : I, (x' i).val := by
    apply prod_congr rfl
    intro i _
    simp only [x', dite_eq_left i.property]
  have hd : (∏ i : I, (x i).val) ∣ ∏ j, (x' j).val := by
    rw [he, prod_coe_sort I (fun j : Fin J => (x' j).val)]
    exact prod_dvd_prod_of_subset I univ (fun j => (x' j).val) (subset_univ I)
  have hpos : 0 < ∏ j, (x' j).val := prod_pos fun j _ => (hprime j _ (x' j).property).pos
  have hle : (∏ i : I, (x i).val) ≤ ∏ j, (x' j).val := Nat.le_of_dvd hpos hd
  exact (show ((∏ i : I, (x i).val : ℕ) : ℝ) ≤ (∏ j, (x' j).val : ℕ) by
    exact_mod_cast hle).trans (hB _ (mem_image.mpr ⟨x', mem_univ _, rfl⟩))

lemma primeTupleSlice_mass_le_full {J : ℕ} (P : Fin J → Finset ℕ)
    (I : Finset (Fin J)) (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i j, j ≠ i → Disjoint (P i) (P j))
    (hmass : ∀ i, 1 ≤ primeHarmonicMass (P i)) :
    (∑ z ∈ primeTupleSlice P I, 1 / (z : ℝ)) ≤ ∏ i, primeHarmonicMass (P i) := by
  rw [primeTupleSlice_mass P I hprime hdisjoint,
    prod_coe_sort I (fun j : Fin J => primeHarmonicMass (P j))]
  exact prod_le_prod_of_subset_of_one_le₀ (subset_univ I)
    (fun i _ => zero_le_one.trans (hmass i)) (fun i _ _ => hmass i)

lemma retainedTuple_le_full_bound {J : ℕ} (P : Fin J → Finset ℕ)
    (I : Finset (Fin J)) (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hne : ∀ i, (P i).Nonempty) (B : ℝ)
    (hB : ∀ d ∈ primeTupleDivisors P, (d : ℝ) ≤ B)
    (y : (j : {j // j ∉ I}) → P j) : (∏ j, (y j).val : ℕ) ≤ B := by
  let x : (j : Fin J) → P j := fun j =>
    if hj : j ∉ I then y ⟨j, hj⟩ else ⟨(hne j).choose, (hne j).choose_spec⟩
  have he : (∏ j, (y j).val) = ∏ j : {j // j ∉ I}, (x j).val := by
    apply prod_congr rfl
    intro j _
    simp only [x, dite_eq_left j.property]
  have hs := (prod_subtype (p := fun j : Fin J => j ∉ I) (F := inferInstance) (univ \ I) (by simp) (fun j : Fin J => (x j).val)).symm
  have hd : (∏ j, (y j).val) ∣ ∏ j, (x j).val := by
    rw [he, hs]
    exact prod_dvd_prod_of_subset (univ \ I) univ (fun j => (x j).val) (subset_univ _)
  have hpos : 0 < ∏ j, (x j).val := prod_pos fun j _ => (hprime j _ (x j).property).pos
  have hle := Nat.le_of_dvd hpos hd
  exact (show ((∏ j, (y j).val : ℕ) : ℝ) ≤ (∏ j, (x j).val : ℕ) by
    exact_mod_cast hle).trans (hB _ (mem_image.mpr ⟨x, mem_univ _, rfl⟩))

end TwoPointCorrelations
end MWalksTupleSliceSupport

section MWalksCanonicalTupleSlices
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma retainedPrimeDivisor_coprime_of_primes (S : Finset ℕ) (l : ℕ)
    (hcop : ∀ p ∈ S, p.Coprime l) {q : ℕ} (hq : q ∈ retainedPrimeDivisors S) :
    q.Coprime l := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hq
  exact Nat.coprime_prod_left_iff.mpr (fun p hp => hcop p ((mem_powerset.mp hU) hp))

lemma centeredPrimeBands_coprime (E : Finset ℕ) (A W : ℝ) (J l : ℕ)
    (hE : ∀ p, p.Prime → p ∣ l → p ∈ E)
    (j : Fin J) {p : ℕ} (hp : p ∈ centeredPrimeBands E A W J j) : p.Coprime l := by
  have hs := centeredPrimeSupply_mem hp
  exact hs.1.coprime_iff_not_dvd.mpr (fun hd => hs.2.2.1 (hE p hs.1 hd))

lemma paddingPrimeDivisor_coprime (E : Finset ℕ) (L : ℝ) (l : ℕ)
    (hE : ∀ p, p.Prime → p ∣ l → p ∈ E)
    {q : ℕ} (hq : q ∈ retainedPrimeDivisors (paddingPrimeSupply E L)) : q.Coprime l := by
  apply retainedPrimeDivisor_coprime_of_primes _ l _ hq
  intro p hp
  exact (paddingPrimeSupply_prime hp).coprime_iff_not_dvd.mpr
    (fun hd => (mem_sdiff.mp hp).2 (hE p (paddingPrimeSupply_prime hp) hd))

lemma paddingPrimeDivisor_coprime_centered (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    {q : ℕ} (hq : q ∈ retainedPrimeDivisors (paddingPrimeSupply E L))
    (j : Fin J) {p : ℕ} (hp : p ∈ centeredPrimeBands E A W J j) : q.Coprime p := by
  apply retainedPrimeDivisor_coprime_of_primes _ p _ hq
  intro r hr
  apply (Nat.coprime_primes (paddingPrimeSupply_prime hr)
    (centeredPrimeBands_prime E A W J j p hp)).mpr
  intro he
  subst r
  exact (disjoint_left.mp (centeredPrimePool_disjoint_padding E A W L J))
    (centeredPrimeBand_subset_pool E A W J j hp) hr

lemma partial_tuple_unit (E : Finset ℕ) (A W L : ℝ) (J l : ℕ)
    (hE : ∀ p, p.Prime → p ∣ l → p ∈ E)
    (I : Finset (Fin J)) {q : ℕ} (hq : q ∈ retainedPrimeDivisors (paddingPrimeSupply E L))
    (y : (j : {j // j ∉ I}) → centeredPrimeBands E A W J j) :
    IsUnit ((q * ∏ j, (y j).val : ℕ) : ZMod l) := by
  apply (ZMod.isUnit_iff_coprime _ l).mpr
  exact Nat.coprime_mul_iff_left.mpr
    ⟨paddingPrimeDivisor_coprime E L l hE hq,
      Nat.coprime_prod_left_iff.mpr (fun j _ =>
        centeredPrimeBands_coprime E A W J l hE j (y j).property)⟩

theorem ModFiveThetaInput.eventually_canonical_tuple_slices (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      (∀ j, (P j).Nonempty) ∧
      (∀ I : Finset (Fin J), I.Nonempty → ∀ z ∈ primeTupleSlice P I,
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ Real.exp (2 * L) ∧
          avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) := by
  filter_upwards [hP.eventually_actual_prime_supplies E W hW,
    eventually_ge_atTop (2 : ℝ)] with L hs hL
  dsimp only
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := centeredPrimeBands E A W J
  have hLp : 0 < L := by linarith
  have hA : 0 < A := Real.rpow_pos_of_pos hLp _
  have hendpoint := primeSupplyScale_endpoint W L (by linarith) (by linarith)
  have hp : ∀ j, ∀ p ∈ P j, p.Prime := centeredPrimeBands_prime E A W J
  have hlarge (j : Fin J) (p : ℕ) (hp : p ∈ P j) : Real.exp A < (p : ℝ) :=
    (centeredPrimeSupply_global_bounds hA.le (by linarith) j.isLt hendpoint hp).1
  have hne (j : Fin J) : (P j).Nonempty := by
    by_contra hn
    have he : P j = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hm : W ≤ primeHarmonicMass (P j) := by
      simpa only [primeHarmonicMass_eq_sum, P, A, centeredPrimeBands] using (hs.2.2 j.val).2.1
    rw [he] at hm
    norm_num [primeHarmonicMass] at hm
    linarith
  refine ⟨hne, ?_⟩
  intro I hI z hz
  have hy : Real.exp (L ^ (99 / 100 : ℝ)) < Real.exp A := by
    apply Real.exp_lt_exp.mpr
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  refine ⟨primeTupleSlice_lower P I hp (Real.exp A) (fun j p hp => (hlarge j p hp).le) hI hz,
    primeTupleSlice_le_full_bound P I hp hne _ (fun d hd => ?_) hz,
    primeTupleSlice_avoids P I hp _ (Real.exp_pos _).le
      (fun j p hp => hy.trans (hlarge j p hp)) hz⟩
  exact (show (d : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by
    exact_mod_cast centeredPrimeTuple_upper E A W L J hA hW hendpoint hd).trans
      (Nat.floor_le (Real.exp_pos _).le)

end TwoPointCorrelations
end MWalksCanonicalTupleSlices

section MWalksTupleWordPrimeSupport
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def tuplePrimeSupport {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) : Finset ℕ :=
  univ.biUnion (fun j => (univ.image (w j)).image Subtype.val)

lemma mem_tuplePrimeSupport {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (p : ℕ) :
    p ∈ tuplePrimeSupport w ↔ ∃ j i, (w j i).val = p := by
  simp only [tuplePrimeSupport, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨j, q, ⟨i, rfl⟩, rfl⟩
    exact ⟨j, i, rfl⟩
  · rintro ⟨j, i, rfl⟩
    exact ⟨j, w j i, ⟨i, rfl⟩, rfl⟩

lemma tuplePrimeSupport_reciprocal {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (∏ p ∈ tuplePrimeSupport w, (p : ℝ)⁻¹) = columnReciprocalWeight w := by
  unfold tuplePrimeSupport columnReciprocalWeight
  rw [prod_biUnion]
  · apply prod_congr rfl
    intro j _
    rw [prod_image]
    exact fun _ _ _ _ h => Subtype.ext h
  · intro j _ l _ hjl
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    obtain ⟨b, _, hab⟩ := mem_image.mp hq
    exact disjoint_left.mp (hdisjoint j l (Ne.symm hjl)) a.property (hab ▸ b.property)

lemma tupleWord_primeSupport {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (q : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (hq : ∀ i, q i ≠ 0) :
    wordDivisorPrimeSupport (columnTupleWord w forward q) =
      tuplePrimeSupport w ∪ paddingPrimeSupport q := by
  ext p
  have ht (i : Fin R) : columnTuple w i ≠ 0 :=
    (columnTuple_squarefree w i hprime hdisjoint).ne_zero
  simp only [wordDivisorPrimeSupport, columnTupleWord, mem_biUnion, List.mem_toFinset,
    List.mem_ofFn, mem_union, mem_tuplePrimeSupport, paddingPrimeSupport, mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, hp⟩
    rw [Nat.primeFactors_mul (hq i) (ht i), mem_union] at hp
    rcases hp with hp | hp
    · exact Or.inr ⟨i, hp⟩
    · rw [columnTuple_primeFactors w i hprime hdisjoint] at hp
      obtain ⟨j, _, hj⟩ := mem_image.mp hp
      exact Or.inl ⟨j, i, hj⟩
  · rintro (⟨j, i, rfl⟩ | ⟨i, hp⟩)
    · refine ⟨⟨forward i, columnTuple w i, q i⟩, ⟨i, rfl⟩, ?_⟩
      rw [Nat.primeFactors_mul (hq i) (ht i), mem_union]
      apply Or.inr
      rw [columnTuple_primeFactors w i hprime hdisjoint]
      exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
    · refine ⟨⟨forward i, columnTuple w i, q i⟩, ⟨i, rfl⟩, ?_⟩
      rw [Nat.primeFactors_mul (hq i) (ht i), mem_union]
      exact Or.inl hp

lemma tupleWord_reciprocal {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (q : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (hq : ∀ i, q i ≠ 0)
    (hsep : Disjoint (tuplePrimeSupport w) (paddingPrimeSupport q)) :
    columnReciprocalWeight w * (∏ p ∈ paddingPrimeSupport q, (p : ℝ)⁻¹) =
      ∏ p ∈ wordDivisorPrimeSupport (columnTupleWord w forward q), (p : ℝ)⁻¹ := by
  rw [tupleWord_primeSupport w forward q hprime hdisjoint hq, prod_union hsep,
    tuplePrimeSupport_reciprocal w hdisjoint]

theorem columnTupleWord_injective {J R : ℕ} {P : Fin J → Finset ℕ}
    (forward : Fin R → Bool) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun a : ColumnPrimeAssignment J R P × (Fin R → ℕ) =>
      columnTupleWord a.1 forward a.2) := by
  intro a b hab
  have hsteps := List.ofFn_injective hab
  apply Prod.ext
  · funext j i
    have htuple := congrArg SignedStep.tuple (congrFun hsteps i)
    have hvalues := primeTuple_injective hprime hdisjoint htuple
    exact congrFun hvalues j
  · funext i
    exact congrArg SignedStep.padding (congrFun hsteps i)

end TwoPointCorrelations
end MWalksTupleWordPrimeSupport

section MBoundsTraceCatalogMaps
namespace TwoPointCorrelations

open Finset
open scoped Classical

def columnNatCode {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (a : ColumnPrimeAssignment J R P × (Fin R → Q)) :
    ColumnPrimeAssignment J R P × (Fin R → ℕ) :=
  (a.1, fun i => (a.2 i).val)

lemma columnNatCode_injective {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ} :
    Function.Injective (columnNatCode (P := P) (Q := Q) (R := R)) := by
  intro a b hab
  dsimp only [columnNatCode] at hab
  apply Prod.ext
  · exact congrArg (@Prod.fst (ColumnPrimeAssignment J R P) (Fin R → ℕ)) hab
  · funext i
    exact Subtype.ext (congrFun
      (congrArg (@Prod.snd (ColumnPrimeAssignment J R P) (Fin R → ℕ)) hab) i)

def columnStepCode {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (forward : Fin R → Bool) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) :
    Fin R → SignedStep :=
  fun i => ⟨forward i, columnTuple a.1 i, (a.2 i).val⟩

lemma columnStepCode_word {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (forward : Fin R → Bool) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) :
    List.ofFn (columnStepCode forward a) =
      columnTupleWord a.1 forward (fun i => (a.2 i).val) := rfl

lemma columnStepCode_injective {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (forward : Fin R → Bool) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (columnStepCode (P := P) (Q := Q) forward) := by
  intro a b hab
  apply columnNatCode_injective
  apply columnTupleWord_injective forward hprime hdisjoint
  exact congrArg List.ofFn hab

lemma largeUnlitCatalog_sum {R J : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Finset (Fin R → SignedStep))
    (label : (Fin R → SignedStep) → Fin R × Fin J → ι) (L : ℝ) (hL : 0 ≤ L)
    (term : (Fin R → SignedStep) → Finset (Fin R × Fin J) → ℝ) :
    (∑ a ∈ largeUnlitCatalog F label L, term a.1 a.2) =
      ∑ w ∈ F, ∑ U ∈ (nonsingletonSlots (label w)).powerset.filter
        (fun U => ⌊L ^ (1 / 50 : ℝ)⌋₊ < U.card), term w U := by
  rw [largeUnlitCatalog, sum_sigma]
  apply sum_congr rfl
  intro w _
  apply sum_congr
  · ext U
    simp only [mem_filter, Nat.floor_lt (Real.rpow_nonneg hL _)]
  · intro U _
    rfl

lemma trace_sum_image {α β : Type*} (F : Finset α) (encode : α → β)
    (hinj : Function.Injective encode) (decode : β → α)
    (hdecode : ∀ a ∈ F, decode (encode a) = a) (term : α → ℝ) :
    (∑ b ∈ F.image encode, term (decode b)) = ∑ a ∈ F, term a := by
  rw [sum_image (fun _ _ _ _ h => hinj h)]
  apply sum_congr rfl
  intro a ha
  rw [hdecode a ha]

end TwoPointCorrelations
end MBoundsTraceCatalogMaps

end DyadicChowlaOai007
