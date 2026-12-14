import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Lem32
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Lem36
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Wrap.ExciseS
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.Defs

/-!
# Block 1 (`Excise127Stmt`): expansion and excision for Corollary 12.7

Proves `KcShiftCor127.excise127 : KcShiftCor127.Excise127Stmt` in the full Corollary 12.7
regime (`0 < δ ≤ 1/2`, `0 < ε₁ ≤ δ`, `|N| ≤ x^(3/5)`, `ζβ ∈ {0, ζ}`):
`‖QYR - QmajYR - SminPrimR‖ ≤ C₀ * VmassR² * (M₁ * M₂) * Y * (log x)^(-E)`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftCor127

open KcShiftTII KcShiftTII.C2Red KcShiftSharp KcShiftReg

open Classical

/-! ## Section 1: Basic `AYR` / `VmassR` helpers and `data_setup127` -/

private lemma AYR_subset_AY127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} {Y : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x) (hY : 1 ≤ Y) :
    AYR x N k lam Y ⊆ AY x N k lam Y := by
  intro a ha
  obtain ⟨haI, haR⟩ := Finset.mem_filter.mp ha
  have ha1 : 1 ≤ a := le_trans hY (Finset.mem_Icc.mp haI).1
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
  exact Finset.mem_filter.mpr ⟨haI, ((inAR_iff_inA_coprime hdisj ha1).mp haR).1⟩

private lemma AYR_coprime_N127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} {Y a : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x) (hY : 1 ≤ Y)
    (ha : a ∈ AYR x N k lam Y) : Nat.Coprime a N.natAbs := by
  obtain ⟨haI, haR⟩ := Finset.mem_filter.mp ha
  have ha1 : 1 ≤ a := le_trans hY (Finset.mem_Icc.mp haI).1
  exact coprime_of_inAR (fun i j hij => markSetR_disjoint hF hB0 hL1 hij) haR ha1

private lemma VmassR_sq_lower127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hx : 3 ≤ x) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    (hF : Family x k lam B₀ θ₂) (hB0 : 4 ≤ B₀) (hL20 : Real.exp 20 ≤ Real.log x)
    (hL30 : 30 ≤ Real.log x) (hk5 : Real.exp (2 * lam k) ≤ 5 * x) :
    1 ≤ (900 : ℝ) ^ k * VmassR x N k lam ^ 2 := by
  have hLpos : 0 < Real.log x := by linarith
  have hL1 : 1 < Real.log x := by linarith
  have hB0pos : 0 < B₀ := by linarith
  have hlogL : 20 ≤ Real.log (Real.log x) := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL20
  have h40 : 40 ≤ lam 1 :=
    calc (40 : ℝ) = 4 * 10 := by norm_num
      _ ≤ B₀ * Real.log (Real.log x) := by nlinarith
      _ ≤ lam 1 := hF.1
  have hVold : ∀ i : Fin k, (1 : ℝ) / 24 ≤ ∑ ℓ ∈ markSet x N k lam i, (1 : ℝ) / (ℓ : ℝ) := by
    intro i
    set T : ℝ := lam ((i : ℕ) + 1) with hTdef
    have hT1 : lam 1 ≤ T := HA.lam_one_le hF hB0pos hL1 _ (by omega) (by omega)
    have hTk : T ≤ lam k := HA.lam_mono hF hB0pos hL1 _ _ (by omega) (by omega) le_rfl
    have hge := KcThm26.MinRed.sum_inv_primes_exp_interval_ge (le_trans h40 hT1)
    refine le_trans hge (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
    have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
    have hp5 : (p : ℝ) ≤ 5 * x :=
      le_trans hp_le_exp (le_trans (Real.exp_le_exp.mpr (by linarith)) hk5)
    refine HA.mem_markSet.mpr ⟨⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hgt, hp_le_exp⟩
    have : p ≤ Nat.floor (5 * x) := Nat.le_floor hp5
    omega
  have hV := VmassR_lower hx hN hNx hF hB0 hL30 hVold
  have h1 : (((1 : ℝ) / 30) ^ k) ^ 2 ≤ VmassR x N k lam ^ 2 :=
    pow_le_pow_left₀ (by positivity) hV 2
  have h2 : (900 : ℝ) ^ k * (((1 : ℝ) / 30) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
  calc (1 : ℝ) = (900 : ℝ) ^ k * (((1 : ℝ) / 30) ^ k) ^ 2 := h2.symm
    _ ≤ (900 : ℝ) ^ k * VmassR x N k lam ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma data_setup127 {x δ ε₁ θ₂ C ζ ζβ B₀ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {M₁ M₂ a b c₂ d₂ : ℕ} {α βc : ℕ → ℂ}
    (hδ0 : 0 < δ) (hB : 2 ≤ B₀) (hxpos : 0 < x)
    (hL20 : Real.exp 20 ≤ Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hD : TIIData127 x N k lam B₀ δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc) :
    1 < Real.log x ∧ 3 ≤ 4 * M₁ * M₂ ∧
    (∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, 1 ≤ m * n ∧ m * n ≤ 4 * M₁ * M₂) ∧
    Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ 2 * Real.log x ∧
    (∀ Y, 1 ≤ Y → ∀ a', a' ∈ AYR x N k lam Y →
      (a' : ℝ) ≤ ((4 * M₁ * M₂ : ℕ) : ℝ) ^ (1 / 8 : ℝ)) ∧
    (∀ Y, 1 ≤ Y → ∀ a' p, a' ∈ AYR x N k lam Y → p.Prime → p ∣ a' →
      Real.log x ^ B₀ < (p : ℝ) ∧ ¬ (p ∣ N.natAbs)) ∧
    (∀ m, ‖α m‖ ≤ Real.log x ^ C) ∧ (∀ n, ‖βc n‖ ≤ Real.log x ^ C) ∧
    (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ := by
  obtain ⟨hF, hM₁, hM₂, hX1, hX2, haM, _, hbM, hcM, _, hdM, hα, hβ, _, _⟩ := hD
  have he20 : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hL1 : 1 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hxpos] at this; linarith
  have hx4 : 4 ≤ x := by
    have := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hxpos] at this; linarith
  have hM₂δ : x ^ δ ≤ (M₂ : ℝ) := (le_max_left _ _).trans hM₂
  have hM₁1 : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ M₁ := le_trans (Real.one_le_rpow hx1 hδ0.le) hM₁
    exact_mod_cast this
  have hM₂1 : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ M₂ := le_trans (Real.one_le_rpow hx1 hδ0.le) hM₂δ
    exact_mod_cast this
  have hB0 : 0 < B₀ := by linarith
  have hT3 : 3 ≤ 4 * M₁ * M₂ := by nlinarith
  have hTR : ((4 * M₁ * M₂ : ℕ) : ℝ) = 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by push_cast; ring
  refine ⟨hL1, hT3, ?_, ?_, ?_, ?_, hα, hβ, hX2, hM₁1, hM₂1⟩
  · intro m hm n hn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * M₁ * M₂ := by ring
  · have hT0 : (0 : ℝ) < ((4 * M₁ * M₂ : ℕ) : ℝ) := by
      have : (0 : ℝ) < 3 := by norm_num
      exact lt_of_lt_of_le this (by exact_mod_cast hT3)
    have hle : ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ x ^ 2 := by
      rw [hTR]; nlinarith
    calc Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log hT0 hle
      _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring
  · intro Y hY a' ha'
    have ha'_AY : a' ∈ AY x N k lam Y := AYR_subset_AY127 hF hB0 hL1 hY ha'
    have h1 := HA.AY_le_exp hF hB0 hL1 ha'_AY
    have h2 : 2 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x * (3 / 32) := by nlinarith
    have h3 : Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) ≤ x ^ (3 / 32 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr h2
    have h4 : x ^ (3 / 32 : ℝ) = (x ^ (3 / 4 : ℝ)) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_mul hxpos.le]; norm_num
    have h5 : (x ^ (3 / 4 : ℝ)) ^ (1 / 8 : ℝ) ≤ ((4 * M₁ * M₂ : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [hTR]
      have : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
      linarith
    linarith
  · intro Y hY a' p ha' hp hpa
    have ha'_AY : a' ∈ AY x N k lam Y := AYR_subset_AY127 hF hB0 hL1 hY ha'
    have h1 := (HA.AY_prime_mark hF hB0 hL1 ha'_AY hp hpa).1
    have hLpos : 0 < Real.log x := by linarith
    have h2 : Real.log x ^ B₀ ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      exact Real.exp_le_exp.mpr (by linarith [hF.1])
    have hcop := AYR_coprime_N127 hF hB0 hL1 hY ha'
    refine ⟨lt_of_le_of_lt h2 h1, fun hpN => ?_⟩
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpN)

/-! ## Section 2: Cores of Lemmas 3.2, 3.5, 3.6 -/

private lemma lem32_core127 {C₃₁ : ℝ} (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x δ ε₁ θ₂ C E ζ ζβ B₀ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {M₁ M₂ a b c₂ d₂ : ℕ} {α βc : ℕ → ℂ}
    (hδ0 : 0 < δ)
    (hB₀ : 4 ≤ B₀) (hB₀E : E + 4 * C + 3 ≤ B₀) (hk : 1 ≤ k)
    (hx3 : 3 ≤ x) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    (hL20 : Real.exp 20 ≤ Real.log x) (hL30 : 30 ≤ Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hD : TIIData127 x N k lam B₀ δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc)
    {Y : ℕ} (hY : 1 ≤ Y) :
    (∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ (AYR x N k lam Y).filter (fun b' => ¬ Nat.Coprime a' b'),
        QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc a' b') ≤
      (1024 * C₃₁ * (8 : ℝ) ^ k * (900 : ℝ) ^ k) * VmassR x N k lam ^ 2 *
        ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  have hxpos : 0 < x := by linarith
  obtain ⟨hL1, hT3, hmn, hlogT, hAT, hmark, hα, hβ, _, _, _⟩ :=
    data_setup127 hδ0 (by linarith) hxpos hL20 hLk hD
  have hF := hD.1
  have hB0 : 0 < B₀ := by linarith
  set T := 4 * M₁ * M₂ with hT
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  set Mp : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k * X / (Y : ℝ) * L ^ (4 * C + 3) with hMp
  have hpair : ∀ a' ∈ AYR x N k lam Y, ∀ b' ∈ AYR x N k lam Y,
      QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc a' b' ≤ Mp := by
    intro a' ha' b' hb'
    unfold QpairAbs
    have h4 := HA.sum4_le (fun u l => 0 < (u : ℤ) - N ∧ (a' : ℤ) ∣ (u : ℤ) - N ∧
        (b' : ℤ) ∣ (l : ℤ) - N ∧ ((u : ℤ) - N) / (a' : ℤ) = ((l : ℤ) - N) / (b' : ℤ))
      (Finset.Ioc a b) (Finset.Ioc c₂ d₂) T hmn (fun m => ‖α m‖) (fun n => ‖βc n‖) (L ^ C)
      (fun m => ⟨norm_nonneg _, hα m⟩) (fun n => ⟨norm_nonneg _, hβ n⟩)
    refine le_trans h4 ?_
    obtain ⟨⟨haY, _⟩, hasq, hacard, _⟩ :=
      HA.AY_facts hF hB0 hL1 (AYR_subset_AY127 hF hB0 hL1 hY ha')
    obtain ⟨⟨hbY, _⟩, hbsq, hbcard, _⟩ :=
      HA.AY_facts hF hB0 hL1 (AYR_subset_AY127 hF hB0 hL1 hY hb')
    have hp := HA.pair_tau_bound32 hC31 h31 T hT3 a' b' k hasq hacard hbsq hbcard
      (hAT Y hY a' ha') (hAT Y hY b' hb') N
    rw [HA.pow_C_four hLpos]
    have hLC : 0 ≤ L ^ (4 * C) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left hp hLC) ?_
    have haYR : (Y : ℝ) ≤ a' := by exact_mod_cast haY
    have hbYR : (Y : ℝ) ≤ b' := by exact_mod_cast hbY
    have hinv : (1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2 ≤ 1 / (Y : ℝ) := by
      have h1 : 1 / (a' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) haYR
      have h2 : 1 / (b' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) hbYR
      linarith
    have hlogT0 : 0 ≤ Real.log (T : ℝ) := by
      apply Real.log_nonneg; exact_mod_cast (show 1 ≤ T by omega)
    have hlog3 : Real.log (T : ℝ) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogT0 hlogT 3
    have hTR : (T : ℝ) = 4 * X := by rw [hT, hX]; push_cast; ring
    have hL43 : L ^ (4 * C + 3) = L ^ (4 * C) * L ^ 3 := by
      rw [Real.rpow_add hLpos]; norm_num
    rw [hMp, hL43]
    calc L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 *
          ((1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2))
        ≤ L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * (2 * L) ^ 3 * (1 / (Y : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hLC
          apply mul_le_mul _ hinv (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = 32 * C₃₁ * 8 ^ k * X / (Y : ℝ) * (L ^ (4 * C) * L ^ 3) := by
          rw [hTR]; ring
  have hQ1 : 1 ≤ L ^ B₀ := Real.one_le_rpow hL1.le hB0.le
  have hcount := HA.noncop_pairs_le (AYR x N k lam Y) Y (L ^ B₀) hQ1
    (fun a' ha' => by
      have := (HA.AY_facts hF hB0 hL1 (AYR_subset_AY127 hF hB0 hL1 hY ha')).1
      exact ⟨le_trans hY this.1, this.2⟩)
    (fun a' ha' p hp hpa => (hmark Y hY a' p ha' hp hpa).1)
  have hMp0 : 0 ≤ Mp := by rw [hMp]; positivity
  have htot : (∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ (AYR x N k lam Y).filter
      (fun b' => ¬ Nat.Coprime a' b'), QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc a' b') ≤
      Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) := by
    calc (∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ (AYR x N k lam Y).filter
          (fun b' => ¬ Nat.Coprime a' b'), QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc a' b')
        ≤ ∑ a' ∈ AYR x N k lam Y, ∑ _b' ∈ (AYR x N k lam Y).filter
          (fun b' => ¬ Nat.Coprime a' b'), Mp := by
          refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
          exact hpair a' ha' b' (Finset.mem_filter.mp hb').1
      _ = Mp * ∑ a' ∈ AYR x N k lam Y,
          (((AYR x N k lam Y).filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) := mul_le_mul_of_nonneg_left hcount hMp0
  refine le_trans htot ?_
  have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hLθ : 0 ≤ L ^ θ₂ := by positivity
    have h2k : 2 * L ^ θ₂ ≤ 32 * (k : ℝ) * L ^ θ₂ :=
      mul_le_mul_of_nonneg_right (by linarith) hLθ
    have h2 : 2 * lam k ≤ L := by linarith [hF.2.1, hLk]
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr h2
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hV2 := VmassR_sq_lower127 hx3 hN hNx hF hB₀ hL20 hL30 hk5
  have hLexp : L ^ (4 * C + 3) / L ^ B₀ ≤ L ^ (-E) := by
    rw [← Real.rpow_sub hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hYpos : (0 : ℝ) < Y := by linarith
  calc Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀)
      = 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * (L ^ (4 * C + 3) / L ^ B₀) := by
        rw [hMp]; field_simp; ring
    _ ≤ 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLexp (by positivity)
    _ ≤ 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * L ^ (-E) *
          ((900 : ℝ) ^ k * VmassR x N k lam ^ 2) :=
        le_mul_of_one_le_right (by positivity) hV2
    _ = (1024 * C₃₁ * (8 : ℝ) ^ k * (900 : ℝ) ^ k) * VmassR x N k lam ^ 2 * X * (Y : ℝ) *
          L ^ (-E) := by ring

private lemma fixed_pair_core127 {C₃₁ : ℝ} (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x δ ε₁ θ₂ C ζ ζβ B₀ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {M₁ M₂ a b c₂ d₂ : ℕ} {α βc : ℕ → ℂ}
    (hδ0 : 0 < δ) (hB₀ : 2 ≤ B₀) (hxpos : 0 < x)
    (hL20 : Real.exp 20 ≤ Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hD : TIIData127 x N k lam B₀ δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc)
    {Y : ℕ} (hY : 1 ≤ Y) {a' b' : ℕ} (ha' : a' ∈ AYR x N k lam Y) (hb' : b' ∈ AYR x N k lam Y)
    (t : ℤ) :
    (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
        then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0) ≤
      32 * C₃₁ * (8 : ℝ) ^ k * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) *
        Real.log x ^ (4 * C + 3) := by
  obtain ⟨hL1, hT3, hmn, hlogT, hAT, _, hα, hβ, _, _, _⟩ :=
    data_setup127 hδ0 hB₀ hxpos hL20 hLk hD
  have hF := hD.1
  have hB0 : 0 < B₀ := by linarith
  set T := 4 * M₁ * M₂ with hT
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have e : ∀ m r n s : ℕ, ((b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N) =
      ((b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) = t * N) := by
    intro m r n s; push_cast; ring_nf
  simp only [e]
  have h4 := HA.sum4_le (fun u l => (b' : ℤ) * (u : ℤ) - (a' : ℤ) * (l : ℤ) = t * N)
    (Finset.Ioc a b) (Finset.Ioc c₂ d₂) T hmn (fun m => ‖α m‖) (fun n => ‖βc n‖) (L ^ C)
    (fun m => ⟨norm_nonneg _, hα m⟩) (fun n => ⟨norm_nonneg _, hβ n⟩)
  refine le_trans h4 ?_
  obtain ⟨⟨haY, _⟩, hasq, hacard, _⟩ :=
    HA.AY_facts hF hB0 hL1 (AYR_subset_AY127 hF hB0 hL1 hY ha')
  obtain ⟨⟨hbY, _⟩, hbsq, hbcard, _⟩ :=
    HA.AY_facts hF hB0 hL1 (AYR_subset_AY127 hF hB0 hL1 hY hb')
  have hp := HA.pair_tau_bound hC31 h31 T hT3 a' b' k hasq hacard hbsq hbcard
    (hAT Y hY a' ha') (hAT Y hY b' hb') t N
  rw [HA.pow_C_four hLpos]
  have hLC : 0 ≤ L ^ (4 * C) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left hp hLC) ?_
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have haYR : (Y : ℝ) ≤ a' := by exact_mod_cast haY
  have hbYR : (Y : ℝ) ≤ b' := by exact_mod_cast hbY
  have hinv : (1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2 ≤ 1 / (Y : ℝ) := by
    have h1 : 1 / (a' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) haYR
    have h2 : 1 / (b' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) hbYR
    linarith
  have hlogT0 : 0 ≤ Real.log (T : ℝ) := by
    apply Real.log_nonneg; exact_mod_cast (show 1 ≤ T by omega)
  have hlog3 : Real.log (T : ℝ) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogT0 hlogT 3
  have hTR : (T : ℝ) = 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by rw [hT]; push_cast; ring
  have hg0 : (0 : ℝ) ≤ (Nat.gcd a' b' : ℝ) := Nat.cast_nonneg _
  have hL43 : L ^ (4 * C + 3) = L ^ (4 * C) * L ^ 3 := by
    rw [Real.rpow_add hLpos]; norm_num
  rw [hL43]
  calc L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 * (Nat.gcd a' b' : ℝ) *
        ((1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2))
      ≤ L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * (2 * L) ^ 3 * (Nat.gcd a' b' : ℝ) *
        (1 / (Y : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hLC
        apply mul_le_mul _ hinv (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ hg0
        exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
    _ = 32 * C₃₁ * 8 ^ k * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) *
        (L ^ (4 * C) * L ^ 3) := by
        rw [hTR]; ring

private lemma lem35_core127 {C₃₁ : ℝ} (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x δ ε₁ θ₂ C ζ ζβ B₀ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {M₁ M₂ a b c₂ d₂ : ℕ} {α βc : ℕ → ℂ}
    (hδ0 : 0 < δ) (hB₀ : 2 ≤ B₀) (hxpos : 0 < x)
    (hL20 : Real.exp 20 ≤ Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hD : TIIData127 x N k lam B₀ δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc)
    {Y : ℕ} (hY : 1 ≤ Y) {a' b' : ℕ} (ha' : a' ∈ AYR x N k lam Y) (hb' : b' ∈ AYR x N k lam Y)
    (t : ℤ) :
    ((∃ u l : ℤ, (b' : ℤ) * u - (a' : ℤ) * l = t * N) → ((Nat.gcd a' b' : ℕ) : ℤ) ∣ t) ∧
    (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
        then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0) ≤
      (32 * C₃₁ * (8 : ℝ) ^ k) * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) *
        Real.log x ^ (4 * C + 3) := by
  obtain ⟨hL1, _⟩ := data_setup127 hδ0 hB₀ hxpos hL20 hLk hD
  have hB0 : 0 < B₀ := by linarith
  refine ⟨?_, ?_⟩
  · rintro ⟨u, l, hul⟩
    have hcop : Nat.Coprime (Nat.gcd a' b') N.natAbs :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left a' b')
        (AYR_coprime_N127 hD.1 hB0 hL1 hY ha')
    have hdvd : ((Nat.gcd a' b' : ℕ) : ℤ) ∣ t * N := by
      rw [← hul]
      exact dvd_sub
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a' b')) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a' b')) _)
    have h1 : Nat.gcd a' b' ∣ t.natAbs * N.natAbs := by
      rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hdvd
    exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_right h1)
  · have := fixed_pair_core127 hC31 h31 hδ0 hB₀ hxpos hL20 hLk hD hY ha' hb' t
    refine le_trans this (le_of_eq ?_)
    ring

private lemma lem36_parts127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {θ₂ B₀ ζ : ℝ}
    {Y a' b' m r n s : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL1 : 1 < Real.log x) (hY : 1 ≤ Y)
    (hθζ' : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ)
    (ha' : a' ∈ AYR x N k lam Y) (hb' : b' ∈ AYR x N k lam Y) (hcop : Nat.Coprime a' b')
    (hm : m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))
    (hr : r = 1 ∨ Real.exp (Real.log x ^ ζ) < (r.minFac : ℝ)) :
    ((b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N →
      Nat.gcd b' s = 1 ∧ Nat.gcd a' n = 1) ∧
    (b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n) := by
  have haN : Nat.Coprime a' N.natAbs := AYR_coprime_N127 hF hB hL1 hY ha'
  have hbN : Nat.Coprime b' N.natAbs := AYR_coprime_N127 hF hB hL1 hY hb'
  constructor
  · intro he
    have key : ∀ p, p.Prime → (p ∣ a' ∨ p ∣ b') →
        (p : ℤ) ∣ (b' : ℤ) * m * n - (a' : ℤ) * r * s → False := by
      intro p hp hpab hpd
      rw [he] at hpd
      have hboth : p ∣ a' ∧ p ∣ b' := by
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpd with h | h
        · rcases hpab with ha | hb
          · refine ⟨ha, ?_⟩
            have : (p : ℤ) ∣ (b' : ℤ) := by
              have := dvd_add h (Int.natCast_dvd_natCast.mpr ha); simpa using this
            exact Int.natCast_dvd_natCast.mp this
          · refine ⟨?_, hb⟩
            have : (p : ℤ) ∣ (a' : ℤ) := by
              have := dvd_sub (Int.natCast_dvd_natCast.mpr hb) h; simpa using this
            exact Int.natCast_dvd_natCast.mp this
        · exfalso
          have h1 : p ∣ N.natAbs := Int.natCast_dvd.mp h
          rcases hpab with ha | hb
          · exact hp.not_dvd_one (haN ▸ Nat.dvd_gcd ha h1)
          · exact hp.not_dvd_one (hbN ▸ Nat.dvd_gcd hb h1)
      have h1 := Nat.dvd_gcd hboth.1 hboth.2
      rw [hcop.gcd_eq_one] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    refine ⟨Nat.coprime_of_dvd fun p hp hpb hps => key p hp (Or.inr hpb) ?_,
      Nat.coprime_of_dvd fun p hp hpa hpn => key p hp (Or.inl hpa) ?_⟩
    · refine dvd_sub ?_ ?_
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpb) _) _
      · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hps) _
    · refine dvd_sub ?_ ?_
      · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpn) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpa) _) _
  · intro he
    have ha'_AY : a' ∈ AY x N k lam Y := AYR_subset_AY127 hF hB hL1 hY ha'
    have hb'_AY : b' ∈ AY x N k lam Y := AYR_subset_AY127 hF hB hL1 hY hb'
    have hsmall : ∀ c ∈ ({a', b'} : Finset ℕ), ∀ p, p.Prime → p ∣ c →
        (p : ℝ) < Real.exp (Real.log x ^ ζ) := by
      intro c hc p hp hpc
      have hcY : c ∈ AY x N k lam Y := by
        rcases Finset.mem_insert.mp hc with h | h
        · rw [h]; exact ha'_AY
        · rw [Finset.mem_singleton.mp h]; exact hb'_AY
      have := (HA.AY_prime_mark hF hB hL1 hcY hp hpc).2
      exact lt_of_le_of_lt this (Real.exp_lt_exp.mpr hθζ')
    have hrough : ∀ c ∈ ({a', b'} : Finset ℕ), ∀ q, (q = 1 ∨ Real.exp (Real.log x ^ ζ) <
        (q.minFac : ℝ)) → Nat.Coprime c q := by
      intro c hc q hq
      apply Nat.coprime_of_dvd
      intro p hp hpc hpq
      rcases hq with h1 | h1
      · rw [h1] at hpq; exact hp.one_lt.ne' (Nat.dvd_one.mp hpq)
      · have hle : q.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpq
        have : (q.minFac : ℝ) ≤ p := by exact_mod_cast hle
        have := hsmall c hc p hp hpc
        linarith
    have hb'r : Nat.Coprime b' r := hrough b' (by simp) r hr
    have ha'm : Nat.Coprime a' m := hrough a' (by simp) m hm
    constructor
    · have h1 : b' ∣ a' * (r * s) := ⟨m * n, by rw [← mul_assoc, ← he]; ring⟩
      have h2 : b' ∣ r * s := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm h1
      exact Nat.Coprime.dvd_of_dvd_mul_left hb'r h2
    · have h1 : a' ∣ b' * (m * n) := ⟨r * s, by rw [← mul_assoc, he]; ring⟩
      have h2 : a' ∣ m * n := Nat.Coprime.dvd_of_dvd_mul_left hcop h1
      exact Nat.Coprime.dvd_of_dvd_mul_left ha'm h2

private lemma lem36_core127 {C₃₁ : ℝ} (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x δ ε₁ θ₂ C ζ ζβ B₀ A₀ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {M₁ M₂ a b c₂ d₂ : ℕ} {α βc : ℕ → ℂ} {η ψ : ℝ → ℝ}
    (hδ0 : 0 < δ)
    (hB₀ : 2 ≤ B₀) (hA₀ : 0 < A₀) (hη : IsBump η) (hψ : IsCutoff ψ) (hN : N ≠ 0)
    (hxpos : 0 < x) (hL20 : Real.exp 20 ≤ Real.log x)
    (hLζ : 4 * Real.log x ^ θ₂ ≤ Real.log x ^ ζ)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hD : TIIData127 x N k lam B₀ δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc)
    {Y : ℕ} (hY : 1 ≤ Y) :
    (∀ a' ∈ AYR x N k lam Y, ∀ b' ∈ AYR x N k lam Y, Nat.Coprime a' b' →
      ∀ m ∈ Finset.Ioc a b, ∀ r ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, ∀ s ∈ Finset.Ioc c₂ d₂,
        α m ≠ 0 → α r ≠ 0 → βc n ≠ 0 → βc s ≠ 0 →
        ((b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N →
          Nat.gcd b' s = 1 ∧ Nat.gcd a' n = 1) ∧
        (b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n)) ∧
    (∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ AYR x N k lam Y, ∑ m ∈ Finset.Ioc a b,
      ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
      if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
        η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
          ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
          ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
      else 0) ≤
      (229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k) * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (4 * C + 3 + 3 * A₀ - B₀) := by
  obtain ⟨hL1, _, _, _, _, hmark, _, _, _, _, _⟩ :=
    data_setup127 hδ0 hB₀ hxpos hL20 hLk hD
  have hF := hD.1
  have hB0 : 0 < B₀ := by linarith
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have hθζ' : 2 * L ^ θ₂ < L ^ ζ := by
    have : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    linarith
  have hαs := hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · intro a' ha' b' hb' hcop m hm r hr n hn s hs hαm hαr _ _
    have hrough : ∀ q, α q ≠ 0 → (q = 1 ∨ Real.exp (L ^ ζ) < (q.minFac : ℝ)) := by
      intro q hq
      by_contra hcon
      exact hq (hαs q (fun h => hcon h.2.2.1))
    exact lem36_parts127 hF hB0 hL1 hY hθζ' ha' hb' hcop (hrough m hαm) (hrough r hαr)
  · set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
    have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hYpos : (0 : ℝ) < Y := by linarith
    set Q : ℝ := L ^ B₀ with hQ
    have hQpos : 0 < Q := Real.rpow_pos_of_pos hLpos _
    set H₀ : ℝ := 16 * L ^ (3 * A₀) / (Y : ℝ) with hH₀
    have hH₀0 : 0 ≤ H₀ := by positivity
    set Kp : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k * X / (Y : ℝ) * L ^ (4 * C + 3) with hKp
    have hKp0 : 0 ≤ Kp := by positivity
    set D : ℝ := H₀ * Kp * (2 * (k : ℝ)) * (14 * (Y : ℝ) / Q) with hDdef
    have hD0 : 0 ≤ D := by positivity
    have hpp : ∀ a' ∈ AYR x N k lam Y, ∀ b' ∈ AYR x N k lam Y,
        (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
          ∑ s ∈ Finset.Ioc c₂ d₂,
          if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
            η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
              ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
          else 0) ≤ D := by
      intro a' ha' b' hb'
      by_cases hcop : Nat.Coprime a' b'
      · obtain ⟨⟨haY, ha4⟩, _, hacard, _⟩ :=
          HA.AY_facts hF hB0 hL1 (AYR_subset_AY127 hF hB0 hL1 hY ha')
        obtain ⟨⟨hbY, hb4⟩, _, hbcard, _⟩ :=
          HA.AY_facts hF hB0 hL1 (AYR_subset_AY127 hF hB0 hL1 hY hb')
        have hcore : ∀ t : ℤ, (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b,
            ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
            if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
            then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0) ≤ Kp := by
          intro t
          have := fixed_pair_core127 hC31 h31 hδ0 hB₀ hxpos hL20 hLk hD hY ha' hb' t
          rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one, mul_one] at this
          exact this
        have hpbig : ∀ p, p.Prime → (p ∣ a' ∨ p ∣ b') → Q < p ∧ ¬ (p : ℤ) ∣ N ∧ p ≤ 4 * Y := by
          intro p hp hpab
          have hm' : Q < p ∧ ¬ (p ∣ N.natAbs) := by
            rcases hpab with h | h
            · exact hmark Y hY a' p ha' hp h
            · exact hmark Y hY b' p hb' hp h
          refine ⟨hm'.1, fun hpN => hm'.2 (Int.natCast_dvd.mp hpN), ?_⟩
          rcases hpab with h | h
          · exact le_trans (Nat.le_of_dvd (by omega) h) ha4
          · exact le_trans (Nat.le_of_dvd (by omega) h) hb4
        exact HA.pair36 H₀ Kp Q hH₀0 hKp0 hQpos Y N a' b' k (by omega) (by omega)
          (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc
          (fun t' => ‖Hmaj x N ψ A₀ Y t' a' b'‖) (η ((a' : ℝ) / (Y : ℝ))) (η ((b' : ℝ) / (Y : ℝ)))
          (hη.2.2 _) (hη.2.2 _) (fun _ => norm_nonneg _)
          (fun t' => HA.norm_Hmaj_le hψ hN hY hL1.le hA₀ t' a' b')
          hacard hbcard hpbig hcore
      · refine le_trans (le_of_eq (Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ =>
            by simp only [eq_false hcop, false_and, ↓reduceIte])) hD0
    have hcardAY : ((AYR x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) := by
      have h1 : (AYR x N k lam Y).card ≤ (Finset.Icc Y (4 * Y)).card := by
        unfold AYR
        exact Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1
      have : (AYR x N k lam Y).card ≤ 4 * Y := by omega
      exact_mod_cast this
    calc (∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ AYR x N k lam Y, ∑ m ∈ Finset.Ioc a b,
          ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
            η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
              ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
          else 0)
        ≤ ∑ _a' ∈ AYR x N k lam Y, ∑ _b' ∈ AYR x N k lam Y, D :=
          Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpp a' ha' b' hb'
      _ = ((AYR x N k lam Y).card : ℝ) ^ 2 * D := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
      _ ≤ (4 * (Y : ℝ)) ^ 2 * D :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardAY 2) hD0
      _ = (229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k) * X * (Y : ℝ) *
            L ^ (4 * C + 3 + 3 * A₀ - B₀) := by
          rw [Real.rpow_sub hLpos, Real.rpow_add hLpos, hDdef, hH₀, hKp, hQ]
          field_simp
          ring

/-! ## Section 3: Algebraic, expansion, and vanishing helpers -/

private lemma sum3_mul_sum3_127 {R : Type*} [Semiring R] (A B C : Finset ℕ)
    (f g : ℕ → ℕ → ℕ → R) :
    (∑ a ∈ A, ∑ m ∈ B, ∑ n ∈ C, f a m n) * (∑ b ∈ A, ∑ r ∈ B, ∑ s ∈ C, g b r s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a m n * g b r s := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]

private lemma sum_comm7_127 {R : Type*} [AddCommMonoid R] (Q A B C : Finset ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → R) :
    (∑ q ∈ Q, ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f q a b m r n s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, ∑ q ∈ Q, f q a b m r n s := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]

private lemma sum6_sub127 {R : Type*} [AddCommGroup R] (A B C : Finset ℕ)
    (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → R) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a b m r n s) -
      (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, g a b m r n s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C,
        (f a b m r n s - g a b m r n s) := by
  simp only [Finset.sum_sub_distrib]

private lemma norm_sum6_le127 (A B C : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ‖∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a b m r n s‖ ≤
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, ‖f a b m r n s‖ := by
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
  exact norm_sum_le _ _

private lemma QYR_expand127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η : ℝ → ℝ} {h : ℕ → ℂ}
    {I₁ I₂ : Finset ℕ} {α βc : ℕ → ℂ} {Y : ℕ} (hY : 1 ≤ Y) :
    ((QYR x N k lam η h I₁ I₂ α βc Y : ℝ) : ℂ) =
      ∑ a ∈ AYR x N k lam Y, ∑ b ∈ AYR x N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if (∃ q ∈ Finset.Icc 1 (Nat.floor (5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) / (Y : ℝ)) + 1),
            ((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ) ∧ ((r * s : ℕ) : ℤ) - N = (b : ℤ) * (q : ℤ))
        then ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
          α m * star (α r) * βc n * star (βc s)
        else 0 := by
  set A := AYR x N k lam Y
  set Qs := Finset.Icc 1 (Nat.floor (5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) / (Y : ℝ)) + 1)
  let F : ℕ → ℕ → ℕ → ℕ → Prop := fun a m n q => ((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ)
  let w : ℕ → ℕ → ℕ → ℂ := fun a m n => ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * βc n
  have hS : ∀ q,
      (∑ a ∈ A, ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a *
        ∑ m ∈ I₁, ∑ n ∈ I₂, if F a m n q then α m * βc n else 0) =
      ∑ a ∈ A, ∑ m ∈ I₁, ∑ n ∈ I₂, if F a m n q then w a m n else 0 := by
    intro q
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp [w, mul_assoc]
  have hterm_q : ∀ q,
      ((‖∑ a ∈ A, ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a *
          ∑ m ∈ I₁, ∑ n ∈ I₂, if F a m n q then α m * βc n else 0‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if F a m n q then w a m n else 0) * star (if F b r s q then w b r s else 0) := by
    intro q
    set S := ∑ a ∈ A, ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a *
      ∑ m ∈ I₁, ∑ n ∈ I₂, if F a m n q then α m * βc n else 0
    have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
    rw [hsq]
    dsimp only [S]
    rw [hS q]
    have hstar : star (∑ b ∈ A, ∑ r ∈ I₁, ∑ s ∈ I₂, if F b r s q then w b r s else 0) =
        ∑ b ∈ A, ∑ r ∈ I₁, ∑ s ∈ I₂, star (if F b r s q then w b r s else 0) := by
      simp only [star_sum]
    rw [hstar]
    exact sum3_mul_sum3_127 A I₁ I₂ (fun a m n => if F a m n q then w a m n else 0)
      (fun b r s => star (if F b r s q then w b r s else 0))
  unfold QYR
  rw [Complex.ofReal_sum]
  rw [Finset.sum_congr rfl fun q _ => hterm_q q]
  rw [sum_comm7_127 Qs A I₁ I₂]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
  have ha1 : 1 ≤ a := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    omega
  have hprod : ∀ q, (if F a m n q then w a m n else 0) * star (if F b r s q then w b r s else 0) =
      if F a m n q ∧ F b r s q then w a m n * star (w b r s) else 0 := by
    intro q; by_cases h1 : F a m n q <;> by_cases h2 : F b r s q <;> simp [h1, h2]
  simp_rw [hprod]
  rw [← Finset.sum_filter]
  have hw : w a m n * star (w b r s) =
      ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
        α m * star (α r) * βc n * star (βc s) := by
    simp only [w, star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [hw]
  split_ifs with hex
  · obtain ⟨q₀, hq₀, hF⟩ := hex
    have hone : Qs.filter (fun q => F a m n q ∧ F b r s q) = {q₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1, _⟩
        by_contra hne
        have e : (a : ℤ) * (q : ℤ) = (a : ℤ) * (q₀ : ℤ) := by
          have := hF.1; simp only [F] at h1 this; rw [← h1, ← this]
        have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
        have : (q : ℤ) = (q₀ : ℤ) := mul_left_cancel₀ ha0 e
        exact hne (by exact_mod_cast this)
      · rintro rfl; exact ⟨hq₀, hF⟩
    rw [hone, Finset.sum_singleton]
  · apply Finset.sum_eq_zero
    intro q hq
    exact absurd ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩ hex

private lemma noncop_Qmaj_pair_le127 {x A₀ C₃₅ C : ℝ} {N : ℤ} {ψ : ℝ → ℝ}
    {Y M₁ M₂ a' b' : ℕ} {I₁ I₂ : Finset ℕ} {α βc : ℕ → ℂ}
    (hψ : IsCutoff ψ) (hN : N ≠ 0) (hY : 1 ≤ Y) (hL : 1 ≤ Real.log x) (hA₀ : 0 < A₀)
    (hC35 : 0 < C₃₅) (ha'1 : 1 ≤ a') (ha'4 : a' ≤ 4 * Y)
    (h35 : ∀ t : ℤ,
      ((∃ u l : ℤ, (b' : ℤ) * u - (a' : ℤ) * l = t * N) → ((Nat.gcd a' b' : ℕ) : ℤ) ∣ t) ∧
      (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
          then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0) ≤
        C₃₅ * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * Real.log x ^ (4 * C + 3)) :
    (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
          ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
      224 * C₃₅ * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * Real.log x ^ (4 * C + 3 + 3 * A₀) := by
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  set d := Nat.gcd a' b' with hddef
  have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left b' (by omega)
  have hd4 : d ≤ 4 * Y := le_trans (Nat.gcd_le_left b' (by omega)) ha'4
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  set H₀ : ℝ := 16 * L ^ (3 * A₀) / (Y : ℝ) with hH₀def
  have hH₀0 : 0 ≤ H₀ := by positivity
  set Tset := (Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ)).filter
    (fun t : ℤ => (d : ℤ) ∣ t) with hTset
  set w : ℕ → ℕ → ℕ → ℕ → ℝ := fun m r n s => ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ with hwdef
  have hw0 : ∀ m r n s, 0 ≤ w m r n s := fun _ _ _ _ => by positivity
  have hpt : ∀ m r n s,
      w m r n s * ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤
        H₀ * ∑ t ∈ Tset,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0 := by
    intro m r n s
    set t' : ℤ := (b' : ℤ) * m * n - (a' : ℤ) * r * s
    have hH := HA.norm_Hmaj_le hψ hN hY hL hA₀ t' a' b'
    have hR0 : 0 ≤ H₀ * ∑ t ∈ Tset, if t' = t * N then w m r n s else 0 :=
      mul_nonneg hH₀0 (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [hw0])
    split_ifs at hH with hcond
    · obtain ⟨hNt, hsmall⟩ := hcond
      set t := t' / N
      have htN : t' = t * N := (Int.ediv_mul_cancel hNt).symm
      have htI : t ∈ Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ) := by
        rw [abs_lt] at hsmall
        refine Finset.mem_Ioo.mpr ⟨?_, ?_⟩
        · have : (-((5 * Y : ℕ) : ℤ) : ℝ) < ((t : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        · have : ((t : ℤ) : ℝ) < (((5 * Y : ℕ) : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
      have hdt : (d : ℤ) ∣ t := by
        apply (h35 t).1
        refine ⟨(m * n : ℕ), (r * s : ℕ), ?_⟩
        push_cast
        linarith [htN]
      have htmem : t ∈ Tset := Finset.mem_filter.mpr ⟨htI, hdt⟩
      have hsingle := Finset.single_le_sum
        (f := fun t₀ : ℤ => if t' = t₀ * N then w m r n s else 0)
        (fun _ _ => by split_ifs <;> simp [hw0]) htmem
      have hsingle' : w m r n s ≤ ∑ t₀ ∈ Tset, if t' = t₀ * N then w m r n s else 0 := by
        simpa only [eq_true htN, ↓reduceIte] using hsingle
      calc w m r n s * ‖Hmaj x N ψ A₀ Y t' a' b'‖
          ≤ w m r n s * H₀ := mul_le_mul_of_nonneg_left hH (hw0 m r n s)
        _ = H₀ * w m r n s := mul_comm _ _
        _ ≤ H₀ * ∑ t₀ ∈ Tset, if t' = t₀ * N then w m r n s else 0 :=
            mul_le_mul_of_nonneg_left hsingle' hH₀0
    · have : w m r n s * ‖Hmaj x N ψ A₀ Y t' a' b'‖ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hw0 m r n s) hH
      exact le_trans this hR0
  have h1 : (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      w m r n s * ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
      H₀ * ∑ t ∈ Tset, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0 := by
    calc _ ≤ ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            H₀ * ∑ t ∈ Tset,
              if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0 :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
            Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hpt m r n s
      _ = H₀ * ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, ∑ t ∈ Tset,
            if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0 := by
          simp only [← Finset.mul_sum]
      _ = _ := by
          congr 1
          exact HA.sum4_comm I₁ I₂ Tset
            (fun m r n s t => if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0)
  set Kp : ℝ := C₃₅ * (d : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * L ^ (4 * C + 3) with hKpdef
  have hKp0 : 0 ≤ Kp := by positivity
  have h2 : (∑ t ∈ Tset, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0) ≤
      (Tset.card : ℝ) * Kp := by
    calc _ ≤ ∑ _t ∈ Tset, Kp := Finset.sum_le_sum fun t _ => (h35 t).2
      _ = (Tset.card : ℝ) * Kp := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Tset.card : ℝ) ≤ 14 * (Y : ℝ) / (d : ℝ) := HA.card_mult_Ioo Y d hd1 hd4
  have hLadd : L ^ (4 * C + 3 + 3 * A₀) = L ^ (4 * C + 3) * L ^ (3 * A₀) :=
    Real.rpow_add hLpos (4 * C + 3) (3 * A₀)
  calc (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        w m r n s * ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖)
      ≤ H₀ * ((Tset.card : ℝ) * Kp) := le_trans h1 (mul_le_mul_of_nonneg_left h2 hH₀0)
    _ ≤ H₀ * ((14 * (Y : ℝ) / (d : ℝ)) * Kp) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hKp0) hH₀0
    _ = 224 * C₃₅ * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * (L ^ (4 * C + 3) * L ^ (3 * A₀)) := by
        rw [hH₀def, hKpdef]
        field_simp [hYpos.ne', hdR.ne']
        ring
    _ = 224 * C₃₅ * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀) := by
        rw [hLadd]

private lemma Hmin_eq_zero_of_dvd_t'127 {x : ℝ} {N : ℤ} {ψ : ℝ → ℝ} {A₀ : ℝ} {Y : ℕ}
    {t' : ℤ} {a' b' p : ℕ}
    (hN : N ≠ 0) (hY : 1 ≤ Y) (hψ : IsCutoff ψ)
    (ht'0 : t' ≠ 0) (hp : p.Prime) (hpt' : (p : ℤ) ∣ t')
    (hpNotN : ¬ ((p : ℤ) ∣ N)) (hp5Y : 5 * (Y : ℝ) < (p : ℝ)) :
    Hmin x N ψ A₀ Y t' a' b' = 0 := by
  unfold Hmin
  by_cases hNt : N ∣ t'
  · simp only [hNt, ↓reduceIte]
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    set t := t' / N
    have htN : t' = t * N := (Int.ediv_mul_cancel hNt).symm
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, zero_mul] at htN; exact ht'0 htN
    have hpt : (p : ℤ) ∣ t := by
      rw [htN] at hpt'
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpt' with h | h
      · exact h
      · exact absurd h hpNotN
    have hp_le_t : (p : ℝ) ≤ |(t : ℝ)| := by
      have h1 : p ∣ t.natAbs := Int.natCast_dvd.mp hpt
      have h2 : p ≤ t.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) h1
      have h3 : (p : ℝ) ≤ (t.natAbs : ℝ) := by exact_mod_cast h2
      have h4 : (t.natAbs : ℝ) = |(t : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      linarith
    have harg : (t' : ℝ) / ((N : ℝ) * (Y : ℝ)) = (t : ℝ) / (Y : ℝ) := by
      rw [htN]; push_cast; field_simp [hNR, hYpos.ne']
    have hψ0 : ψ ((t' : ℝ) / ((N : ℝ) * (Y : ℝ))) = 0 := by
      rw [harg]
      apply hψ.2.2.1
      rw [abs_div, abs_of_pos hYpos, le_div_iff₀ hYpos]
      linarith
    rw [hψ0]
    simp
  · simp only [hNt, ↓reduceIte]

private lemma Hmin_eq_zero_of_noncop_ms_rn127 {x ζ : ℝ} {N : ℤ} {ψ : ℝ → ℝ} {A₀ : ℝ}
    {Y a' b' m r n s : ℕ}
    (hN : N ≠ 0) (hY : 1 ≤ Y) (hψ : IsCutoff ψ) (hb1 : 1 < b')
    (hm_rough : m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))
    (hr_rough : r = 1 ∨ Real.exp (Real.log x ^ ζ) < (r.minFac : ℝ))
    (hmN : Nat.Coprime m N.natAbs) (hrN : Nat.Coprime r N.natAbs)
    (hzero : b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n)
    (hbs : Nat.Coprime b' s)
    (h5Yexp : 5 * (Y : ℝ) ≤ Real.exp (Real.log x ^ ζ))
    (hnc : ¬ (Nat.Coprime m s ∧ Nat.Coprime r n)) :
    Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' = 0 := by
  set t' : ℤ := (b' : ℤ) * m * n - (a' : ℤ) * r * s
  have ht'0 : t' ≠ 0 := by
    intro h0
    have heqZ : (b' : ℤ) * m * n = (a' : ℤ) * r * s := sub_eq_zero.mp h0
    have heq : b' * m * n = a' * r * s := by exact_mod_cast heqZ
    have hbd : b' ∣ s := (hzero heq).1
    have hbg : b' ∣ Nat.gcd b' s := Nat.dvd_gcd dvd_rfl hbd
    rw [hbs.gcd_eq_one] at hbg
    have := Nat.dvd_one.mp hbg
    omega
  have hex : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ t' ∧ ¬ ((p : ℤ) ∣ N) ∧
      Real.exp (Real.log x ^ ζ) < (p : ℝ) := by
    by_cases hms : Nat.Coprime m s
    · have hrn : ¬ Nat.Coprime r n := fun h => hnc ⟨hms, h⟩
      set g := Nat.gcd r n
      have hg1 : g ≠ 1 := hrn
      have hp : g.minFac.Prime := Nat.minFac_prime hg1
      have hpg : g.minFac ∣ g := Nat.minFac_dvd g
      have hpr : g.minFac ∣ r := hpg.trans (Nat.gcd_dvd_left r n)
      have hpn : g.minFac ∣ n := hpg.trans (Nat.gcd_dvd_right r n)
      refine ⟨g.minFac, hp, ?_, ?_, ?_⟩
      · refine dvd_sub ?_ ?_
        · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpn) _
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpr) _) _
      · intro hpN
        exact hp.not_dvd_one (hrN ▸ Nat.dvd_gcd hpr (Int.natCast_dvd.mp hpN))
      · rcases hr_rough with rfl | hgt
        · exact absurd (Nat.dvd_one.mp hpr) hp.ne_one
        · have hle : r.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hp.two_le hpr
          have hleR : (r.minFac : ℝ) ≤ (g.minFac : ℝ) := by exact_mod_cast hle
          linarith
    · set g := Nat.gcd m s
      have hg1 : g ≠ 1 := hms
      have hp : g.minFac.Prime := Nat.minFac_prime hg1
      have hpg : g.minFac ∣ g := Nat.minFac_dvd g
      have hpm : g.minFac ∣ m := hpg.trans (Nat.gcd_dvd_left m s)
      have hps : g.minFac ∣ s := hpg.trans (Nat.gcd_dvd_right m s)
      refine ⟨g.minFac, hp, ?_, ?_, ?_⟩
      · refine dvd_sub ?_ ?_
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpm) _) _
        · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hps) _
      · intro hpN
        exact hp.not_dvd_one (hmN ▸ Nat.dvd_gcd hpm (Int.natCast_dvd.mp hpN))
      · rcases hm_rough with rfl | hgt
        · exact absurd (Nat.dvd_one.mp hpm) hp.ne_one
        · have hle : m.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hp.two_le hpm
          have hleR : (m.minFac : ℝ) ≤ (g.minFac : ℝ) := by exact_mod_cast hle
          linarith
  obtain ⟨p, hp, hpt', hpNotN, hpexp⟩ := hex
  exact Hmin_eq_zero_of_dvd_t'127 hN hY hψ ht'0 hp hpt' hpNotN (lt_of_le_of_lt h5Yexp hpexp)

private lemma coprime_PQR_iff127 {N : ℤ} {I₁ I₂ : Finset ℕ} {Y a' b' m r n s : ℕ}
    (hY : 1 ≤ Y) (haY : Y ≤ a') (hcop : Nat.Coprime a' b')
    (hmn_pos : 0 < ((m * n : ℕ) : ℤ) - N) (hrs_pos : 0 < ((r * s : ℕ) : ℤ) - N)
    (hmn_le : (((m * n : ℕ) : ℤ) - N : ℝ) ≤ 5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ)) :
    (∃ q ∈ Finset.Icc 1 (Nat.floor (5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) / (Y : ℝ)) + 1),
        ((m * n : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ) ∧
        ((r * s : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ)) ↔
      (b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N := by
  constructor
  · rintro ⟨q, _, h1, h2⟩
    have e1 : (b' : ℤ) * (((m * n : ℕ) : ℤ) - N) = (a' : ℤ) * (((r * s : ℕ) : ℤ) - N) := by
      rw [h1, h2]; ring
    push_cast at e1
    linarith
  · intro heq
    set u : ℕ := (((m * n : ℕ) : ℤ) - N).toNat
    set v : ℕ := (((r * s : ℕ) : ℤ) - N).toNat
    have hu : (u : ℤ) = ((m * n : ℕ) : ℤ) - N := Int.toNat_of_nonneg (le_of_lt hmn_pos)
    have hv : (v : ℤ) = ((r * s : ℕ) : ℤ) - N := Int.toNat_of_nonneg (le_of_lt hrs_pos)
    have hu_pos : 1 ≤ u := by omega
    have hbu_avZ : (b' : ℤ) * (u : ℤ) = (a' : ℤ) * (v : ℤ) := by
      rw [hu, hv]; push_cast; linarith
    have hbu_av : b' * u = a' * v := by exact_mod_cast hbu_avZ
    have ha_dvd_bu : a' ∣ b' * u := ⟨v, by rw [hbu_av]⟩
    have ha_dvd_u : a' ∣ u := hcop.dvd_of_dvd_mul_left ha_dvd_bu
    set q : ℕ := u / a'
    have haq : a' * q = u := Nat.mul_div_cancel' ha_dvd_u
    have hbq : b' * q = v := by
      have h1 : a' * (b' * q) = a' * v := by
        calc a' * (b' * q) = b' * (a' * q) := by ring
          _ = b' * u := by rw [haq]
          _ = a' * v := hbu_av
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a') h1
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · rw [hq0, mul_zero] at haq
        omega
      · exact hqpos
    have hq_le : q ≤ Nat.floor (5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) / (Y : ℝ)) + 1 := by
      have hYq : Y * q ≤ u := by
        calc Y * q ≤ a' * q := Nat.mul_le_mul_right q haY
          _ = u := haq
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
      have hu_le : (u : ℝ) ≤ 5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) := by
        have : ((u : ℤ) : ℝ) = (((m * n : ℕ) : ℤ) - N : ℝ) := by exact_mod_cast hu
        have hmn_le' := hmn_le
        push_cast at this hmn_le' ⊢
        linarith
      have hqR : (q : ℝ) ≤ 5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) / (Y : ℝ) := by
        rw [le_div_iff₀ hYpos]
        have hYqR : (q : ℝ) * (Y : ℝ) ≤ (u : ℝ) := by
          have : ((Y * q : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hYq
          push_cast at this; linarith
        linarith
      exact le_trans (Nat.le_floor hqR) (Nat.le_succ _)
    refine ⟨q, Finset.mem_Icc.mpr ⟨hq1, hq_le⟩, ?_, ?_⟩
    · rw [← hu, ← haq]; push_cast; ring
    · rw [← hv, ← hbq]; push_cast; ring

/-! ## Section 4: Split excision pieces and main theorem `excise127` -/

private lemma sum6_add3_127 (A B C : Finset ℕ) (f g h : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C,
        (f a b m r n s + g a b m r n s + h a b m r n s)) =
      (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a b m r n s) +
      (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, g a b m r n s) +
      (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, h a b m r n s) := by
  simp only [Finset.sum_add_distrib]

private def exW127 (η : ℝ → ℝ) (h α βc : ℕ → ℂ) (Y a' b' m r n s : ℕ) : ℂ :=
  ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
    α m * star (α r) * βc n * star (βc s)

private def exPQ127 (N : ℤ) (a b c₂ d₂ Y a' b' m r n s : ℕ) : Prop :=
  ∃ q ∈ Finset.Icc 1
      (Nat.floor (5 * (((Finset.Ioc a b).sup id * (Finset.Ioc c₂ d₂).sup id : ℕ) : ℝ) /
        (Y : ℝ)) + 1),
    ((m * n : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ) ∧
    ((r * s : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ)

private def exPprim127 (a' b' m r n s : ℕ) : Prop :=
  Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧ Nat.Coprime r n

private def exTerm127 (x A₀ : ℝ) (N : ℤ) (η ψ : ℝ → ℝ) (h α βc : ℕ → ℂ)
    (a b c₂ d₂ Y a' b' m r n s : ℕ) : ℂ :=
  (if exPQ127 N a b c₂ d₂ Y a' b' m r n s then exW127 η h α βc Y a' b' m r n s else 0) -
    exW127 η h α βc Y a' b' m r n s *
      Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
    (if exPprim127 a' b' m r n s then
      exW127 η h α βc Y a' b' m r n s *
        Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
    else 0)

private def exT1_127 (N : ℤ) (α βc : ℕ → ℂ) (a' b' m r n s : ℕ) : ℝ :=
  if ¬ Nat.Coprime a' b' ∧
      0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
      (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
      (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
  then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0

private def exT2_127 (x A₀ : ℝ) (N : ℤ) (ψ : ℝ → ℝ) (α βc : ℕ → ℂ)
    (Y a' b' m r n s : ℕ) : ℝ :=
  if ¬ Nat.Coprime a' b' then
    ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
      ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
  else 0

private def exT3_127 (x A₀ : ℝ) (N : ℤ) (η ψ : ℝ → ℝ) (α βc : ℕ → ℂ)
    (Y a' b' m r n s : ℕ) : ℝ :=
  if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
    η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
      ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
      ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
  else 0

private lemma excise_diff_eq127 {x A₀ ζ : ℝ} {N : ℤ} {k M₁ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α βc : ℕ → ℂ}
    (hY : 1 ≤ Y)
    (hαsupp : ∀ m, ¬ (M₁ < m ∧ m ≤ 2 * M₁ ∧
      (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs) → α m = 0) :
    ((QYR x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y : ℝ) : ℂ) -
        QmajYR x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y -
        SminPrimR x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc =
      ∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ AYR x N k lam Y,
        ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b,
        ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          exTerm127 x A₀ N η ψ h α βc a b c₂ d₂ Y a' b' m r n s := by
  set A := AYR x N k lam Y
  set I₁ := Finset.Ioc a b
  set I₂ := Finset.Ioc c₂ d₂
  have hQmaj_eq : QmajYR x N k lam η ψ A₀ h I₁ I₂ α βc Y =
      ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        exW127 η h α βc Y a' b' m r n s *
          Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' := by
    unfold QmajYR
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    unfold exW127; ring
  have hSmin_eq : SminPrimR x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc =
      ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if exPprim127 a' b' m r n s then
          exW127 η h α βc Y a' b' m r n s *
            Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        else 0 := by
    unfold SminPrimR
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    set I₁r := I₁.filter (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
      Nat.Coprime m N.natAbs)
    have hrm_zero : ∀ m ∈ I₁, m ∉ I₁r → α m = 0 := by
      intro m hm hmr
      apply hαsupp m
      intro hcond
      apply hmr
      exact Finset.mem_filter.mpr ⟨hm, hcond.2.2⟩
    have hr_sum : ∀ m,
        (∑ r ∈ I₁r, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if exPprim127 a' b' m r n s then
            exW127 η h α βc Y a' b' m r n s *
              Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0) =
        ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if exPprim127 a' b' m r n s then
            exW127 η h α βc Y a' b' m r n s *
              Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0 := by
      intro m
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hrr => ?_
      have hαr : α r = 0 := hrm_zero r hr hrr
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
      simp [exW127, hαr]
    calc _ = ∑ m ∈ I₁r, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
              if exPprim127 a' b' m r n s then
                exW127 η h α βc Y a' b' m r n s *
                  Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
              else 0 := Finset.sum_congr rfl fun m _ => by
                refine (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
                  Finset.sum_congr rfl fun s _ => ?_).trans (hr_sum m)
                unfold exPprim127 exW127; split_ifs <;> rfl
      _ = _ := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hmr => ?_
          have hαm : α m = 0 := hrm_zero m hm hmr
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ =>
            Finset.sum_eq_zero fun s _ => ?_
          simp [exW127, hαm]
  rw [QYR_expand127 hY, hQmaj_eq, hSmin_eq, sum6_sub127 A I₁ I₂, sum6_sub127 A I₁ I₂]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  unfold exTerm127 exPQ127 exW127
  rfl

private lemma excise_pt_bound127 {x A₀ B₀ θ₂ ζ : ℝ} {N : ℤ}
    {k M₁ M₂ a b c₂ d₂ Y a' b' m r n s : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α βc : ℕ → ℂ}
    (hF : Family x k lam B₀ θ₂) (hB0pos : 0 < B₀) (hL1 : 1 < Real.log x)
    (hη : IsBump η) (hψ : IsCutoff ψ) (hh : ∀ u, ‖h u‖ ≤ 1)
    (hN : N ≠ 0) (hN_lt_x34 : (N.natAbs : ℝ) < x ^ (3 / 4 : ℝ))
    (hX34 : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ))
    (hMa : M₁ ≤ a) (hMc : M₂ ≤ c₂) (hk : 1 ≤ k) (hY : 1 ≤ Y)
    (h5Yexp : 5 * (Y : ℝ) ≤ Real.exp (Real.log x ^ ζ))
    (hαsupp : ∀ u, ¬ (M₁ < u ∧ u ≤ 2 * M₁ ∧
      (u = 1 ∨ Real.exp (Real.log x ^ ζ) < (u.minFac : ℝ)) ∧ Nat.Coprime u N.natAbs) → α u = 0)
    (h36_alg : ∀ a'' ∈ AYR x N k lam Y, ∀ b'' ∈ AYR x N k lam Y, Nat.Coprime a'' b'' →
      ∀ m' ∈ Finset.Ioc a b, ∀ r' ∈ Finset.Ioc a b,
      ∀ n' ∈ Finset.Ioc c₂ d₂, ∀ s' ∈ Finset.Ioc c₂ d₂,
        α m' ≠ 0 → α r' ≠ 0 → βc n' ≠ 0 → βc s' ≠ 0 →
        ((b'' : ℤ) * m' * n' - (a'' : ℤ) * r' * s' = ((b'' : ℤ) - (a'' : ℤ)) * N →
          Nat.gcd b'' s' = 1 ∧ Nat.gcd a'' n' = 1) ∧
        (b'' * m' * n' = a'' * r' * s' → b'' ∣ s' ∧ a'' ∣ n'))
    (ha' : a' ∈ AYR x N k lam Y) (hb' : b' ∈ AYR x N k lam Y)
    (hm : m ∈ Finset.Ioc a b) (hr : r ∈ Finset.Ioc a b)
    (hn : n ∈ Finset.Ioc c₂ d₂) (hs : s ∈ Finset.Ioc c₂ d₂) :
    ‖exTerm127 x A₀ N η ψ h α βc a b c₂ d₂ Y a' b' m r n s‖ ≤
      exT1_127 N α βc a' b' m r n s + exT2_127 x A₀ N ψ α βc Y a' b' m r n s +
        exT3_127 x A₀ N η ψ α βc Y a' b' m r n s := by
  set I₁ := Finset.Ioc a b
  set I₂ := Finset.Ioc c₂ d₂
  set W := exW127 η h α βc Y a' b' m r n s
  set T1 := exT1_127 N α βc a' b' m r n s
  set T2 := exT2_127 x A₀ N ψ α βc Y a' b' m r n s
  set T3 := exT3_127 x A₀ N η ψ α βc Y a' b' m r n s
  have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
  have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
  have hT1_nonneg : 0 ≤ T1 := by dsimp [T1, exT1_127]; split_ifs <;> positivity
  have hT2_nonneg : 0 ≤ T2 := by dsimp [T2, exT2_127]; split_ifs <;> positivity
  have hT3_nonneg : 0 ≤ T3 := by
    dsimp [T3, exT3_127]; split_ifs
    · have := hηa.1; have := hηb.1; positivity
    · exact le_rfl
  have hnonneg : 0 ≤ T1 + T2 + T3 := by linarith
  have hW_norm_η : ‖W‖ ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
      ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ := by
    have hhh : ‖h a'‖ * ‖h b'‖ ≤ 1 := by
      have h1 := hh a'; have h2 := hh b'; have h3 := norm_nonneg (h a'); have h4 := norm_nonneg (h b')
      nlinarith only [h1, h2, h3, h4]
    have hrest : 0 ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        (‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖) := by
      have := hηa.1; have := hηb.1; positivity
    simp only [W, exW127, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
      abs_of_nonneg hηa.1, abs_of_nonneg hηb.1]
    calc η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
          ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖
        = (‖h a'‖ * ‖h b'‖) * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖)) := by ring
      _ ≤ 1 * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖)) := mul_le_mul_of_nonneg_right hhh hrest
      _ = _ := by ring
  have hW_norm : ‖W‖ ≤ ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ := by
    have hηη : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 := by
      nlinarith only [hηa.1, hηa.2, hηb.1, hηb.2]
    have hrest : 0 ≤ ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ := by positivity
    calc ‖W‖ ≤ (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ))) *
            (‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖) := by linarith
      _ ≤ 1 * (‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖) := mul_le_mul_of_nonneg_right hηη hrest
      _ = _ := one_mul _
  unfold exTerm127
  by_cases hnz : α m ≠ 0 ∧ α r ≠ 0 ∧ βc n ≠ 0 ∧ βc s ≠ 0
  swap
  · have hW0 : exW127 η h α βc Y a' b' m r n s = 0 := by
      simp only [not_and_or, not_not] at hnz
      rcases hnz with h1 | h1 | h1 | h1 <;> simp [exW127, h1]
    simp [hW0]; exact hnonneg
  obtain ⟨hαm, hαr, hβn, hβs⟩ := hnz
  obtain ⟨⟨ha'Y, ha'4⟩, _, _, _⟩ := HA.AY_facts hF hB0pos hL1 (AYR_subset_AY127 hF hB0pos hL1 hY ha')
  obtain ⟨⟨hb'Y, hb'4⟩, _, hb'card, _⟩ :=
    HA.AY_facts hF hB0pos hL1 (AYR_subset_AY127 hF hB0pos hL1 hY hb')
  have ha'1 : 1 ≤ a' := le_trans hY ha'Y
  have hb'1 : 1 ≤ b' := le_trans hY hb'Y
  by_cases hcop : Nat.Coprime a' b'
  · have hm1 : M₁ < m := lt_of_le_of_lt hMa (Finset.mem_Ioc.mp hm).1
    have hn1 : M₂ < n := lt_of_le_of_lt hMc (Finset.mem_Ioc.mp hn).1
    have hmnR : ((M₁ : ℝ) * (M₂ : ℝ)) ≤ ((m * n : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul (by exact_mod_cast hm1.le) (by exact_mod_cast hn1.le)
        (by positivity) (by positivity)
    have hNR : (N : ℝ) ≤ (N.natAbs : ℝ) := by
      have e : (N.natAbs : ℝ) = |(N : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [e]; exact le_abs_self _
    have hmn_pos : 0 < ((m * n : ℕ) : ℤ) - N := by
      have : (N : ℝ) < ((m * n : ℕ) : ℝ) :=
        lt_of_le_of_lt hNR (lt_of_lt_of_le hN_lt_x34 (le_trans hX34 hmnR))
      have : (N : ℤ) < ((m * n : ℕ) : ℤ) := by exact_mod_cast this
      omega
    have hrs_pos : 0 < ((r * s : ℕ) : ℤ) - N := by
      have hr1 : M₁ < r := lt_of_le_of_lt hMa (Finset.mem_Ioc.mp hr).1
      have hs1 : M₂ < s := lt_of_le_of_lt hMc (Finset.mem_Ioc.mp hs).1
      have hrsR : ((M₁ : ℝ) * (M₂ : ℝ)) ≤ ((r * s : ℕ) : ℝ) := by
        push_cast; exact mul_le_mul (by exact_mod_cast hr1.le) (by exact_mod_cast hs1.le)
          (by positivity) (by positivity)
      have : (N : ℝ) < ((r * s : ℕ) : ℝ) :=
        lt_of_le_of_lt hNR (lt_of_lt_of_le hN_lt_x34 (le_trans hX34 hrsR))
      have : (N : ℤ) < ((r * s : ℕ) : ℤ) := by exact_mod_cast this
      omega
    have hmn_le : (((m * n : ℕ) : ℤ) - N : ℝ) ≤ 5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) := by
      have hm_sup : m ≤ I₁.sup id := Finset.le_sup (f := id) hm
      have hn_sup : n ≤ I₂.sup id := Finset.le_sup (f := id) hn
      have hmn_sup : ((m * n : ℕ) : ℝ) ≤ ((I₁.sup id * I₂.sup id : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul hm_sup hn_sup
      have hNneg : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
        have e : (N.natAbs : ℝ) = |(N : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [e]; exact neg_le_abs _
      have hN_le_mn : (N.natAbs : ℝ) ≤ ((m * n : ℕ) : ℝ) :=
        le_trans hN_lt_x34.le (le_trans hX34 hmnR)
      push_cast at hmn_sup ⊢
      have h0 : (0 : ℝ) ≤ ((m * n : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at h0 hN_le_mn
      linarith
    have hPQ_iff := coprime_PQR_iff127 hY ha'Y hcop hmn_pos hrs_pos hmn_le
    have hab : |(b' : ℤ) - (a' : ℤ)| ≤ 4 * (Y : ℤ) := by rw [abs_le]; omega
    have hsplit := KcShiftSharp.Wrap.arc_split_shift (x := x) (A₀ := A₀) hN hY hψ.2.1
      ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' hab
    have hsub_eq :
        (if exPQ127 N a b c₂ d₂ Y a' b' m r n s then W else 0) -
          W * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' =
          W * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' := by
      have h1 : (if exPQ127 N a b c₂ d₂ Y a' b' m r n s then W else 0) =
          W * (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N then 1 else 0) := by
        by_cases hq : exPQ127 N a b c₂ d₂ Y a' b' m r n s
        · have hq' := hPQ_iff.mp hq
          simp only [hq, hq', ↓reduceIte, mul_one]
        · have hq' : ¬ ((b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N) :=
            fun h => hq (hPQ_iff.mpr h)
          simp only [hq, hq', ↓reduceIte, mul_zero]
      rw [h1, ← hsplit]; ring
    rw [hsub_eq]
    by_cases hpr : exPprim127 a' b' m r n s
    · simp only [W, hpr, ↓reduceIte, sub_self, norm_zero]; exact hnonneg
    · simp only [hpr, ↓reduceIte, sub_zero]
      by_cases hbn : Nat.Coprime b' s ∧ Nat.Coprime a' n
      · have hnc : ¬ (Nat.Coprime m s ∧ Nat.Coprime r n) :=
          fun h => hpr ⟨hcop, hbn.1, hbn.2, h.1, h.2⟩
        have hb1 : 1 < b' := by
          by_contra hle1
          have hb_eq1 : b' = 1 := by omega
          rw [hb_eq1, Nat.primeFactors_one, Finset.card_empty] at hb'card
          omega
        have hm_rough : m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ) := by
          by_contra hc; exact hαm (hαsupp m (fun h => hc h.2.2.1))
        have hr_rough : r = 1 ∨ Real.exp (Real.log x ^ ζ) < (r.minFac : ℝ) := by
          by_contra hc; exact hαr (hαsupp r (fun h => hc h.2.2.1))
        have hmN : Nat.Coprime m N.natAbs := by
          by_contra hc; exact hαm (hαsupp m (fun h => hc h.2.2.2))
        have hrN : Nat.Coprime r N.natAbs := by
          by_contra hc; exact hαr (hαsupp r (fun h => hc h.2.2.2))
        have hzero : b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n :=
          (h36_alg a' ha' b' hb' hcop m hm r hr n hn s hs hαm hαr hβn hβs).2
        have hHmin0 := Hmin_eq_zero_of_noncop_ms_rn127 (A₀ := A₀) hN hY hψ hb1
          hm_rough hr_rough hmN hrN hzero hbn.1 h5Yexp hnc
        rw [hHmin0, mul_zero, norm_zero]; exact hnonneg
      · have hgt : 1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n := by
          have hgb0 : 0 < Nat.gcd b' s := Nat.gcd_pos_of_pos_left s (by omega)
          have hga0 : 0 < Nat.gcd a' n := Nat.gcd_pos_of_pos_left n (by omega)
          by_cases h1 : Nat.Coprime b' s
          · right; have h2 : Nat.gcd a' n ≠ 1 := fun h => hbn ⟨h1, h⟩; omega
          · left; have h2 : Nat.gcd b' s ≠ 1 := h1; omega
        have hne_t : (b' : ℤ) * m * n - (a' : ℤ) * r * s ≠ ((b' : ℤ) - (a' : ℤ)) * N := by
          intro heq
          have h1 := (h36_alg a' ha' b' hb' hcop m hm r hr n hn s hs hαm hαr hβn hβs).1 heq
          rcases hgt with h | h <;> omega
        simp only [hne_t, ↓reduceIte] at hsplit
        have hHmin_eq : Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' =
            - Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' :=
          eq_neg_of_add_eq_zero_right hsplit
        rw [hHmin_eq, norm_mul, norm_neg]
        have hle3 : ‖W‖ * ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤ T3 := by
          dsimp [T3, exT3_127]
          simp only [eq_true hcop, hgt, and_self, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right hW_norm_η (norm_nonneg _)
        linarith
  · have hpr_false : ¬ exPprim127 a' b' m r n s := fun h => hcop h.1
    simp only [hpr_false, ↓reduceIte, sub_zero]
    have htri := norm_sub_le (if exPQ127 N a b c₂ d₂ Y a' b' m r n s then W else 0)
      (W * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b')
    have h1 : ‖if exPQ127 N a b c₂ d₂ Y a' b' m r n s then W else 0‖ ≤ T1 := by
      by_cases hq : exPQ127 N a b c₂ d₂ Y a' b' m r n s
      · simp only [hq, ↓reduceIte]
        obtain ⟨q, hqI, h1q, h2q⟩ := hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
        have ha0Z : (a' : ℤ) ≠ 0 := by exact_mod_cast (by omega : a' ≠ 0)
        have hb0Z : (b' : ℤ) ≠ 0 := by exact_mod_cast (by omega : b' ≠ 0)
        have hpos : 0 < ((m * n : ℕ) : ℤ) - N := by rw [h1q]; positivity
        have hda : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := ⟨q, h1q⟩
        have hdb : (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N := ⟨q, h2q⟩
        have hdiv : (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ) := by
          rw [h1q, h2q, Int.mul_ediv_cancel_left _ ha0Z, Int.mul_ediv_cancel_left _ hb0Z]
        dsimp [T1, exT1_127]
        split_ifs with hcond
        · exact hW_norm
        · exact absurd ⟨hcop, hpos, hda, hdb, hdiv⟩ hcond
      · simp only [hq, ↓reduceIte, norm_zero]; exact hT1_nonneg
    have h2 : ‖W * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤ T2 := by
      dsimp [T2, exT2_127]
      simp only [eq_false hcop, not_false_eq_true, ↓reduceIte, norm_mul]
      exact mul_le_mul_of_nonneg_right hW_norm (norm_nonneg _)
    linarith

private lemma excise_S2_bound127 {C₃₁ : ℝ} (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x δ ε₁ θ₂ C E ζ ζβ B₀ A₀ : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {ψ : ℝ → ℝ} {α βc : ℕ → ℂ}
    (hδ0 : 0 < δ) (hB2 : 2 ≤ B₀) (hA₀ : 0 < A₀) (hBEA : E + 4 * C + 3 + 3 * A₀ ≤ B₀)
    (hψ : IsCutoff ψ) (hxpos : 0 < x) (hN : N ≠ 0)
    (hL20 : Real.exp 20 ≤ Real.log x) (hL1 : 1 < Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hV2 : 1 ≤ (900 : ℝ) ^ k * VmassR x N k lam ^ 2)
    (hD : TIIData127 x N k lam B₀ δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc)
    (hY : 1 ≤ Y) :
    (∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ AYR x N k lam Y,
      ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        exT2_127 x A₀ N ψ α βc Y a' b' m r n s) ≤
      7168 * (32 * C₃₁ * (8 : ℝ) ^ k) * (900 : ℝ) ^ k * VmassR x N k lam ^ 2 *
        ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  set A := AYR x N k lam Y
  set I₁ := Finset.Ioc a b
  set I₂ := Finset.Ioc c₂ d₂
  set L := Real.log x
  set C35 : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k
  have hC35 : 0 < C35 := by positivity
  have hLpos : 0 < L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hB0pos : 0 < B₀ := by linarith
  have hF := hD.1
  obtain ⟨_, _, _, _, _, hmark, _, _, _, _, _⟩ := data_setup127 hδ0 hB2 hxpos hL20 hLk hD
  set Mp : ℝ := 224 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀) with hMp
  have hMp0 : 0 ≤ Mp := by positivity
  have h1 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      exT2_127 x A₀ N ψ α βc Y a' b' m r n s) =
      ∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
        ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
            ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ := by
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases hcop : Nat.Coprime a' b'
    · simp only [eq_true hcop, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
      simp only [exT2_127, eq_true hcop, not_true_eq_false, ↓reduceIte]
    · simp only [eq_false hcop, not_false_eq_true, ↓reduceIte]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      simp only [exT2_127, eq_false hcop, not_false_eq_true, ↓reduceIte]
  rw [h1]
  have h2 : (∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
      ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
          ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
      Mp * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
    calc _ ≤ ∑ a' ∈ A, ∑ _b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'), Mp := by
          refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
          have hb'A : b' ∈ A := (Finset.mem_filter.mp hb').1
          have ha'facts := (HA.AY_facts hF hB0pos hL1 (AYR_subset_AY127 hF hB0pos hL1 hY ha')).1
          exact noncop_Qmaj_pair_le127 hψ hN hY hL1.le hA₀ hC35 (le_trans hY ha'facts.1) ha'facts.2
            (fun t₀ => lem35_core127 hC31 h31 hδ0 hB2 hxpos hL20 hLk hD hY ha' hb'A t₀)
      _ = Mp * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hQ1 : 1 ≤ L ^ B₀ := Real.one_le_rpow hL1.le hB0pos.le
  have hcount := HA.noncop_pairs_le A Y (L ^ B₀) hQ1
    (fun a' ha' => by
      have := (HA.AY_facts hF hB0pos hL1 (AYR_subset_AY127 hF hB0pos hL1 hY ha')).1
      exact ⟨le_trans hY this.1, this.2⟩)
    (fun a' ha' p hp hpa => (hmark Y hY a' p ha' hp hpa).1)
  have hLexp : L ^ (4 * C + 3 + 3 * A₀) / L ^ B₀ ≤ L ^ (-E) := by
    rw [← Real.rpow_sub hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  calc _ ≤ Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) :=
        le_trans h2 (mul_le_mul_of_nonneg_left hcount hMp0)
    _ = 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (4 * C + 3 + 3 * A₀) / L ^ B₀) := by
        rw [hMp]; field_simp [hYpos.ne']; ring
    _ ≤ 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLexp (by positivity)
    _ ≤ 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
          ((900 : ℝ) ^ k * VmassR x N k lam ^ 2) :=
        le_mul_of_one_le_right (by positivity) hV2
    _ = 7168 * C35 * (900 : ℝ) ^ k * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) := by ring

private lemma excise_S1_bound127 {C₃₁ : ℝ} (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x δ ε₁ θ₂ C E ζ ζβ B₀ : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {α βc : ℕ → ℂ}
    (hδ0 : 0 < δ) (hB4 : 4 ≤ B₀) (hBE : E + 4 * C + 3 ≤ B₀) (hk : 1 ≤ k)
    (hx3 : 3 ≤ x) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    (hL20 : Real.exp 20 ≤ Real.log x) (hL30 : 30 ≤ Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hD : TIIData127 x N k lam B₀ δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc)
    (hY : 1 ≤ Y) :
    (∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ AYR x N k lam Y,
      ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        exT1_127 N α βc a' b' m r n s) ≤
      (1024 * C₃₁ * (8 : ℝ) ^ k * (900 : ℝ) ^ k) * VmassR x N k lam ^ 2 *
        ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  set A := AYR x N k lam Y
  set I₁ := Finset.Ioc a b
  set I₂ := Finset.Ioc c₂ d₂
  have heq : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      exT1_127 N α βc a' b' m r n s) =
      ∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
        QpairAbs N I₁ I₂ α βc a' b' := by
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b' _ => ?_
    unfold QpairAbs
    by_cases hcop : Nat.Coprime a' b'
    · simp only [eq_true hcop, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
      simp only [exT1_127, eq_true hcop, not_true_eq_false, false_and, ↓reduceIte]
    · simp only [eq_false hcop, not_false_eq_true, ↓reduceIte]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      unfold exT1_127
      by_cases hc : 0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
          (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
          (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
      · simp only [eq_false hcop, not_false_eq_true, eq_true hc, and_self, ↓reduceIte]
      · simp only [eq_false hc, and_false, ↓reduceIte]
  rw [heq]
  exact lem32_core127 hC31 h31 hδ0 hB4 hBE hk hx3 hN hNx hL20 hL30 hLk hD hY

private lemma excise127_at_x {C₃₁ : ℝ} (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x δ ε₁ θ₂ ζ C E B₀ A₀ ζβ : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α βc : ℕ → ℂ}
    (hθ₂0 : 0 < θ₂) (hδ0 : 0 < δ) (hA₀ : 0 < A₀) (hB4 : 4 ≤ B₀)
    (hBE : E + 4 * C + 3 ≤ B₀) (hBEA : E + 4 * C + 3 + 3 * A₀ ≤ B₀)
    (hk : 1 ≤ k) (hη : IsBump η) (hψ : IsCutoff ψ) (hh : ∀ u, ‖h u‖ ≤ 1)
    (hx3 : 3 ≤ x) (hL20 : Real.exp 20 ≤ Real.log x) (hL30 : 30 ≤ Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hLζ : 4 * Real.log x ^ θ₂ ≤ Real.log x ^ ζ)
    (hLgap : (2 * (k : ℝ) + 5) * Real.log x ^ θ₂ ≤ Real.log x ^ ζ)
    (hx35 : x ^ (3 / 5 : ℝ) ≤ x / 100)
    (hN : N ≠ 0) (hN35 : (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ))
    (hD : TIIData127 x N k lam B₀ δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc)
    (hY : 1 ≤ Y) (hne : (AYR x N k lam Y).Nonempty) :
    ‖((QYR x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y : ℝ) : ℂ) -
        QmajYR x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y -
        SminPrimR x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc‖ ≤
      ((1024 * C₃₁ * (8 : ℝ) ^ k * (900 : ℝ) ^ k) +
        (7168 * (32 * C₃₁ * (8 : ℝ) ^ k) + (229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k)) * (900 : ℝ) ^ k) *
        VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  have hxpos : 0 < x := by linarith
  set L := Real.log x
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hB2 : 2 ≤ B₀ := by linarith
  have hB0pos : 0 < B₀ := by linarith
  have hNx : (N.natAbs : ℝ) ≤ x := by linarith
  have hN_lt_x34 : (N.natAbs : ℝ) < x ^ (3 / 4 : ℝ) :=
    lt_of_le_of_lt hN35 (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num))
  have hF := hD.1
  have hX34 := hD.2.2.2.1
  have hMa := hD.2.2.2.2.2.1
  have hMc := hD.2.2.2.2.2.2.2.2.1
  have hαsupp := hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hLθ : 0 ≤ L ^ θ₂ := by positivity
    have h2k : 2 * L ^ θ₂ ≤ 32 * (k : ℝ) * L ^ θ₂ :=
      mul_le_mul_of_nonneg_right (by linarith) hLθ
    have h2 : 2 * lam k ≤ L := by linarith [hF.2.1, hLk]
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr h2
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hV2 : 1 ≤ (900 : ℝ) ^ k * VmassR x N k lam ^ 2 :=
    VmassR_sq_lower127 hx3 hN hNx hF hB4 hL20 hL30 hk5
  have h5Yexp : 5 * (Y : ℝ) ≤ Real.exp (L ^ ζ) := by
    obtain ⟨a₀, ha₀⟩ := hne
    have ha₀_AY : a₀ ∈ AY x N k lam Y := AYR_subset_AY127 hF hB0pos hL1 hY ha₀
    have hYa₀ : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (HA.AY_facts hF hB0pos hL1 ha₀_AY).1.1
    have ha₀_exp : (a₀ : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
      HA.AY_le_exp hF hB0pos hL1 ha₀_AY
    have h5e4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1.le hθ₂0.le
    have hexp_le : 2 * (k : ℝ) * L ^ θ₂ + 4 ≤ L ^ ζ := by
      have : 2 * (k : ℝ) * L ^ θ₂ + 5 * L ^ θ₂ = (2 * (k : ℝ) + 5) * L ^ θ₂ := by ring
      linarith
    calc 5 * (Y : ℝ) ≤ 5 * Real.exp (2 * (k : ℝ) * L ^ θ₂) := by linarith
      _ ≤ Real.exp 4 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul_of_nonneg_right h5e4 (Real.exp_nonneg _)
      _ = Real.exp (2 * (k : ℝ) * L ^ θ₂ + 4) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr hexp_le
  obtain ⟨h36_alg, h36_sum⟩ :=
    lem36_core127 hC31 h31 hδ0 hB2 hA₀ hη hψ hN hxpos hL20 hLζ hLk hD hY
  have hS1 := excise_S1_bound127 hC31 h31 hδ0 hB4 hBE hk hx3 hN hNx hL20 hL30 hLk hD hY
  have hS2 := excise_S2_bound127 hC31 h31 hδ0 hB2 hA₀ hBEA hψ hxpos hN hL20 hL1 hLk hV2 hD hY
  set C32 : ℝ := 1024 * C₃₁ * (8 : ℝ) ^ k * (900 : ℝ) ^ k
  set C35 : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k
  set C36 : ℝ := 229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k
  have hS3 : (∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ AYR x N k lam Y,
      ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        exT3_127 x A₀ N η ψ α βc Y a' b' m r n s) ≤
      C36 * (900 : ℝ) ^ k * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hLexp : L ^ (4 * C + 3 + 3 * A₀ - B₀) ≤ L ^ (-E) :=
      Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
    calc _ ≤ C36 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀ - B₀) := h36_sum
      _ ≤ C36 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
          mul_le_mul_of_nonneg_left hLexp (by positivity)
      _ ≤ C36 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ((900 : ℝ) ^ k * VmassR x N k lam ^ 2) :=
          le_mul_of_one_le_right (by positivity) hV2
      _ = C36 * (900 : ℝ) ^ k * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (-E) := by ring
  rw [excise_diff_eq127 hY hαsupp]
  have hpt_sum :
      (∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ AYR x N k lam Y,
        ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b,
        ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          ‖exTerm127 x A₀ N η ψ h α βc a b c₂ d₂ Y a' b' m r n s‖) ≤
      (∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ AYR x N k lam Y,
        ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b,
        ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          (exT1_127 N α βc a' b' m r n s + exT2_127 x A₀ N ψ α βc Y a' b' m r n s +
            exT3_127 x A₀ N η ψ α βc Y a' b' m r n s)) :=
    Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' =>
      Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
      Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs =>
        excise_pt_bound127 hF hB0pos hL1 hη hψ hh hN hN_lt_x34 hX34 hMa hMc hk hY h5Yexp
          hαsupp h36_alg ha' hb' hm hr hn hs
  have hstep := (norm_sum6_le127 _ _ _ _).trans (hpt_sum.trans_eq
    (sum6_add3_127 (AYR x N k lam Y) (Finset.Ioc a b) (Finset.Ioc c₂ d₂)
      (exT1_127 N α βc) (exT2_127 x A₀ N ψ α βc Y) (exT3_127 x A₀ N η ψ α βc Y)))
  linarith only [hstep, hS1, hS2, hS3]

theorem excise127 : Excise127Stmt := by
  intro θ₂ ζ ι ϱ δ C E ε₁ ζβ k hP η ψ hη hψ
  have hP' := hP
  obtain ⟨hθ₂0, hθ₂h, hθ₂ζ, _hζ1, _hζ56, hι0, _hθιϱ, _hϱ1, hδ0, _hδ1, hC, hE,
    hε10, _hε1δ, _hζβ, _hF, hk, _hιk⟩ := hP'
  obtain ⟨_, _, _, _, _, hA0_gt1, _, _, hB36, hB50, _, _, _, _⟩ := paramHyp127_facts hP
  set A₀ := A0127 C E ζ ζβ ι ϱ k
  set B₀ := B0127 C E ζ ζβ ι ϱ ε₁ k
  have hA₀ : 0 < A₀ := by linarith
  have hB4 : 4 ≤ B₀ := by linarith
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  have hBE : E + 4 * C + 3 ≤ B₀ := by linarith
  have hBEA : E + 4 * C + 3 + 3 * A₀ ≤ B₀ := by linarith
  obtain ⟨C₃₁, hC31, h31⟩ := HA.tau_sq_prog
  set C32 : ℝ := 1024 * C₃₁ * (8 : ℝ) ^ k * (900 : ℝ) ^ k
  set C35 : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k
  set C36 : ℝ := 229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k
  have hC32 : 0 < C32 := by positivity
  have hC35 : 0 < C35 := by positivity
  have hC36 : 0 < C36 := by
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  obtain ⟨xR, hxR_3, hxR⟩ := x_large_127 (k := k) hδ0 hε10 hθ₂0 hθ₂h hθ₂ζ hk
  have hθ₂1 : θ₂ < 1 := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set L_extra : ℝ :=
    max (max ((32 * (k : ℝ)) ^ (1 / (1 - θ₂))) ((4 : ℝ) ^ (1 / (ζ - θ₂))))
      (((2 * (k : ℝ) + 5) : ℝ) ^ (1 / (ζ - θ₂)))
  set x₀ : ℝ := max xR (Real.exp L_extra)
  have hx₀3 : 3 ≤ x₀ := le_trans hxR_3 (le_max_left _ _)
  refine ⟨C32 + (7168 * C35 + C36) * (900 : ℝ) ^ k, by positivity, x₀, hx₀3, fun x hx => ?_⟩
  have hxR' : xR ≤ x := le_trans (le_max_left _ _) hx
  have hxE' : Real.exp L_extra ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₀3 hx
  have hxpos : 0 < x := by linarith
  obtain ⟨hL20, hL30, _, _, _, hx35, _⟩ := hxR x hxR'
  set L := Real.log x with hLdef
  have hL_extra : L_extra ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact hxE'
  have hL1 : 1 < L := by linarith
  have hLk : 32 * (k : ℝ) * L ^ θ₂ ≤ L := by
    have h := HA.rpow_gap (a := θ₂) (b := 1) (K := 32 * (k : ℝ)) hθ₂1 (by positivity) hL1.le
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_extra))
    rwa [Real.rpow_one] at h
  have hLζ : 4 * L ^ θ₂ ≤ L ^ ζ :=
    HA.rpow_gap hθ₂ζ (by norm_num) hL1.le
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_extra))
  have hLgap : (2 * (k : ℝ) + 5) * L ^ θ₂ ≤ L ^ ζ :=
    HA.rpow_gap hθ₂ζ (by positivity) hL1.le (le_trans (le_max_right _ _) hL_extra)
  intro N hN hN35 lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY hne
  exact excise127_at_x hC31 h31 hθ₂0 hδ0 hA₀ hB4 hBE hBEA hk hη hψ hh hx3 hL20 hL30 hLk hLζ
    hLgap hx35 hN hN35 hD hY hne

end KcShiftCor127
