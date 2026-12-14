import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APDefs
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part010

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/APBeta.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# The high smooth part of the convolution in the fixed progression

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 009 and 010,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).

Restricting to n congruent to 53 modulo 120 excludes the singular point 1.
On this interval the shift n ↦ n − 1 is injective and maps a congruence
class modulo a discarded modulus into the exceptional set. Two applications
of Cauchy–Schwarz then separate the divisor moments of n and n − 1.
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem ap_divisorPower_total_bound {X : ℕ} (hX : 0 < X) (J : ℕ) :
    (∑ r ∈ Ioc 0 X, (r.divisors.card : ℝ) ^ J) ≤ (X : ℝ) * (1 + Real.log X) ^ (2 ^ J - 1) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  simpa only [fouvryTau_two, Nat.floor_natCast] using sum_fouvryTau_pow_le_real (k := 2) (by decide) J hX'

private theorem ap_shiftArgument_of_congruence {n H q : ℕ} (h : n ≡ H [MOD q]) :
    q ∣ ablShiftedDivisorArgument H n := by
  obtain ⟨k, hk⟩ := dvd_neg.mpr (Nat.modEq_iff_dvd.mp h)
  refine ⟨k.natAbs, ?_⟩
  simpa only [ablShiftedDivisorArgument, neg_sub, Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hk

private theorem ap_fourth_norm_highSmoothCongruence_le {P : Finset ℕ} {H D : ℕ} (hH : 0 < H) (hD : D ≤ H)
    (Y : ℝ) (I R : Finset ℕ) (hI : I ⊆ Ioo 1 H) (hR : R ⊆ ablHighSmoothModuli P D Y)
    (c b : ℕ → ℂ) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (J K : ℕ)
    (hc : ∀ r ∈ R, ‖c r‖ ≤ C * (r.divisors.card : ℝ) ^ J)
    (hb : ∀ n ∈ I, ‖b n‖ ≤ M * (n.divisors.card : ℝ) ^ K) :
    ‖∑ r ∈ R, c r * ∑ n ∈ I.filter (fun n => n ≡ 1 [MOD r]), b n‖ ^ 4 ≤
      (C * M) ^ 4 * 2 * (H : ℝ) ^ 4 * ablHighSmoothReciprocalMass P H Y ^ 2 *
        (1 + Real.log (H : ℝ)) ^ ((2 ^ (4 * K) - 1) + (2 ^ (4 * (J + 1)) - 1)) := by
  classical
  let Δ := ablShiftedDivisorArgument 1
  let T := I.filter (fun n => Δ n ∈ ablHighSmoothModuli P H Y)
  let f (n : ℕ) : ℝ := (n.divisors.card : ℝ) ^ K * ((Δ n).divisors.card : ℝ) ^ (J + 1)
  have hΔ (n : ℕ) (hn : n ∈ I) : Δ n ∈ Ioc 0 H := by
    obtain ⟨hn₁, hnH⟩ := mem_Ioo.mp (hI hn)
    dsimp only [Δ, ablShiftedDivisorArgument]
    exact mem_Ioc.mpr (by omega)
  have hrare (n r : ℕ) (hn : n ∈ I) (hr : r ∈ R) (he : n ≡ 1 [MOD r]) : n ∈ T := by
    obtain ⟨_, d, hd, hdr⟩ := mem_filter.mp (hR hr)
    obtain ⟨hdI, hdf, hdY⟩ := mem_filter.mp hd
    have hdH : d ∈ Ioc 0 H := Ioc_subset_Ioc_right hD hdI
    exact mem_filter.mpr ⟨hn, mem_filter.mpr ⟨hΔ n hn, d,
      mem_filter.mpr ⟨hdH, hdf, hdY⟩, hdr.trans (ap_shiftArgument_of_congruence he)⟩⟩
  have hNorm : ‖∑ r ∈ R, c r * ∑ n ∈ I.filter (fun n => n ≡ 1 [MOD r]), b n‖ ≤
      (C * M) * ∑ n ∈ T, f n := by
    simp only [sum_filter, mul_sum]
    refine (norm_sum_le _ _).trans ?_
    have hSum : (∑ r ∈ R, ‖∑ n ∈ I, c r * if n ≡ 1 [MOD r] then b n else 0‖) ≤
        ∑ r ∈ R, ∑ n ∈ I, if n ≡ 1 [MOD r] then ‖c r‖ * ‖b n‖ else 0 := by
      refine sum_le_sum fun r _ => (norm_sum_le _ _).trans_eq (sum_congr rfl fun n _ => ?_)
      split_ifs <;> simp
    refine hSum.trans ?_
    rw [sum_comm, sum_filter]
    refine sum_le_sum fun n hn => ?_
    let U := R.filter (fun r => n ≡ 1 [MOD r])
    have hU : U ⊆ (Δ n).divisors := fun r hr => Nat.mem_divisors.mpr
      ⟨ap_shiftArgument_of_congruence (mem_filter.mp hr).2, (mem_Ioc.mp (hΔ n hn)).1.ne'⟩
    rw [← sum_filter]
    change (∑ r ∈ U, ‖c r‖ * ‖b n‖) ≤ if Δ n ∈ ablHighSmoothModuli P H Y then (C * M) * f n else 0
    by_cases ht : Δ n ∈ ablHighSmoothModuli P H Y
    · rw [ite_eq_left ht]
      calc
        _ ≤ ∑ _ ∈ U, (C * ((Δ n).divisors.card : ℝ) ^ J) * (M * (n.divisors.card : ℝ) ^ K) := by
          refine sum_le_sum fun r hr => mul_le_mul ?_ (hb n hn) (norm_nonneg _) (by positivity)
          refine (hc r (mem_filter.mp hr).1).trans (mul_le_mul_of_nonneg_left ?_ hC)
          apply pow_le_pow_left₀ (Nat.cast_nonneg _) _
          exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (mem_Ioc.mp (hΔ n hn)).1.ne'
            (Nat.dvd_of_mem_divisors (hU hr)))
        _ ≤ ((Δ n).divisors.card : ℝ) * ((C * ((Δ n).divisors.card : ℝ) ^ J) * (M * (n.divisors.card : ℝ) ^ K)) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hU) (by positivity)
        _ = _ := by dsimp only [f]; rw [pow_succ]; ring
    · have he : U = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr =>
        ht (mem_filter.mp (hrare n r hn (mem_filter.mp hr).1 (mem_filter.mp hr).2)).2
      rw [he, sum_empty, ite_eq_right ht]
  have hcard : (T.card : ℝ) ≤ (H : ℝ) * ablHighSmoothReciprocalMass P H Y := by
    have he : T.card ≤ (ablHighSmoothModuli P H Y).card := by
      refine card_le_card_of_injOn Δ (fun n hn => (mem_filter.mp hn).2) ?_
      intro n hn m hm he
      have hn₁ := (mem_Ioo.mp (hI (mem_filter.mp hn).1)).1
      have hm₁ := (mem_Ioo.mp (hI (mem_filter.mp hm).1)).1
      dsimp only [Δ, ablShiftedDivisorArgument] at he
      omega
    exact (show (T.card : ℝ) ≤ ((ablHighSmoothModuli P H Y).card : ℝ) by exact_mod_cast he).trans
      (abl_card_highSmoothModuli_le P H Y)
  have hf : 0 ≤ ∑ n ∈ T, f n := sum_nonneg fun _ _ => by dsimp only [f]; positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 4).trans ?_
  rw [mul_pow]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hFirst := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hFirst
  have hFourth : (∑ n ∈ T, f n) ^ 4 ≤ ((T.card : ℝ) * ∑ n ∈ T, f n ^ 2) ^ 2 := by
    have ht := pow_le_pow_left₀ (sq_nonneg _) hFirst 2
    simpa only [← pow_mul] using ht
  refine hFourth.trans ?_
  rw [mul_pow]
  let U := (Ioc 0 H).erase 1
  have hTU : T ⊆ U := by
    intro n hn
    obtain ⟨hn₀, hnH⟩ := mem_Ioo.mp (hI (mem_filter.mp hn).1)
    exact mem_erase.mpr ⟨hn₀.ne', mem_Ioc.mpr ⟨zero_lt_one.trans hn₀, hnH.le⟩⟩
  let L := 1 + Real.log (H : ℝ)
  have hSecond : (∑ n ∈ T, f n ^ 2) ^ 2 ≤
      ((H : ℝ) * L ^ (2 ^ (4 * K) - 1)) * (2 * ((H : ℝ) * L ^ (2 ^ (4 * (J + 1)) - 1))) := by
    have he := sum_mul_sq_le_sq_mul_sq T (fun n => (n.divisors.card : ℝ) ^ (2 * K))
      (fun n => ((Δ n).divisors.card : ℝ) ^ (2 * (J + 1)))
    have ht : (∑ n ∈ T, f n ^ 2) ^ 2 ≤
        (∑ n ∈ T, (n.divisors.card : ℝ) ^ (4 * K)) * ∑ n ∈ T, ((Δ n).divisors.card : ℝ) ^ (4 * (J + 1)) := by
      simpa only [f, mul_pow, ← pow_mul, Nat.mul_comm K 2, Nat.mul_comm (J + 1) 2,
        Nat.mul_right_comm 2 K 2, Nat.mul_right_comm 2 (J + 1) 2] using he
    apply ht.trans
    refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => by positivity) (by dsimp only [L]; positivity)
    · exact (sum_le_sum_of_subset_of_nonneg (hTU.trans (erase_subset _ _)) (fun _ _ _ => by positivity)).trans
        (ap_divisorPower_total_bound hH _)
    · exact (sum_le_sum_of_subset_of_nonneg hTU (fun _ _ _ => by positivity)).trans
        ((abl_sum_shifted_divisorPower_le (a := 1) hH _).trans
          (mul_le_mul_of_nonneg_left (ap_divisorPower_total_bound hH _) (by norm_num)))
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _) hSecond (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  change _ = 2 * ((H : ℝ) ^ 4 * (ablHighSmoothReciprocalMass P H Y ^ 2 * L ^ _))
  rw [pow_add, mul_pow]
  ring

private theorem ap_pow_div_le_inv_of_add_le {x : ℝ} (hx : 1 ≤ x) {a b c : ℕ} (h : a + b ≤ c) :
    x ^ a / x ^ c ≤ (x ^ b)⁻¹ := by
  have hx₀ := zero_lt_one.trans_le hx
  rw [← one_div, div_le_div_iff₀ (pow_pos hx₀ _) (pow_pos hx₀ _), one_mul, ← pow_add]
  exact pow_le_pow_right₀ hx h

private theorem ap_norm_highSmoothPrincipal_sq_le {P : Finset ℕ} {D : ℕ} (hD : 0 < D)
    (Y : ℝ) (R : Finset ℕ) (hR : R ⊆ ablHighSmoothModuli P D Y) (c : ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (J : ℕ) (hc : ∀ r ∈ R, ‖c r‖ ≤ C * (r.divisors.card : ℝ) ^ J) :
    ‖∑ r ∈ R, c r / (r.totient : ℂ)‖ ^ 2 ≤
      C ^ 2 * (ablHighSmoothReciprocalMass P D Y * (1 + Real.log (D : ℝ)) ^ (2 ^ (2 * (J + 1)) + 1)) := by
  have hNorm : ‖∑ r ∈ R, c r / (r.totient : ℂ)‖ ≤
      C * ∑ r ∈ ablHighSmoothModuli P D Y, (r.divisors.card : ℝ) ^ J / (r.totient : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ r ∈ R, C * ((r.divisors.card : ℝ) ^ J / (r.totient : ℝ)) := by
        refine sum_le_sum fun r hr => ?_
        rw [norm_div, Complex.norm_natCast, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hc r hr) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => by positivity)) hC
  refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (abl_sq_highSmoothModuli_totientPow_le hD Y J) (sq_nonneg _)

private theorem ap_eventually_removeHighSmooth_discrepancy {η : ℝ} (hη : 0 < η) (A J K V : ℕ) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, 0 < D → D ≤ H →
      let P := Nat.primesLE (ablRoughPrimeBound (H : ℝ))
      let Y := (H : ℝ) ^ η
      ∀ (I R : Finset ℕ) (c b : ℕ → ℂ) {C M : ℝ}, 0 ≤ C → 0 ≤ M →
      I ⊆ Ioo 1 H → R ⊆ ablHighSmoothModuli P D Y →
      (∀ r ∈ R, ‖c r‖ ≤ C * (r.divisors.card : ℝ) ^ J) →
      (∀ n ∈ I, ‖b n‖ ≤ (M * Real.log (H : ℝ) ^ V) * (n.divisors.card : ℝ) ^ K) →
      ‖∑ r ∈ R, c r * ((∑ n ∈ I.filter (fun n => n ≡ 1 [MOD r]), b n) - ((H : ℕ) : ℂ) / (r.totient : ℂ))‖ ≤
        F * C * (M + 1) * (H : ℝ) / Real.log (H : ℝ) ^ A := by
  let E₁ : ℕ := (2 ^ (4 * K) - 1) + (2 ^ (4 * (J + 1)) - 1)
  let E₂ : ℕ := 2 ^ (2 * (J + 1)) + 1
  let U : ℕ := E₁ + E₂ + 4 * (A + V) + 1
  let F₁ : ℝ := 2 ^ (E₁ + 1)
  let F₂ : ℝ := 2 ^ E₂
  have hF₁ : 1 ≤ F₁ := one_le_pow₀ (by norm_num)
  have hF₂ : 1 ≤ F₂ := one_le_pow₀ (by norm_num)
  refine ⟨F₁ + F₂, by linarith, ?_⟩
  have hcast : Tendsto (fun H : ℕ => (H : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (abl_eventually_highSmoothReciprocalMass_le hη U),
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1] with H hTail hL D hD hDH
  dsimp only
  intro I R c b C M hC hM hI hR hc hb
  let P := Nat.primesLE (ablRoughPrimeBound (H : ℝ))
  let Y := (H : ℝ) ^ η
  let L := Real.log (H : ℝ)
  let T (X : ℕ) : ℝ := ablHighSmoothReciprocalMass P X Y
  let W : ℂ := ∑ r ∈ R, c r * ∑ n ∈ I.filter (fun n => n ≡ 1 [MOD r]), b n
  let Z : ℂ := ∑ r ∈ R, c r / (r.totient : ℂ)
  have hH := hD.trans_le hDH
  change 1 ≤ L at hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hT (X : ℕ) : 0 ≤ T X := sum_nonneg fun _ _ => by positivity
  have hLD : 1 + Real.log (D : ℝ) ≤ 2 * L := by
    have hLog := Real.log_le_log (show (0 : ℝ) < D by exact_mod_cast hD) (show (D : ℝ) ≤ H by exact_mod_cast hDH)
    change 1 + Real.log (D : ℝ) ≤ 2 * Real.log (H : ℝ)
    linarith
  have hAP : ‖W‖ ≤ F₁ * C * M * (H : ℝ) / L ^ A := by
    have hFour := ap_fourth_norm_highSmoothCongruence_le hH hDH Y I R hI hR c b hC
      (show 0 ≤ M * L ^ V by positivity) J K hc hb
    change ‖W‖ ^ 4 ≤ (C * (M * L ^ V)) ^ 4 * 2 * (H : ℝ) ^ 4 * (T H) ^ 2 * (1 + L) ^ E₁ at hFour
    have he : (L ^ V) ^ 4 * (T H) ^ 2 * (1 + L) ^ E₁ ≤ (2 : ℝ) ^ E₁ / L ^ (4 * A) := by
      calc
        _ ≤ (L ^ V) ^ 4 * ((L ^ U)⁻¹) ^ 2 * (2 * L) ^ E₁ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hT H) (hTail H) _) (by positivity)) ?_
            (by positivity) (by positivity)
          exact pow_le_pow_left₀ (by linarith) (by linarith) _
        _ = (2 : ℝ) ^ E₁ * (L ^ (4 * V + E₁) / L ^ (2 * U)) := by
          rw [mul_pow (2 : ℝ), ← pow_mul, inv_pow, ← pow_mul, pow_add,
            Nat.mul_comm V 4, Nat.mul_comm U 2, div_eq_mul_inv]
          ring
        _ ≤ _ := by
          rw [show (2 : ℝ) ^ E₁ / L ^ (4 * A) = (2 : ℝ) ^ E₁ * (L ^ (4 * A))⁻¹ from div_eq_mul_inv _ _]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply ap_pow_div_le_inv_of_add_le hL
          calc
            _ = E₁ + 4 * (A + V) := by omega
            _ ≤ (E₁ + 4 * (A + V)) + (E₂ + 1) := Nat.le_add_right _ _
            _ = U := by dsimp only [U]; omega
            _ ≤ 2 * U := Nat.le_mul_of_pos_left U (by decide)
    have hFour' : ‖W‖ ^ 4 ≤ (F₁ * C * M * (H : ℝ) / L ^ A) ^ 4 := by
      calc
        _ ≤ (C * (M * L ^ V)) ^ 4 * 2 * (H : ℝ) ^ 4 * (T H) ^ 2 * (1 + L) ^ E₁ := hFour
        _ = (C * M * (H : ℝ)) ^ 4 * 2 * ((L ^ V) ^ 4 * (T H) ^ 2 * (1 + L) ^ E₁) := by ring
        _ ≤ (C * M * (H : ℝ)) ^ 4 * 2 * ((2 : ℝ) ^ E₁ / L ^ (4 * A)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
        _ = F₁ * ((C * M * (H : ℝ) / L ^ A) ^ 4) := by
          dsimp only [F₁]
          rw [pow_succ, div_pow, ← pow_mul, Nat.mul_comm A 4]
          ring
        _ ≤ _ := by
          have hf : F₁ ≤ F₁ ^ 4 := by
            rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ]
            exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hF₁)
          have hEq : (F₁ * C * M * (H : ℝ) / L ^ A) ^ 4 = F₁ ^ 4 * (C * M * (H : ℝ) / L ^ A) ^ 4 := by ring
          rw [hEq]
          exact mul_le_mul_of_nonneg_right hf (by positivity)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    apply (sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mp
    simpa only [← pow_mul] using hFour'
  have hPr : ‖Z‖ ≤ F₂ * C / L ^ A := by
    have hSq := ap_norm_highSmoothPrincipal_sq_le hD Y R hR c hC J hc
    change ‖Z‖ ^ 2 ≤ C ^ 2 * (T D * (1 + Real.log (D : ℝ)) ^ E₂) at hSq
    have he : T D * (1 + Real.log (D : ℝ)) ^ E₂ ≤ (2 : ℝ) ^ E₂ / L ^ (2 * A) := by
      calc
        _ ≤ ((L ^ U)⁻¹) * (2 * L) ^ E₂ := mul_le_mul (hTail D)
          (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg D]) hLD _) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ E₂ * (L ^ E₂ / L ^ U) := by rw [mul_pow, div_eq_mul_inv]; ring
        _ ≤ _ := by
          rw [show (2 : ℝ) ^ E₂ / L ^ (2 * A) = (2 : ℝ) ^ E₂ * (L ^ (2 * A))⁻¹ from div_eq_mul_inv _ _]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply ap_pow_div_le_inv_of_add_le hL
          dsimp only [U]
          omega
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ ≤ C ^ 2 * ((2 : ℝ) ^ E₂ / L ^ (2 * A)) := hSq.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
      _ = F₂ * (C / L ^ A) ^ 2 := by dsimp only [F₂]; rw [div_pow, ← pow_mul, Nat.mul_comm A 2]; ring
      _ ≤ _ := by
        rw [show (F₂ * C / L ^ A) ^ 2 = F₂ ^ 2 * (C / L ^ A) ^ 2 by ring, pow_two F₂]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hF₂) hF₂) (sq_nonneg _)
  have he : (∑ r ∈ R, c r * ((∑ n ∈ I.filter (fun n => n ≡ 1 [MOD r]), b n) - ((H : ℕ) : ℂ) / (r.totient : ℂ))) =
      W - ((H : ℕ) : ℂ) * Z := by
    simp only [W, Z, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun r _ => by ring
  rw [he]
  calc
    _ ≤ ‖W‖ + (H : ℝ) * ‖Z‖ := by simpa only [norm_mul, Complex.norm_natCast] using norm_sub_le W (((H : ℕ) : ℂ) * Z)
    _ ≤ F₁ * C * M * (H : ℝ) / L ^ A + (H : ℝ) * (F₂ * C / L ^ A) := add_le_add hAP (mul_le_mul_of_nonneg_left hPr (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← mul_div_assoc, ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 : F₁ * C * M * (H : ℝ) ≤ F₁ * C * (M + 1) * (H : ℝ) := by gcongr; linarith
      have h2 : (H : ℝ) * (F₂ * C) ≤ F₂ * C * (M + 1) * (H : ℝ) := by
        rw [mul_comm (H : ℝ)]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by linarith)) (Nat.cast_nonneg _)
      exact (add_le_add h1 h2).trans_eq (by ring)

set_option maxHeartbeats 650000 in
private theorem ap_eventually_norm_centeredSmoothTail_le
    {η ε C M : ℝ} (hη : 0 < η) (hε : 0 < ε) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (J K V S : ℕ) :
    ∀ᶠ a : ℕ in atTop, ∀ D : ℕ, 0 < D → D ≤ a →
      ∀ (I R : Finset ℕ) (c b : ℕ → ℂ),
      I ⊆ Ioo 1 a → R ⊆ ablHighSmoothModuli (Nat.primesLE (ablRoughPrimeBound (a : ℝ))) D ((a : ℝ) ^ η) →
      (∀ r ∈ R, ‖c r‖ ≤ C * (r.divisors.card : ℝ) ^ J) →
      (∀ n ∈ I, ‖b n‖ ≤ (M * Real.log (a : ℝ) ^ V) * (n.divisors.card : ℝ) ^ K) →
      ‖∑ r ∈ R, c r * ∑ n ∈ I, b n * ablDispersionRowDiscrepancy 1 n r‖ ≤
        ε * (a : ℝ) / Real.log (a : ℝ) ^ S := by
  let E := 2 ^ K - 1
  let A := S + 1 + (V + E)
  obtain ⟨F,hF,hMain⟩ := ap_eventually_removeHighSmooth_discrepancy hη A J K V
  let C₀ := F * C * (M + 2 + M * (2 : ℝ) ^ E)
  have hc₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun a : ℕ => (a : ℝ)) atTop atTop)
  filter_upwards [hMain,hLog.eventually_ge_atTop (max (1 : ℝ) (C₀ / ε))]
    with a hMain hL aD hD hDa I R c b hI hR hc hb
  let L := Real.log (a : ℝ)
  let X : ℝ := a
  let c₁ (r : ℕ) : ℂ := (‖c r‖ : ℂ)
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hX₀ : 0 < X := by dsimp only [X]; exact_mod_cast hD.trans_le hDa
  have hR₀ (r : ℕ) (hr : r ∈ R) : 0 < r := (mem_Ioc.mp (mem_filter.mp (hR hr)).1).1
  have hTot (r : ℕ) (hr : r ∈ R) : (0 : ℝ) < r.totient := by
    exact_mod_cast Nat.totient_pos.mpr (hR₀ r hr)
  have hAUX : ‖∑ r ∈ R, c₁ r * ((∑ n ∈ (∅ : Finset ℕ).filter (fun n => n ≡ 1 [MOD r]), (0 : ℂ)) -
      (a : ℂ) / (r.totient : ℂ))‖ ≤ F * C * (0 + 1) * X / L ^ A := by
    apply hMain aD hD hDa ∅ R c₁ (fun _ => 0) hC (show (0 : ℝ) ≤ 0 from le_rfl) (empty_subset _) hR
    · intro r hr
      simpa only [c₁,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using hc r hr
    · intro n hn
      simp at hn
  have hCost : ∑ r ∈ R, ‖c r‖ / (r.totient : ℝ) ≤ F * C / L ^ A := by
    have e : (∑ r ∈ R, c₁ r * ((∑ n ∈ (∅ : Finset ℕ).filter (fun n => n ≡ 1 [MOD r]), (0 : ℂ)) -
        (a : ℂ) / (r.totient : ℂ))) =
        -((X * ∑ r ∈ R, ‖c r‖ / (r.totient : ℝ) : ℝ) : ℂ) := by
      simp only [c₁,filter_empty,sum_empty,zero_sub,mul_neg,sum_neg_distrib,Complex.ofReal_mul,Complex.ofReal_sum,
        Complex.ofReal_div,Complex.ofReal_natCast,X,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [e,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity),zero_add,mul_one] at hAUX
    apply (le_of_mul_le_mul_left ?_ hX₀)
    refine hAUX.trans_eq ?_
    ring
  let Csum : ℂ := ∑ r ∈ R, c r * ∑ n ∈ I.filter (fun n => n ≡ 1 [MOD r]), b n
  let Psum : ℂ := ∑ r ∈ R, c r * ((a : ℂ) / (r.totient : ℂ))
  let Bare : ℂ := ∑ r ∈ R, c r * ((∑ n ∈ I.filter (fun n => n.Coprime r), b n) / (r.totient : ℂ))
  have hDiff : ‖Csum - Psum‖ ≤ F * C * (M + 1) * X / L ^ A := by
    simpa only [Csum,Psum,X,L,sum_sub_distrib,mul_sub] using
      hMain aD hD hDa I R c b hC hM hI hR hc hb
  have hP : ‖Psum‖ ≤ X * (F * C / L ^ A) := by
    calc
      _ ≤ ∑ r ∈ R, ‖c r‖ * (X / (r.totient : ℝ)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
        simp only [norm_mul,norm_div,Complex.norm_natCast,X,le_refl]
      _ = X * ∑ r ∈ R, ‖c r‖ / (r.totient : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCost hX₀.le
  have hB : (∑ n ∈ I, ‖b n‖) ≤ M * (2 : ℝ) ^ E * X * L ^ (V + E) := by
    have hI' : I ⊆ Ioc 0 a := fun n hn => mem_Ioc.mpr ⟨zero_lt_one.trans (mem_Ioo.mp (hI hn)).1,(mem_Ioo.mp (hI hn)).2.le⟩
    have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from hD.trans_le hDa)
    have ht : (∑ n ∈ Ioc 0 a, (n.divisors.card : ℝ) ^ K) ≤ X * (1 + L) ^ E := by
      simpa only [X,L,E,fouvryTau_two,Nat.floor_natCast] using sum_fouvryTau_pow_le_real (k := 2) (by decide) K ha₁
    calc
      _ ≤ ∑ n ∈ I, (M * L ^ V) * (n.divisors.card : ℝ) ^ K := sum_le_sum hb
      _ = (M * L ^ V) * ∑ n ∈ I, (n.divisors.card : ℝ) ^ K := (mul_sum _ _ _).symm
      _ ≤ (M * L ^ V) * (X * (1 + L) ^ E) :=
        mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hI' (by intros; positivity)).trans ht) (by positivity)
      _ ≤ (M * L ^ V) * (X * (2 * L) ^ E) := by gcongr; linarith only [hL₁]
      _ = _ := by rw [mul_pow,pow_add]; ring
  have hBare : ‖Bare‖ ≤ (M * (2 : ℝ) ^ E * X * L ^ (V + E)) * (F * C / L ^ A) := by
    calc
      _ ≤ ∑ r ∈ R, (M * (2 : ℝ) ^ E * X * L ^ (V + E)) * (‖c r‖ / (r.totient : ℝ)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
        rw [norm_mul,norm_div,Complex.norm_natCast]
        have h := (norm_sum_le (I.filter (fun n => n.Coprime r)) b).trans
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans hB)
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (hTot r hr).le) (norm_nonneg _)).trans_eq (by ring)
      _ = _ * (∑ r ∈ R, ‖c r‖ / (r.totient : ℝ)) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hCost (by positivity)
  have hEq : (∑ r ∈ R, c r * ∑ n ∈ I, b n * ablDispersionRowDiscrepancy 1 n r) = Csum - Bare := by
    simp only [Csum,Bare,ablDispersionRowDiscrepancy,sum_filter,mul_sub,sum_sub_distrib,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
      div_eq_mul_inv,sum_mul]
  rw [hEq]
  have hPow : L ^ (S + 1) ≤ L ^ A := pow_le_pow_right₀ hL₁ (Nat.le_add_right _ _)
  have hOne : X / L ^ A ≤ X / L ^ (S + 1) := div_le_div_of_nonneg_left hX₀.le (pow_pos hL₀ _) hPow
  have hDen : L ^ A = L ^ (S + 1) * L ^ (V + E) := by simp only [A,pow_add]
  calc
    _ ≤ (‖Csum - Psum‖ + ‖Psum‖) + ‖Bare‖ := by
      have h : ‖Csum‖ ≤ ‖Csum - Psum‖ + ‖Psum‖ := by
        simpa only [sub_add_cancel] using (norm_add_le (Csum - Psum) Psum)
      exact (norm_sub_le _ _).trans (add_le_add h le_rfl)
    _ ≤ (F * C * (M + 1) * X / L ^ A + X * (F * C / L ^ A)) +
          ((M * (2 : ℝ) ^ E * X * L ^ (V + E)) * (F * C / L ^ A)) := add_le_add (add_le_add hDiff hP) hBare
    _ = F * C * (M + 2) * (X / L ^ A) + F * C * (M * (2 : ℝ) ^ E) * (X / L ^ (S + 1)) := by
      rw [hDen]
      field_simp [(pow_pos hL₀ (V + E)).ne',(pow_pos hL₀ (S + 1)).ne']
      ring
    _ ≤ F * C * (M + 2) * (X / L ^ (S + 1)) + F * C * (M * (2 : ℝ) ^ E) * (X / L ^ (S + 1)) := add_le_add (mul_le_mul_of_nonneg_left hOne (by positivity)) le_rfl
    _ = (C₀ / L) * X / L ^ S := by dsimp only [C₀]; rw [pow_succ]; ring
    _ ≤ _ := by
      have hLC : C₀ / ε ≤ L := (le_max_right _ _).trans hL
      have h := (div_le_iff₀ hL₀).2 (((div_le_iff₀ hε).1 hLC).trans_eq (mul_comm _ _))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hX₀.le) (by positivity)

theorem ap_beta_tail (J K V A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (f α β : ℕ → ℝ) (S : Finset ℕ),
      (∀ n ∈ Ico 1 H, |f n| ≤ Real.log (H : ℝ)^V * (n.divisors.card : ℝ)^K) →
      (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ)^J ∧ |β n| ≤ (n.divisors.card : ℝ)^J) →
      |weightedError (S.filter fun r => r ∈ ablHighSmoothModuli (r3Primes H) H (r3Y H))
        (r3LargeConv H α β)
        (fun r => ∑ n ∈ (Ico 1 H).filter Odd, f n * apKernel H r n)| ≤
          (H : ℝ) / Real.log (H : ℝ)^A := by
  filter_upwards [eventually_gt_atTop 0,
    ap_eventually_norm_centeredSmoothTail_le (show (0 : ℝ) < 1/1000000 by norm_num)
      zero_lt_one zero_le_one zero_le_one (J+J+1) K V A] with H hH ht f α β S hf hab
  let I := ((Ico 1 H).filter Odd).filter fun n => n % 120 = 53
  let R := (S.filter fun r => r ∈ ablHighSmoothModuli (r3Primes H) H (r3Y H)).filter
    (Nat.Coprime 30)
  have hI : I ⊆ Ioo 1 H := by
    intro n hn
    obtain ⟨hn', hmod⟩ := mem_filter.mp hn
    have hnH := (mem_Ico.mp (mem_filter.mp hn').1).2
    exact mem_Ioo.mpr ⟨by omega, hnH⟩
  have hR : R ⊆ ablHighSmoothModuli (r3Primes H) H (r3Y H) :=
    fun r hr => (mem_filter.mp (mem_filter.mp hr).1).2
  have hc (r : ℕ) (hr : r ∈ R) :
      ‖(r3LargeConv H α β r : ℂ)‖ ≤ 1 * (r.divisors.card : ℝ) ^ (J+J+1) := by
    have hr₀ := (mem_Ioc.mp (mem_filter.mp (hR hr)).1).1
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa only [r3LargeConv, one_mul] using
      abl_abs_largeSmoothWeightedConvolution_le (P := (r3Primes H : Set ℕ)) (Y := r3Y H)
        (J := J) (K := J) hr₀ α β zero_le_one zero_le_one
        (fun q => by simpa only [one_mul] using (hab q).1)
        (fun q => by simpa only [one_mul] using (hab q).2)
  have hb (n : ℕ) (hn : n ∈ I) :
      ‖(f n : ℂ)‖ ≤ (1 * Real.log (H : ℝ)^V) * (n.divisors.card : ℝ)^K := by
    simpa only [one_mul, Complex.norm_real, Real.norm_eq_abs] using
      hf n (mem_filter.mp (mem_filter.mp hn).1).1
  have h := ht H hH le_rfl I R (fun r => (r3LargeConv H α β r : ℂ)) (fun n => (f n : ℂ))
    hI hR hc hb
  have h' : |weightedError R (r3LargeConv H α β)
      (fun r => ∑ n ∈ I, f n * hbKernel 1 r n)| ≤ (H : ℝ) / Real.log (H : ℝ)^A := by
    simpa only [weightedError, ← r3_hbKernel_cast, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, one_mul] using h
  refine le_trans (le_of_eq (congrArg abs ?_)) h'
  unfold weightedError R
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : Nat.Coprime 30 r
  · rw [ite_eq_left hr]
    simp only [apKernel, and_iff_left hr, I, sum_filter, mul_ite, mul_zero]
  · simp [apKernel, hr]

end HBFixedSieve
