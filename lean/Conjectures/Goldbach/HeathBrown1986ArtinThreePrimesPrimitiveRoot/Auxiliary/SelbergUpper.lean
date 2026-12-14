import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SelbergDenom
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveCharacter
import Conjectures.Goldbach.CentralSieveUpper

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SelbergUpper.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo

/-!
# Upper sieve on a finite family of shifted products

The finite image model is adapted from OpenAI's `PrimePairSieveModel` in
`CentralSieveUpper` (Apache-2.0, 3344da5999). It counts the indices of the
family with their full multiplicity and allows an arbitrary expected mass.
The uniform remainder bound is the unconditional inequality of logtrusoul
in `Dyadic2kLitP3starUpperSieveGrh.Proof1` (Apache-2.0, 8332c4292).
-/

noncomputable section
namespace HBFixedSieve
open Filter

namespace Selberg
open Dyadic2k.P3star OAI.Problem337.SelbergOptimal

variable {α : Type*}

private lemma sum_fibers (S : Finset α) (f : α → ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ n ∈ S.image f, if p n then ((S.filter (fun x => f x = n)).card : ℝ) else 0) =
      ((S.filter (fun x => p (f x))).card : ℝ) := by
  classical
  rw [← Finset.sum_filter, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
  congr 2
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Finset.mem_image_of_mem f h.1, h.2⟩⟩

private def model (S : Finset α) (f : α → ℕ) (M : ℝ) {R : ℕ} (hR : 5 ≤ R) :
    BoundingSieve :=
  { shiftedPrimeSieve ∅ (primeProd R) (primeProd_squarefree hR) (primeProd_odd hR) with
    support := S.image f
    weights := fun n => ((S.filter (fun x => f x = n)).card : ℝ)
    weights_nonneg := fun _ => Nat.cast_nonneg _
    totalMass := M }

/-- The level `R²` allows at most `R²` copies of a uniform remainder.
The probability of a new prime divisor `p` is `1/(p-1)`. -/
lemma finite_bound (S : Finset α) (f : α → ℕ) (M : ℝ) {R : ℕ} (hR : 5 ≤ R)
    {E : ℝ} (hE : 0 ≤ E)
    (hrem : ∀ d : ℕ, 1 ≤ d → d ≤ R ^ 2 → d.Coprime 30 →
      |((S.filter (fun x => d ∣ f x)).card : ℝ) - M / (d.totient : ℝ)| ≤ E) :
    ((S.filter (fun x => (primeProd R).Coprime (f x))).card : ℝ) ≤
      M / denom 30 R + (R : ℝ) ^ 2 * E := by
  let s := model S f M hR
  have hsum : s.siftedSum = ((S.filter (fun x => (primeProd R).Coprime (f x))).card : ℝ) :=
    sum_fibers S f (Nat.Coprime (primeProd R))
  have hnorm : normalizer s R = denom 30 R := primeProd_normalizer hR
  have hrem' (d : ℕ) (hd : d ∣ s.prodPrimes) (hdR : d ≤ R ^ 2) : |s.rem d| ≤ E := by
    change d ∣ primeProd R at hd
    have hpos : 1 ≤ d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero
      (primeProd_squarefree hR).ne_zero hd)
    have hmult : s.multSum d = ((S.filter (fun x => d ∣ f x)).card : ℝ) :=
      sum_fibers S f (fun n => d ∣ n)
    rw [BoundingSieve.rem, hmult]
    change |(_ : ℝ) - (1 / (d.totient : ℝ)) * M| ≤ E
    rw [div_mul_eq_mul_div, one_mul]
    exact hrem d hpos hdR ((primeProd_coprime hR).coprime_dvd_left hd)
  rw [← hsum, ← hnorm]
  exact siftedSum_le_main_add_uniform_error s (by omega) hE hrem'

/-- An arbitrary fixed constant strictly above the limiting coefficient is
admissible for sufficiently large `H`. The sieve bound holds uniformly over
families, so the threshold is independent of all box endpoints. -/
theorem scaled_bound {c : ℝ} (hc : 2 / ((499 : ℝ) / 1000) < c) :
    ∀ᶠ H : ℕ in atTop, ∀ (S : Finset α) (f : α → ℕ) (M E : ℝ), 0 ≤ M → 0 ≤ E →
    (∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (H : ℝ) ^ ((499 : ℝ) / 1000) → Nat.Coprime d 30 →
      |((S.filter (fun x => d ∣ f x)).card : ℝ) - M / (d.totient : ℝ)| ≤ E) →
    ((S.filter (fun x => (f x).Prime ∧ (H : ℝ) ^ ((1 : ℝ) / 4) ≤ f x)).card : ℝ) ≤
      (c * (30 / 8) * Cstar / Real.log H) * M + (H : ℝ) ^ ((499 : ℝ) / 1000) * E := by
  have hc' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hc
    (by norm_num : (0 : ℝ) < 30 / 8)) Cstar_pos
  filter_upwards [radius_denom_limit.eventually (gt_mem_nhds hc'),
    radius_tendsto.eventually_ge_atTop 5, eventually_gt_atTop 1] with H hratio hR hH
  intro S f M E hM hE hrem
  have hlog : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
  have hmain : M / denom 30 (radius H) ≤ (c * (30 / 8) * Cstar / Real.log H) * M := by
    have hratio' : Real.log H / denom 30 (radius H) < c * (30 / 8) * Cstar := hratio
    have h₁ : 1 / denom 30 (radius H) ≤ c * (30 / 8) * Cstar / Real.log H := by
      rw [le_div_iff₀ hlog, div_mul_eq_mul_div, one_mul]
      exact hratio'.le
    simpa only [div_mul_eq_mul_div, one_mul] using mul_le_mul_of_nonneg_right h₁ hM
  have hsub : S.filter (fun x => (f x).Prime ∧ (H : ℝ) ^ ((1 : ℝ) / 4) ≤ f x) ⊆
      S.filter (fun x => (primeProd (radius H)).Coprime (f x)) := by
    intro x hx
    obtain ⟨hS, hp, hx⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hS, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
    intro hd
    exact ((radius_lt hH).trans_le hx).not_ge (Nat.cast_le.mpr (primeProd_le hR hp hd))
  have hd (d : ℕ) (hd : d ≤ radius H ^ 2) :
      (d : ℝ) ≤ (H : ℝ) ^ ((499 : ℝ) / 1000) :=
    le_trans (by exact_mod_cast hd : (d : ℝ) ≤ (radius H : ℝ) ^ 2) (radius_sq H)
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    ((finite_bound S f M hR hE (fun d h1 hdR => hrem d h1 (hd d hdR))).trans
      (add_le_add hmain (mul_le_mul_of_nonneg_right (radius_sq H) hE)))

end Selberg

/-- The switched upper bound for coefficient one on an arbitrary family.
The coefficient 4.012 exceeds the limiting value 2/0.499 by less than 0.1 percent. -/
theorem selberg_upper_precise {α : Type*} :
    ∀ᶠ H : ℕ in atTop, ∀ (S : Finset α) (f : α → ℕ) (M : ℝ), 0 ≤ M →
    (∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (H : ℝ) ^ ((499 : ℝ) / 1000) → Nat.Coprime d 30 →
      |((S.filter (fun x => d ∣ f x)).card : ℝ) - M / (d.totient : ℝ)| ≤
        (H : ℝ) ^ ((5005 : ℝ) / 10000)) →
    ((S.filter (fun x => (f x).Prime ∧ (H : ℝ) ^ ((1 : ℝ) / 4) ≤ f x)).card : ℝ) ≤
      (4.012 * (30 / 8) * Cstar / Real.log H) * M + (H : ℝ) ^ ((9995 : ℝ) / 10000) := by
  filter_upwards [Selberg.scaled_bound (α := α) (c := 4.012) (by norm_num),
    eventually_ge_atTop 1] with H h hH
  intro S f M hM hrem
  have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  refine (h S f M _ hM (by positivity) hrem).trans (add_le_add_right ?_ _)
  rw [← Real.rpow_add (zero_lt_one.trans_le h1)]
  norm_num
/-- The switched upper bound for coefficient one on an arbitrary family.
The expected mass in an application to a box of triples is the full box
cardinality divided by eight, the number of units modulo 30. -/
theorem selberg_upper {α : Type*} :
    ∀ᶠ H : ℕ in atTop, ∀ (S : Finset α) (f : α → ℕ) (M : ℝ), 0 ≤ M →
    (∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (H : ℝ) ^ ((499 : ℝ) / 1000) → Nat.Coprime d 30 →
      |((S.filter (fun x => d ∣ f x)).card : ℝ) - M / (d.totient : ℝ)| ≤
        (H : ℝ) ^ ((5005 : ℝ) / 10000)) →
    ((S.filter (fun x => (f x).Prime ∧ (H : ℝ) ^ ((1 : ℝ) / 4) ≤ f x)).card : ℝ) ≤
      (4.015 * (30 / 8) * Cstar / Real.log H) * M + (H : ℝ) ^ ((9997 : ℝ) / 10000) := by
  filter_upwards [selberg_upper_precise (α := α), eventually_gt_atTop 1] with H h hH
  intro S f M hM hrem
  have h1 : (1 : ℝ) < H := by exact_mod_cast hH
  refine (h S f M hM hrem).trans (add_le_add ?_ ?_)
  · have hp := Cstar_pos
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hp.le) (Real.log_pos h1).le) hM
  · exact Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)

end HBFixedSieve
