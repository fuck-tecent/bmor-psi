import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APDefs
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowModulus

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/APClosure.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# From centered tuple estimates to the upper range of the sieve

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 005 and
006, revision ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).

Inside the residue class 53 modulo 120 the principal mass is H / 32.
Deleting terms with a factor in common with the variable modulus costs
at most the total weight of such deletions among all odd numbers.
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped ArithmeticFunction.zeta

private def apClass (H : ℕ) := (Ico 1 H).filter (fun n => n % 120 = 53)

private lemma apClass_subset (H : ℕ) : apClass H ⊆ (Ico 1 H).filter Odd := by
  intro n hn
  obtain ⟨hI, h⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hI, Nat.odd_iff.mpr (by omega)⟩

private def apNumer (H r : ℕ) : ℝ :=
  (∑ n ∈ (apClass H).filter (fun n => n.Coprime r), vonMangoldt n) - (H : ℝ) / 32

private def apMass (H r : ℕ) := apNumer H r / (r.totient : ℝ)

private lemma numer_removed (S : Finset ℕ) (r : ℕ) (b : ℝ) :
    ((∑ n ∈ S.filter (fun n => n.Coprime 1), vonMangoldt n) - b) -
      ((∑ n ∈ S.filter (fun n => n.Coprime r), vonMangoldt n) - b) =
    ∑ n ∈ S.filter (fun n => ¬ n.Coprime r), vonMangoldt n := by
  rw [sub_sub_sub_cancel_right, sub_eq_iff_eq_add, add_comm, sum_filter_add_sum_filter_not,
    filter_true_of_mem (fun n _ => Nat.coprime_one_right n)]

private lemma apNumer_removed (H r : ℕ) :
    0 ≤ apNumer H 1 - apNumer H r ∧
    apNumer H 1 - apNumer H r ≤ hbNumer H 1 - hbNumer H r := by
  unfold apNumer hbNumer
  rw [numer_removed, numer_removed]
  exact ⟨sum_nonneg fun _ _ => vonMangoldt_nonneg,
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (apClass_subset H))
      (fun _ _ _ => vonMangoldt_nonneg)⟩

private lemma apNumer_bound (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H r : ℕ}, 2 ≤ H → Even H → 0 < r → r ≤ H →
      |apNumer H r| ≤ C * Real.sqrt H * Real.log H ^ 2 := by
  obtain ⟨A, hA, h53⟩ := grh_artin_error hGRH
  obtain ⟨B, hB, hodd⟩ := hbNumer_bound hGRH
  refine ⟨A + 2 * B, by positivity, ?_⟩
  intro H r hH he hr hrH
  have hH1 : 1 ≤ H := by omega
  have heq : artinError H 1 = apNumer H 1 := by
    rw [apNumer, filter_true_of_mem (fun n _ => Nat.coprime_one_right n)]
    simp only [artinError, apClass, Nat.mod_one, and_true, Nat.totient_one, Nat.cast_one, mul_one]
  have h₁ := h53 hH he (Nat.coprime_one_right 30) hH1
  rw [heq, abs_le] at h₁
  have h₂ := abs_le.mp (hodd hH he (by decide : 0 < 1) hH1)
  have h₃ := abs_le.mp (hodd hH he hr hrH)
  obtain ⟨h₄, h₅⟩ := apNumer_removed H r
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.2, h₃.1, h₄, h₅]

private lemma apMass_saving (hGRH : DirichletGRH) (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (S : Finset ℕ) (c : ℕ → ℝ), S ⊆ Ioc 0 (2 ^ k) →
      (∀ r ∈ S, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError S c (apMass (2 ^ k))| ≤ ε * scale k := by
  obtain ⟨C, hC, hstep⟩ := apNumer_bound hGRH
  filter_upwards [dyadic_divisor_bounded_conductor_component_saving J hC
    (η := 1/2) (by norm_num) hε, eventually_gt_atTop 0] with k hk hk₁ S c hs hc
  let H : ℕ := 2^k
  have h₂ : 2 ≤ H := Nat.one_lt_two_pow hk₁.ne'
  have he : Even H := Nat.even_pow.mpr ⟨even_two, hk₁.ne'⟩
  let w := fun r => if r ∈ S then c r else 0
  have hw (r : ℕ) (_hr : r ∈ Ioc 0 H) : |w r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J := by
    unfold w
    split
    · exact hc _ (by assumption)
    · rw [abs_zero]; positivity
  have ht (r : ℕ) (hr : r ∈ Ioc 0 H) :
      |apNumer H r| ≤ C * Real.sqrt H * Real.log H ^ 2 * conductorMass 1 r := by
    obtain ⟨hp, hu⟩ := mem_Ioc.mp hr
    have hm : conductorMass 1 r = 1 := by
      have hh : r.divisors.filter (fun d => d ≤ 1) = {1} := by
        ext d
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hd, hd'⟩
          exact le_antisymm hd' (Nat.pos_of_mem_divisors hd)
        · rintro rfl
          exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hp.ne'⟩, le_rfl⟩
      simp [conductorMass, hh]
    rw [hm, mul_one]
    exact hstep h₂ he hp hu
  have hv := hk H 1 w (apNumer H) (by unfold H; omega) (by norm_num) hw ht
  have hf : (Ioc 0 H).filter (fun r => r ∈ S) = S := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr hs]
  simp only [w, ite_mul, zero_mul, ite_div, zero_div, ← sum_filter, hf] at hv
  simpa only [weightedError, apMass, H, mul_div_assoc] using hv

private lemma apCenter_eq (H r : ℕ) (hr : Nat.Coprime 30 r) :
    apCentered H r vonMangoldt = ∑ n ∈ apClass H, vonMangoldt n * hbKernel 1 r n := by
  have heq : apClass H = ((Ico 1 H).filter Odd).filter (fun n => n % 120 = 53) := by
    ext n
    simp only [apClass, mem_filter, mem_Ico, Nat.odd_iff]
    omega
  rw [heq, sum_filter, apCentered]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n % 120 = 53
  · rw [apKernel, ite_eq_left ⟨hn, hr⟩, ite_eq_left hn]
  · rw [apKernel, ite_eq_right (fun h => hn h.1), ite_eq_right hn, mul_zero]

private lemma artinError_eq_apTuples (H r : ℕ) (hr : Nat.Coprime 30 r) :
    artinError H r = 2 * apPair H r - apQuad H r + apMass H r := by
  have he : artinError H r = apCentered H r vonMangoldt + apMass H r := by
    rw [apCenter_eq H r hr]
    unfold artinError hbKernel apMass apNumer apClass
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, ← sum_filter,
      filter_filter, ← sum_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  congr 1
  unfold apPair apQuad apCentered
  dsimp only
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [vonMangoldt_eq_hbTwo_sqrt (mem_Ico.mp (mem_filter.mp hn).1).2.le]
  simp only [hbTwo, sub_apply, add_apply]
  ring

private lemma weightedError_eq_apTuples {S : Finset ℕ} (H : ℕ) (c : ℕ → ℝ)
    (hS : ∀ r ∈ S, Nat.Coprime 30 r) :
    weightedError S c (artinError H) =
      2 * weightedError S c (apPair H) - weightedError S c (apQuad H) +
        weightedError S c (apMass H) := by
  unfold weightedError
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [artinError_eq_apTuples H r (hS r hr)]
  ring

/- The tuple estimates use the full interval up to exponent 14/25.
The narrower supports of the two factors force their convolution to
vanish in the extra part of that interval. -/

private def apExtend (k : ℕ) (c : ℕ → ℝ) (r : ℕ) := if r ∈ artinOdd k then c r else 0

private lemma apConvolution_zero {k r : ℕ} {x : ℝ} {α β : ℕ → ℝ}
    (hs : ∀ n : ℕ, (⌊((2 ^ k : ℕ) : ℝ) ^ x⌋₊ < n → α n = 0) ∧
      (⌊((2 ^ k : ℕ) : ℝ) ^ (55 / 100 - x : ℝ)⌋₊ < n → β n = 0))
    (hr : ⌊((2 ^ k : ℕ) : ℝ) ^ (55 / 100 : ℝ)⌋₊ < r) :
    divisorConvolution α β r = 0 := by
  let H : ℝ := (2 ^ k : ℕ)
  have hH : 0 < H := by unfold H; positivity
  unfold divisorConvolution
  refine sum_eq_zero fun d hd => ?_
  by_cases ha : ⌊H ^ x⌋₊ < d
  · exact mul_eq_zero_of_left ((hs d).1 ha) _
  by_cases hb : ⌊H ^ (55 / 100 - x : ℝ)⌋₊ < r / d
  · exact mul_eq_zero_of_right _ ((hs _).2 hb)
  have h₁ := (Nat.cast_le.mpr (le_of_not_gt ha)).trans (Nat.floor_le (by positivity))
  have h₂ := (Nat.cast_le.mpr (le_of_not_gt hb)).trans (Nat.floor_le (by positivity))
  have hprod : (r : ℝ) ≤ H ^ (55 / 100 : ℝ) := by
    calc
      _ = (d : ℝ) * ((r / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
      _ ≤ H ^ x * H ^ (55 / 100 - x : ℝ) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hH, add_sub_cancel]
  exact (hr.not_ge (Nat.le_floor hprod)).elim

private lemma apExtend_valid {J k : ℕ} {c : ℕ → ℝ}
    (hc : (∀ r ∈ artinOdd k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
      ArtinSplittings J k c) :
    (∀ r ∈ highModuli k, |apExtend k c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
      APSplit J k (apExtend k c) := by
  constructor
  · intro r _
    unfold apExtend
    split
    · exact hc.1 r (by assumption)
    · rw [abs_zero]; positivity
  intro x hx hx'
  obtain ⟨N, b, α, β, hb, hαβ, hs, hsum⟩ := hc.2 x hx hx'
  refine ⟨N, b, α, β, hb, hαβ, hs, ?_⟩
  intro r hr
  by_cases ho : r ∈ artinOdd k
  · rw [apExtend, ite_eq_left ho]
    exact hsum r ho
  obtain ⟨hI, hodd⟩ := mem_filter.mp hr
  have hl := (mem_Ioc.mp hI).1
  have hr' : ⌊((2 ^ k : ℕ) : ℝ) ^ (55 / 100 : ℝ)⌋₊ < r := by
    exact lt_of_not_ge fun hu => ho (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hu⟩, hodd⟩)
  rw [apExtend, ite_eq_right ho]
  exact (sum_eq_zero fun i _ => mul_eq_zero_of_right _ (apConvolution_zero (hs i) hr')).symm

private lemma apExtend_weighted (k : ℕ) (T : Finset ℕ) (c f : ℕ → ℝ)
    (hf : ∀ r, ¬ Nat.Coprime 30 r → f r = 0) :
    weightedError ((artinHigh k).filter (fun r => r ∈ T)) c f =
      weightedError T (apExtend k c) f := by
  have heq : (artinHigh k).filter (fun r => r ∈ T) = T.filter (fun r => r ∈ artinHigh k) := by
    rw [filter_mem_eq_inter, filter_mem_eq_inter, inter_comm]
  rw [weightedError, heq, sum_filter, weightedError]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : Nat.Coprime 30 r
  · by_cases ho : r ∈ artinOdd k
    · have h' : r ∈ artinHigh k := mem_filter.mpr ⟨ho, h⟩
      rw [ite_eq_left h', apExtend, ite_eq_left ho]
    · have h' : r ∉ artinHigh k := fun hr => ho (mem_filter.mp hr).1
      rw [ite_eq_right h', apExtend, ite_eq_right ho, zero_mul]
  · simp only [hf r h, mul_zero, ite_self]

private lemma apCentered_zero {H r : ℕ} {F : ArithmeticFunction ℝ} (hr : ¬ Nat.Coprime 30 r) :
    apCentered H r F = 0 := by
  unfold apCentered
  refine sum_eq_zero fun n _ => ?_
  rw [apKernel, ite_eq_right (fun h => hr h.2), mul_zero]

private lemma upper_cutoff_le (k : ℕ) :
    ⌊((2 ^ k : ℕ) : ℝ) ^ (55 / 100 : ℝ)⌋₊ ≤ ⌊((2 ^ k : ℕ) : ℝ) ^ (14 / 25 : ℝ)⌋₊ ∧
    ⌊((2 ^ k : ℕ) : ℝ) ^ (14 / 25 : ℝ)⌋₊ ≤ 2 ^ k := by
  have hH : 1 ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))
  refine ⟨Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH (by norm_num)), ?_⟩
  have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH (show (14/25:ℝ) ≤ 1 by norm_num))
  simpa only [Real.rpow_one, Nat.floor_natCast] using h

private lemma apHigh_subset (k : ℕ) : artinHigh k ⊆ Ioc 0 (2 ^ k) := by
  intro r hr
  have hI := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hr).1).1
  obtain ⟨hl, hu⟩ := upper_cutoff_le k
  exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hI.1, hI.2.trans (hl.trans hu)⟩

private lemma outside_tail {k r : ℕ} {σ : ℝ} (hr : r ∈ artinHigh k)
    (h : r ∉ highModuliAbove σ k) : (r : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)^σ := by
  obtain ⟨hI, ho⟩ := mem_filter.mp (mem_filter.mp hr).1
  have hcap : r ≤ ⌊((2 ^ k : ℕ) : ℝ)^σ⌋₊ := by
    by_contra! hlt
    exact h (mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨hlt, (mem_Ioc.mp hI).2.trans (upper_cutoff_le k).1⟩, ho⟩)
  exact (Nat.cast_le.mpr hcap).trans (Nat.floor_le (by positivity))

/-- Restore the omitted interval below the internal cutoff by the
estimate for moduli below the square root. -/
theorem high_of_tuples (hp : APSaving apPair) (hq : APSaving apQuad) : HighStatement := by
  intro hg J ε hε
  have he : 0 < ε / 5 := by positivity
  let σ : ℝ := 49999 / 100000
  have hσ : σ < 1 / 2 := by unfold σ; norm_num
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((((hp hg J _ he).and (hq hg J _ he)).and (apMass_saving hg J he)).and
      (grh_subroot_saving hg J hσ he))
  refine ⟨max 64 K, le_max_left _ _, ?_⟩
  intro k hk c hc
  obtain ⟨⟨⟨h₂, h₄⟩, hm⟩, hlo⟩ := hK k ((le_max_right _ _).trans hk)
  let H : ℕ := 2 ^ k
  let T := highModuliAbove σ k
  let S := (artinHigh k).filter (fun r => r ∈ T)
  let R := (artinHigh k).filter (fun r => r ∉ T)
  have hc' : ∀ r ∈ artinHigh k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J :=
    fun r hr => hc.1 r (mem_filter.mp hr).1
  have hs : S ⊆ artinHigh k := filter_subset _ _
  have hsplit := apExtend_valid hc
  have hpair : |weightedError S c (apPair H)| ≤ ε / 5 * scale k := by
    rw [apExtend_weighted k T c (apPair H) (fun _ hr => apCentered_zero hr)]
    exact h₂ _ hsplit
  have hquad : |weightedError S c (apQuad H)| ≤ ε / 5 * scale k := by
    rw [apExtend_weighted k T c (apQuad H) (fun _ hr => apCentered_zero hr)]
    exact h₄ _ hsplit
  have hmass : |weightedError S c (apMass H)| ≤ ε / 5 * scale k :=
    hm S c (hs.trans (apHigh_subset k)) (fun r hr => hc' r (hs hr))
  have hlow : |weightedError R c (artinError H)| ≤ ε / 5 * scale k := by
    refine hlo R c ?_
    intro r hr
    obtain ⟨hI, hT⟩ := mem_filter.mp hr
    exact ⟨(mem_filter.mp hI).2, outside_tail hI hT, hc' r hI⟩
  have hdecomp : weightedError (artinHigh k) c (artinError H) =
      weightedError S c (artinError H) + weightedError R c (artinError H) :=
    (sum_filter_add_sum_filter_not (artinHigh k) (fun r => r ∈ T)
      (fun r => c r * artinError H r)).symm
  change |weightedError (artinHigh k) c (artinError H)| ≤ ε * scale k
  rw [hdecomp, weightedError_eq_apTuples H c (fun _ hr => (mem_filter.mp (hs hr)).2), abs_le]
  rw [abs_le] at hpair hquad hmass hlow
  constructor <;> linarith only [hpair.1, hpair.2, hquad.1, hquad.2, hmass.1, hmass.2,
    hlow.1, hlow.2]

end HBFixedSieve
