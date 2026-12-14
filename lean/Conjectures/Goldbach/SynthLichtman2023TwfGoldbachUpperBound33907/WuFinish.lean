import Mathlib
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights

/-!
Adapted from Goldbach-Proofs, PortWangSieveS1BaseCountLowerPremise/UpperWeights.lean
and PortWangSieveS1BaseCountLowerPremise/Prefixes.lean.
Revision c6a5a42cd0b842eec733443a0beacaa839792dba, Apache-2.0.
Modified by Tazocin for comparison with arbitrary finite products.
-/

noncomputable section

namespace WuChen

open Finset Filter
open scoped Topology
open Dyadic2k.P3star (twinFactor twinDefect twinFactor_pos twinFactor_le_one
  twinFactor_multipliable)

def finiteTwin (P : ℕ) : ℝ :=
  ∏ p ∈ (Icc 3 P).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)

def finiteDiv (N P : ℕ) : ℝ :=
  ∏ p ∈ (Icc 3 P).filter (fun p : ℕ => p.Prime ∧ p ∣ N), ((p : ℝ) - 1) / ((p : ℝ) - 2)

private theorem twin_eq (P : ℕ) :
    finiteTwin P = ∏ p ∈ (Icc 3 P).filter Nat.Prime, twinFactor p := by
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨h, pr⟩ := mem_filter.mp hp
  have h2 : 2 < p := (mem_Icc.mp h).1
  simp [twinFactor, twinDefect, pr, h2]

theorem finiteTwin_nonneg (P : ℕ) : 0 ≤ finiteTwin P := by
  rw [twin_eq]
  exact prod_nonneg fun p _ => (twinFactor_pos p).le

theorem universal_le_finite (P : ℕ) : WangSieve.universal ≤ finiteTwin P := by
  have ht : Tendsto (fun s : Finset ℕ => ∏ p ∈ s, twinFactor p) atTop (𝓝 WangSieve.universal) :=
    twinFactor_multipliable.hasProd
  rw [twin_eq]
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop ((Icc 3 P).filter Nat.Prime)] with S h
  exact prod_le_prod_of_subset_of_le_one₀ h (fun p _ => (twinFactor_pos p).le)
    (fun p _ _ => twinFactor_le_one p)

theorem finiteDiv_one (N P : ℕ) : 1 ≤ finiteDiv N P := by
  apply one_le_prod₀
  intro p hp
  have h : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
  exact (one_le_div (by linarith : (0 : ℝ) < p - 2)).mpr (by linarith)

private theorem finiteDiv_sub {N : ℕ} (hN : 0 < N) (P : ℕ) :
    ((Icc 3 P).filter fun p => p.Prime ∧ p ∣ N) ⊆ N.primeFactors.filter (2 < ·) := by
  intro p hp
  obtain ⟨h, pr, hd⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr, hd, hN.ne'⟩, (mem_Icc.mp h).1⟩

theorem divisorFactor_eq {N : ℕ} (hN : 0 < N) : WangSieve.divisorFactor N = finiteDiv N N := by
  unfold WangSieve.divisorFactor finiteDiv
  refine prod_congr (Subset.antisymm ?_ (finiteDiv_sub hN N)) fun _ _ => rfl
  intro p hp
  obtain ⟨h, h2⟩ := mem_filter.mp hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h2, Nat.le_of_dvd hN hd⟩, hpr, hd⟩

theorem divisorFactor_le_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ, max 3 ⌊Real.log (N : ℝ)⌋₊ ≤ P →
      WangSieve.divisorFactor N ≤ finiteDiv N P * (1 + δ) := by
  filter_upwards [FIGold.upper_large_divisor_product hδ, eventually_gt_atTop (0 : ℕ)] with N he hN
  intro P hP
  let S := N.primeFactors.filter (2 < ·)
  let T := (Icc 3 P).filter fun p => p.Prime ∧ p ∣ N
  have hsub : T ⊆ S := finiteDiv_sub hN P
  have h1 : S \ T ⊆ N.primeFactors := fun p hp => (mem_filter.mp (mem_sdiff.mp hp).1).1
  have ht := he (S \ T) h1 (by
    intro p hp
    obtain ⟨h, hnot⟩ := mem_sdiff.mp hp
    obtain ⟨h', h2⟩ := mem_filter.mp h
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp h'
    refine hP.trans_lt (lt_of_not_ge fun hle => hnot ?_)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h2, hle⟩, hpr, hd⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (zero_le_one.trans (finiteDiv_one N P)))
  change (∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
    (∏ p ∈ T, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
    (∏ p ∈ S \ T, ((p : ℝ) - 1) / ((p : ℝ) - 2))
  rw [mul_comm, prod_sdiff hsub]

theorem scale_compare {N Q : ℕ} (P : ℕ) {k c d : ℝ} (hk : 0 ≤ k)
    (hu : WangSieve.divisorFactor N ≤ finiteDiv N Q * c) (hd : k * c ≤ d) :
    k * WangSieve.H N ≤ d * finiteTwin P * finiteDiv N Q * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
  have hs : WangSieve.sing N ≤ finiteTwin P * (finiteDiv N Q * c) :=
    mul_le_mul (universal_le_finite P) hu (zero_le_one.trans (WangSieve.divisorFactor_one N))
      (finiteTwin_nonneg P)
  have hm : k * WangSieve.sing N ≤ d * finiteTwin P * finiteDiv N Q := calc
    _ ≤ k * (finiteTwin P * (finiteDiv N Q * c)) := mul_le_mul_of_nonneg_left hs hk
    _ = k * c * finiteTwin P * finiteDiv N Q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (finiteTwin_nonneg P))
      (zero_le_one.trans (finiteDiv_one N Q))
  unfold WangSieve.H
  rw [← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg N))
    (sq_nonneg (Real.log (N : ℝ)))

theorem finish (h : ∀ᶠ N : ℕ in atTop, Even N →
      (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
        (67813 / 10000 : ℝ) * WangSieve.H N) :
    (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
      let P : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)));
      let sing : ℝ :=
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
        (((33907 : ℝ) / 10000) + ε) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by
  intro ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    (h.and (divisorFactor_le_log (by norm_num : (0 : ℝ) < 1 / 100000)))
  refine ⟨max 16 n, le_max_left _ _, fun N hN hd => ?_⟩
  obtain ⟨hc, ht⟩ := hn N ((le_max_right _ _).trans hN)
  let P := max 3 ⌊Real.log (N : ℝ)⌋₊
  have hm : (67813 / 10000 : ℝ) * (1 + 1 / 100000) ≤ (33907 / 10000 + ε) * 2 := by
    linarith only [hε]
  have hh := (hc (even_iff_two_dvd.mpr hd)).trans
    (scale_compare P (by norm_num) (ht P le_rfl) hm)
  rw [mul_assoc (33907 / 10000 + ε) 2, mul_assoc (33907 / 10000 + ε)] at hh
  unfold finiteDiv finiteTwin at hh
  convert hh using 1 <;> congr!

theorem finish_all (h : ∀ᶠ N : ℕ in atTop, Even N →
      (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
        (67813 / 10000 : ℝ) * WangSieve.H N) :
    (letI := Classical.propDecidable;
∃ A₀ : ℕ, 6 ≤ A₀ ∧
  ∀ a : ℕ, A₀ ≤ a → a % 2 = 0 →
    ∀ P : ℕ, 3 ≤ P →
      (((Finset.Icc 2 (a - 2)).filter
        (fun p : ℕ => p.Prime ∧ (a - p).Prime)).card : ℝ) ≤
        ((33907 : ℝ) / 10000) * 2 *
          (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => p.Prime),
            (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ (Finset.Icc 3 a).filter (fun p : ℕ => p.Prime ∧ (p ∣ a)),
            (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (a : ℝ) / ((Real.log (a : ℝ)) ^ 2)) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  refine ⟨max 6 n, le_max_left _ _, fun a ha hd P _ => ?_⟩
  have ha0 : 0 < a := lt_of_lt_of_le (by omega : 0 < max 6 n) ha
  have hsub : ((Icc 2 (a - 2)).filter (fun p : ℕ => p.Prime ∧ (a - p).Prime)) ⊆
      ((Icc 2 a).filter (fun p : ℕ => p.Prime ∧ (a - p).Prime)) := by
    intro p hp
    obtain ⟨hmem, hp'⟩ := mem_filter.mp hp
    obtain ⟨h2, hle⟩ := mem_Icc.mp hmem
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h2, hle.trans (Nat.sub_le _ _)⟩, hp'⟩
  have hc := hn a ((le_max_right _ _).trans ha) (Nat.even_iff.mpr hd)
  have hu : WangSieve.divisorFactor a ≤ finiteDiv a a * 1 := by rw [divisorFactor_eq ha0, mul_one]
  have hm : (67813 / 10000 : ℝ) * 1 ≤ 33907 / 10000 * 2 := by norm_num
  have hh := (Nat.cast_le.mpr (card_le_card hsub)).trans
    (hc.trans (scale_compare P (by norm_num) hu hm))
  unfold finiteDiv finiteTwin at hh
  convert hh using 1 <;> congr!

end WuChen

end
