import Conjectures.Erdos.EpsMrtL2ShortVariance.PairEnergy
import Conjectures.Erdos.EpsMrtL2ShortVariance.PairedBands

namespace MrtShortVariance

open Filter Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

set_option maxHeartbeats 1000000 in
theorem atypical_shift_count :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P Q η : ℝ, 2 ≤ P → 1 < Real.log P → P ≤ Q →
      ∀ hQ : 1 ≤ Real.log Q,
      let L := Real.log (N : ℝ)
      let J := mellinBandCount Q (Real.sqrt L) hQ
      let D := canonicalMellinBands P Q η
      let S := (Ioc N (2 * N)).filter (fun n => ¬mrtTypical (range J) D.primes n)
      ∀ d : ℕ, 0 < d → Real.log (d : ℝ) ≤ P * Real.log 2 →
      (positiveShiftCount S d : ℝ) ≤
        (N : ℝ) * (C * (Real.log P / Real.log Q) ^ 2 + 2 / L ^ (1 / 50 : ℝ)) := by
  obtain ⟨C, hC, hpair⟩ := paired_prime_bands
  refine ⟨4 * C, by positivity, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually hpair, hlog.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ)]
    with N hpair hL hN
  intro P Q η hP hlogP hPQ hQ
  dsimp only
  let L := Real.log (N : ℝ)
  let J := mellinBandCount Q (Real.sqrt L) hQ
  let D := canonicalMellinBands P Q η
  let S := (Ioc N (2 * N)).filter (fun n => ¬mrtTypical (range J) D.primes n)
  let I := ↥(Icc 1 J : Finset ℕ)
  let p := fun i : I => mrtBandLower P Q i.val
  let q := fun i : I => mrtBandUpper Q i.val
  let W := fun i : I => mrtPrimeBand (p i) (q i)
  let r := fun i : I => Real.log (p i) / Real.log (q i)
  let _ : NeZero N := ⟨hN.ne'⟩
  let μ := uniformFiniteLaw (Fin N)
  intro d hd hdlog
  have hL₀ : 0 < L := by linarith
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hI (i : I) : 1 ≤ i.val := (mem_Icc.mp i.property).1
  have hJ' (i : I) : i.val - 1 < J := by have := mem_Icc.mp i.property; omega
  have hSmall (i : I) : q i ≤ Real.exp (L ^ (99 / 100 : ℝ)) := by
    have hh := selected_mellin_bands_sieve Q (N : ℝ) hQ hL (i.val - 1) (mem_range.mpr (hJ' i))
    simpa only [show i.val - 1 + 1 = i.val by have := hI i; omega] using hh
  have hJcap : (J : ℝ) ≤ L := mrt_band_count_le_scale Q L J hL hQ
    (fun j hj => hSmall ⟨j, hj⟩)
  have hD₁ (i : I) : 2 ≤ p i ∧ p i ≤ q i := mrt_band_endpoints P Q i.val (hI i) hP hPQ hQ
  have hlow (i : I) : P ≤ p i := by
    have hh := mrt_band_lower_monotone P Q 1 i.val le_rfl (hI i) hP hPQ hlogP
    rwa [mrtBandLower_one P Q (by linarith)] at hh
  have hNsize : (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N := by
    have hh := Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hL (show (199 / 200 : ℝ) ≤ 1 by norm_num))
    rw [Real.exp_log hN₀] at hh
    linarith
  have hdis (i j : I) (hij : i.val < j.val) : Disjoint (W i) (W j) := by
    apply disjoint_left.mpr
    intro a ha hb
    have hai := (mrtPrimeBand_bounds (by linarith [(hD₁ i).1])
      (by linarith [(hD₁ i).1, (hD₁ i).2]) ha).2
    have haj := (mrtPrimeBand_bounds (by linarith [(hD₁ j).1])
      (by linarith [(hD₁ j).1, (hD₁ j).2]) hb).1
    exact (not_lt_of_ge hai) ((mrt_band_gap P Q i.val j.val (hI i) hij hP hPQ hlogP).trans haj)
  let E := fun (ij : I × I) (n : Fin N) =>
    mrtPrimeAvoids (W ij.1) (N + 1 + n.val) ∧ mrtPrimeAvoids (W ij.2) (N + 1 + n.val + d)
  have hE (ij : I × I) : μ.probability (E ij) ≤ C * r ij.1 * r ij.2 + 2 * L ^ (-100 : ℝ) := by
    obtain ⟨i, j⟩ := ij
    apply hpair (p i) (q i) (p j) (q j) (hD₁ i).1 (hD₁ j).1 (hD₁ i).2 (hD₁ j).2
      (max_le (hSmall i) (hSmall j)) (N + 1) N d hNsize hd
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact Or.inl (hdis i j h)
    · have he : i = j := Subtype.ext h
      subst j
      exact Or.inr ⟨rfl, rfl, hdlog.trans
        (mul_le_mul_of_nonneg_right (hlow i) (Real.log_nonneg (by norm_num)))⟩
    · exact Or.inl (hdis j i h).symm
  let bad := fun n : ℕ => ¬mrtTypical (range J) D.primes n
  have hUB : μ.probability (fun i => bad (N + 1 + i.val) ∧ bad (N + 1 + i.val + d)) ≤
      ∑ ij : I × I, (C * r ij.1 * r ij.2 + 2 * L ^ (-100 : ℝ)) := by
    have he (n : ℕ) : bad n ↔ ∃ i : I, mrtPrimeAvoids (W i) n := by
      change (¬mrtTypical (range J) (canonicalMellinBands P Q η).primes n) ↔ _
      rw [canonical_typical_iff]
      simp only [mrtTypical, mem_univ, forall_true_left, not_forall, not_exists, not_and, mrtPrimeAvoids]
      rfl
    have hh : (fun i : Fin N => bad (N + 1 + i.val) ∧ bad (N + 1 + i.val + d)) =
        (fun i => ∃ ij : I × I, E ij i) := by
      funext n
      apply propext
      rw [he, he]
      exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨(i, j), hi, hj⟩,
        fun ⟨ij, hi, hj⟩ => ⟨⟨ij.1, hi⟩, ⟨ij.2, hj⟩⟩⟩
    rw [hh]
    exact (FiniteLaw.probability_exists_le μ E).trans (sum_le_sum (fun ij _ => hE ij))
  have hsum : (∑ i : I, r i) ≤ 2 * (Real.log P / Real.log Q) := by
    have hh := mrt_band_ratio_sum P Q J (by linarith) (by linarith)
    have he : (∑ j ∈ Icc 1 J, Real.log (mrtBandLower P Q j) / Real.log (mrtBandUpper Q j)) =
        ∑ i : I, r i :=
      sum_subtype (p := fun i : ℕ => i ∈ Icc 1 J) _ (fun _ => Iff.rfl)
        (fun j : ℕ => Real.log (mrtBandLower P Q j) / Real.log (mrtBandUpper Q j))
    rw [he] at hh
    simpa only [div_eq_mul_inv, mul_assoc] using hh
  have hCard : Fintype.card I = J := by simp [I]
  have hbudget :
      (∑ ij : I × I, (C * r ij.1 * r ij.2 + 2 * L ^ (-100 : ℝ))) ≤
        4 * C * (Real.log P / Real.log Q) ^ 2 + 2 / L ^ (1 / 50 : ℝ) := by
    have hmain : C * (∑ i : I, r i) ^ 2 ≤ 4 * C * (Real.log P / Real.log Q) ^ 2 := by
      have hr (i : I) : 0 ≤ r i := div_nonneg (Real.log_nonneg (by linarith [(hD₁ i).1]))
        (Real.log_nonneg (by linarith [(hD₁ i).1, (hD₁ i).2]))
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg (fun i _ => hr i)) hsum 2)
        hC.le).trans_eq (by ring)
    have htail : (J : ℝ) ^ 2 * (2 * L ^ (-100 : ℝ)) ≤ 2 / L ^ (1 / 50 : ℝ) := by
      calc
        _ ≤ L ^ 2 * (2 * L ^ (-100 : ℝ)) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcap 2) (by positivity)
        _ = 2 * L ^ (-98 : ℝ) := by
          rw [show L ^ (2 : ℕ) = L ^ (2 : ℝ) by norm_num,
            show L ^ (2 : ℝ) * (2 * L ^ (-100 : ℝ)) = 2 * (L ^ (2 : ℝ) * L ^ (-100 : ℝ)) by ring,
            ← Real.rpow_add hL₀]
          norm_num
        _ ≤ _ := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hL₀.le]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)
    calc
      _ = C * (∑ i : I, r i) ^ 2 + (J : ℝ) ^ 2 * (2 * L ^ (-100 : ℝ)) := by
        rw [sum_add_distrib, Fintype.sum_prod_type, sum_const]
        simp only [card_univ, Fintype.card_prod, hCard, nsmul_eq_mul, Nat.cast_mul]
        simp_rw [← mul_sum, ← sum_mul]
        rw [← mul_sum]
        ring
      _ ≤ _ := add_le_add hmain htail
  have hind : positiveShiftCount S d ≤
      ((range N).filter (fun i => bad (N + 1 + i) ∧ bad (N + 1 + i + d))).card := by
    unfold positiveShiftCount
    let g := fun n : ℕ => n - (N + 1)
    apply card_le_card_of_injOn g
    · intro n hn
      have hn' := mem_filter.mp hn
      have h₁ := mem_filter.mp hn'.1
      have h₂ := mem_filter.mp hn'.2
      obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp h₁.1
      have he : N + 1 + g n = n := by unfold g; omega
      exact mem_filter.mpr ⟨mem_range.mpr (by unfold g; omega), by
        rw [he]; exact ⟨h₁.2, h₂.2⟩⟩
    · intro m hm n hn he
      have h₁ := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hm)).1).1).1
      have h₂ := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hn)).1).1).1
      unfold g at he
      omega
  let e : ℕ → Prop := fun i => bad (N + 1 + i) ∧ bad (N + 1 + i + d)
  have hh : (uniformFiniteLaw (Fin N)).probability (fun j => e j.val) ≤ _ := hUB.trans hbudget
  rw [uniformFiniteLaw_nat_count N e] at hh
  have heq : @Finset.filter ℕ e (fun i => Classical.propDecidable (e i)) (range N) =
      (range N).filter e := filter_congr_decidable _ _ _
  rw [heq] at hh
  have hcast : (positiveShiftCount S d : ℝ) ≤
      ((range N).filter (fun i => bad (N + 1 + i) ∧ bad (N + 1 + i + d))).card := by exact_mod_cast hind
  apply hcast.trans
  change ((range N).filter e).card ≤
    (N : ℝ) * (4 * C * (Real.log P / Real.log Q) ^ 2 + 2 / L ^ (1 / 50 : ℝ))
  rw [mul_comm (N : ℝ)]
  exact (div_le_iff₀ hN₀).mp hh

end

end MrtShortVariance
