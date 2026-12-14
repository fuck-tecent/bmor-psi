import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringWindow
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringTuple

/-!
Extraction and recombination of the weighted nonempty column choices.
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0,
via DyadicChowlaOai007H1BaseBridge.StridedCentering.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge

open Finset Filter
open scoped Classical


theorem partial_tuple_bin (hM : PrimeReciprocalInput) (h : ℕ) (hh : 0 < h)
    (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : ℕ) (P : Fin J → Finset ℕ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j k, k ≠ j → Disjoint (P j) (P k)) →
      ∀ (I : Finset (Fin J)) (q : ℕ) (X T η : ℝ) (j : ℤ),
      0 < q →
      Real.exp (L ^ (1000 : ℝ)) ≤ X →
      0 < η → η < Real.log 2 →
      j ∈ paddingBinIndices L η →
      T = X * Real.exp ((j : ℝ) * η) →
      ∀ f g : ℕ → ℂ, OneBounded f → OneBounded g → Dilation f g L → WindowBound f B X L →
      ∀ (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → actualPaddingBin η (Real.log d) j q) →
      (∀ y : (i : {i // i ∉ I}) → P i, ∀ z ∈ primeTupleSlice P I,
        eligible ((∏ i, (y i).val) * z) q →
          Real.exp ((j : ℝ) * η) / (q * ∏ i, ((y i).val : ℝ)) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ Real.exp η * (Real.exp ((j : ℝ) * η) / (q * ∏ i, ((y i).val : ℝ))) ∧
          Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ Real.exp (2 * L) ∧
          avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖positivePrefix (tuplePartialProfile f g P I q eligible h) ⌊T⌋₊ /
          (⌊T⌋₊ : ℂ)‖ ≤
        (C * L ^ (-21 / 20 : ℝ)) *
          ((1 / (q : ℝ)) * ∏ i : {i // i ∉ I}, primeHarmonicMass (P i)) := by
  obtain ⟨C, hC, hb⟩ := rough_real_bin hM h hh B hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (10 : ℝ)] with L hb hL10
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  intro J P hp hd I q X T η j hq hXexp hη hηlog hj hT f g hf hg hdil hwin eligible helig hZ
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hXexp
  have hXone : 1 ≤ X := (Real.one_le_exp (by positivity)).trans hXexp
  have hTge : X ≤ T := by
    rw [hT]
    exact bin_cutoff_ge L η X hη hXpos.le j hj
  have hTone : 1 ≤ T := hXone.trans hTge
  have hTN : 0 < ⌊T⌋₊ := Nat.floor_pos.mpr hTone
  have hu (y : (i : {i // i ∉ I}) → P i) : 0 < q * ∏ i, (y i).val :=
    Nat.mul_pos hq (prod_pos fun i _ => (hp i _ (y i).property).pos)
  have hτ : 0 < Real.exp η := Real.exp_pos η
  have hτtwo : Real.exp η < 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hηlog
  have hηone : η ≤ 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  have hcancel : ∀ y : (i : {i // i ∉ I}) → P i,
      ((primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)).Nonempty →
      ∀ m n : ℕ, 0 < m → 0 < n →
        f ((q * ∏ i, (y i).val) * m) * g ((q * ∏ i, (y i).val) * n) = f m * g n := by
    rintro y ⟨z, hz⟩
    obtain ⟨hz', he⟩ := mem_filter.mp hz
    have ht : 0 < ∏ i, (y i).val := prod_pos fun i _ => (hp i _ (y i).property).pos
    have hzpos := primeTupleSlice_pos P I hp hz'
    apply hdil _ (hu y)
    apply le_trans _ (bin_product_bound (Nat.mul_pos ht hzpos) hq hL₁ hη hηone hj (helig _ _ he))
    exact_mod_cast Nat.mul_le_mul_left q (Nat.le_mul_of_pos_right _ hzpos)
  rw [tuplePartialProfile_prefix f g P hp hd I q hq eligible h ⌊T⌋₊ hcancel]
  have hYbound (y : (i : {i // i ∉ I}) → P i) :
      ‖positivePrefix (roughShiftProfile f g
          ((primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)) h)
          (⌊T⌋₊ / (q * ∏ i, (y i).val)) /
        ((⌊T⌋₊ / (q * ∏ i, (y i).val) : ℕ) : ℂ)‖ ≤ C * L ^ (-21 / 20 : ℝ) := by
    let u := q * ∏ i, (y i).val
    let Z := (primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)
    change ‖roughShiftAverage f g Z h (⌊T⌋₊ / u)‖ ≤ C * L ^ (-21 / 20 : ℝ)
    by_cases hZne : Z.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hZne
      have hz₀' := hZ y z₀ (mem_filter.mp hz₀).1 (mem_filter.mp hz₀).2
      let M := Real.exp ((j : ℝ) * η) / (q * ∏ i, ((y i).val : ℝ))
      have hu_eq : (u : ℝ) = (q : ℝ) * ∏ i, ((y i).val : ℝ) := by
        dsimp only [u]; push_cast; rfl
      have hMpos : 0 < M := div_pos (Real.exp_pos _) (by rw [← hu_eq]; exact_mod_cast hu y)
      have hMhalf : (1 / 2 : ℝ) ≤ M := by
        have he1 : (1 : ℝ) ≤ Real.exp (L ^ (199 / 200 : ℝ)) :=
          Real.one_le_exp (Real.rpow_nonneg hLp.le _)
        have hzle : (1 : ℝ) ≤ Real.exp η * M := he1.trans (hz₀'.2.2.1.trans hz₀'.2.1)
        nlinarith
      have hYeq : T / (u : ℝ) = X * M := by
        rw [hT, hu_eq]; dsimp only [M]; ring
      have hYlo : X / 2 ≤ T / (u : ℝ) := by
        rw [hYeq]
        nlinarith
      have hYhi : T / (u : ℝ) ≤ X * Real.exp (200 * L) := by
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu y
        have hjhi : (j : ℝ) * η ≤ 100 * L := ((mem_paddingBinIndices_iff L η j hη).mp hj).2
        calc
          T / (u : ℝ) ≤ T / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one hu1
          _ = X * Real.exp ((j : ℝ) * η) := by rw [div_one, hT]
          _ ≤ X * Real.exp (200 * L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hXpos.le
      have hfloor_eq : ⌊T⌋₊ / u = ⌊T / (u : ℝ)⌋₊ := (Nat.floor_div_natCast T u).symm
      rw [hfloor_eq]
      exact hb X (T / (u : ℝ)) M (Real.exp η) hXexp hYlo hYhi hτ hτtwo f g hf hg hwin Z
        (fun z hz => hZ y z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
    · have he : Z = ∅ := not_nonempty_iff_eq_empty.mp hZne
      rw [he]
      simp only [roughShiftAverage, roughShiftProfile, sum_empty, positivePrefix, sum_const_zero,
        zero_div, norm_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg hLp.le _)
  have he := indexed_rescaled_prefix_bound
    (fun y : (i : {i // i ∉ I}) → P i => q * ∏ i, (y i).val)
    (fun y => roughShiftProfile f g
      ((primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)) h)
    ⌊T⌋₊ (C * L ^ (-21 / 20 : ℝ)) hTN (by positivity) hu hYbound
  simpa only [Nat.cast_mul, Nat.cast_prod, retained_tuple_reciprocal_sum] using he

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
