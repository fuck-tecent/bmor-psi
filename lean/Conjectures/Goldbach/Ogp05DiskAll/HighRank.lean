import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.TupleRank
import Conjectures.Goldbach.Ogp00ElliottAll.Trace23

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

open Filter

lemma eventually_minor_norm :
    ∀ᶠ L : ℝ in atTop, ∀ (h : G), (gnorm h : ℝ) ≤ Real.exp L → ∀ R Q D B : ℕ,
      (R : ℝ) ≤ 2 * L → (Q : ℝ) ≤ Real.exp (100 * L + 1) →
      (D : ℝ) ≤ Real.exp (2 * L) → (B : ℝ) ≤ Real.exp L →
      (rankProduct (2 * R * (gnorm h * Q * D) * B) : ℝ) ≤ Real.exp (214 * L) := by
  filter_upwards [eventually_column_minor_size_exp 1, eventually_ge_atTop 1] with L hx hl
  intro h hh R Q D B hR hQ hD hB
  have h1 : (2:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hi := hx R Q D B hR hQ hD hB
  have hmul : (2 * (2 * R * (gnorm h * Q * D) * B) : ℝ) ≤ Real.exp (107 * L) := by
    calc
      _ = 2 * (gnorm h : ℝ) * ((2 * R * (1 * Q * D) * B : ℕ) : ℝ) := by push_cast; ring
      _ ≤ Real.exp L * Real.exp L * Real.exp (105 * L) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [rankProduct, Nat.cast_pow, show (214 : ℝ)*L = 2*(107*L) by ring, two_mul (107 * L : ℝ), Real.exp_add, ← pow_two]
  push_cast
  exact pow_le_pow_left₀ (by positivity) hmul 2

section MWalksHighRankFixedPadding

open Finset
open scoped Classical

lemma outside_column_mass_bound {J R : ℕ} (P : Fin J → Finset G)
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

theorem high_rank_fixed_padding_sum {J R : ℕ} (P : Fin J → Finset G)
    (F : Finset (ColumnPrimeAssignment J R P))
    (hR : 0 < R) (forward : Fin R → Bool) (padding : Fin R → G) (j : Fin J)
    (h : G) (Q D B H r : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, IsPrimaryPrime p) (hV : 0 < primeHarmonicMass (P j))
    (hmass : ∀ l, primeHarmonicMass (P l) ≤ U) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ gnorm p) (hbound : ∀ p ∈ P j, gnorm p ≤ B)
    (hq : ∀ i, gnorm (padding i) ≤ Q)
    (hd : ∀ w ∈ F, ∀ i, gnorm (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ∀ w ∈ F,
      ¬ColumnLowRank (tupleColumnPattern w hR forward padding j) hR h perfect cut r)
    (base : ColumnPrimeAssignment J R P → G)
    (hlit : ∀ w ∈ F, ∀ i ∈ perfect, ((w j i).val : G) ∣ base w +
      wordDisplacement h ((columnTupleWord w forward padding).take i.val)) :
    (∑ w ∈ F, columnReciprocalWeight w) ≤
      (Fintype.card (CrudeColumnPatternCode J R) : ℝ) * U ^ (R * J) *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (rankProduct (2 * R * (gnorm h * Q * D) * B)) : ℝ))) ^ r) := by
  let fiber (c : CrudeColumnPatternCode J R) := F.filter (fun w =>
    ∀ l i k, decodeCrudeColumnPattern c l i k = decide (w l i = w l k))
  let saving := Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
    (1 + (Nat.log 2 (rankProduct (2 * R * (gnorm h * Q * D) * B)) : ℝ))) ^ r)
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

end MWalksHighRankFixedPadding

section MWalksHighRankPaddingSum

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

theorem high_rank_column_padding_sum {J R : ℕ} (P : Fin J → Finset G) (Qp : Finset G)
    (F : Finset (ColumnPrimeAssignment J R P × (Fin R → G)))
    (hR : 0 < R) (forward : Fin R → Bool) (j : Fin J)
    (h : G) (Q D B H r M : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, IsPrimaryPrime p) (hV : 0 < primeHarmonicMass (P j))
    (hmass : ∀ l, primeHarmonicMass (P l) ≤ U) (hQmass : primeHarmonicMass Qp ≤ U)
    (hH : 0 < H) (hlo : ∀ p ∈ P j, H ≤ gnorm p) (hbound : ∀ p ∈ P j, gnorm p ≤ B)
    (hq : ∀ a ∈ F, ∀ i, gnorm (a.2 i) ≤ Q)
    (hd : ∀ a ∈ F, ∀ i, gnorm (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D)
    (hsq : ∀ a ∈ F, ∀ i, Canonical (a.2 i))
    (hpool : ∀ a ∈ F, ∀ i, (a.2 i).primeFactors ⊆ Qp)
    (hcount : ∀ a ∈ F, ∀ i, (a.2 i).primeFactors.card ≤ M)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ∀ a ∈ F,
      ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j) hR h perfect cut r)
    (base : ColumnPrimeAssignment J R P → (Fin R → G) → G)
    (hlit : ∀ a ∈ F, ∀ i ∈ perfect, ((a.1 j i).val : G) ∣ base a.1 a.2 +
      wordDisplacement h ((columnTupleWord a.1 forward a.2).take i.val)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 *
      ∏ p ∈ paddingPrimeSupport a.2, (gnorm p : ℝ)⁻¹) ≤
      ((Fintype.card (CrudeColumnPatternCode J R) : ℝ) * U ^ (R * J) *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (rankProduct (2 * R * (gnorm h * Q * D) * B)) : ℝ))) ^ r)) *
      ((∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ (R * M)) := by
  let K := (Fintype.card (CrudeColumnPatternCode J R) : ℝ) * U ^ (R * J) *
    Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
      (1 + (Nat.log 2 (rankProduct (2 * R * (gnorm h * Q * D) * B)) : ℝ))) ^ r)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfiber (q : Fin R → G) (hqF : q ∈ F.image Prod.snd) :
      (∑ w ∈ (F.filter (fun a => a.2 = q)).image Prod.fst, columnReciprocalWeight w) ≤ K := by
    let G := (F.filter (fun a => a.2 = q)).image Prod.fst
    have hmem (w : ColumnPrimeAssignment J R P) (hw : w ∈ G) : (w, q) ∈ F := by
      obtain ⟨a, ha, haw⟩ := mem_image.mp hw
      have he : a = (w, q) := Prod.ext haw (mem_filter.mp ha).2
      exact he ▸ (mem_filter.mp ha).1
    obtain ⟨a, ha, haq⟩ := mem_image.mp hqF
    have hq' : ∀ i, gnorm (q i) ≤ Q := by simpa only [haq] using hq a ha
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
    (fun q => ∏ p ∈ paddingPrimeSupport q, (gnorm p : ℝ)⁻¹)
    columnReciprocalWeight K (fun _ => by positivity) hfiber
  exact hb.trans (mul_le_mul_of_nonneg_left hpad hK)

end MWalksHighRankPaddingSum
section MWalksHighRankActualDecay

open Finset Filter
open scoped Classical

theorem eventually_actual_high_rank_decay (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : G), (gnorm h : ℝ) ≤ Real.exp L → ∀ (J R M Q D B H : ℕ) (P : Fin J → Finset G) (Qp : Finset G)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → G)))
      (forward : Fin R → Bool) (j : Fin J) (perfect : Finset (Fin R)) (cut : Fin R)
      (base : ColumnPrimeAssignment J R P → (Fin R → G) → G)
      (weight : ColumnPrimeAssignment J R P × (Fin R → G) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, primeHarmonicMass (P l) ≤ L ^ (2 : ℕ)) →
      primeHarmonicMass Qp ≤ L ^ (2 : ℕ) → 1 ≤ primeHarmonicMass (P j) →
      (∀ p ∈ P j, IsPrimaryPrime p) → (∀ p ∈ P j, H ≤ gnorm p) → (∀ p ∈ P j, gnorm p ≤ B) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (B : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, gnorm (a.2 i) ≤ Q) →
      (∀ a ∈ F, ∀ i, gnorm (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ∀ i, Canonical (a.2 i)) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors ⊆ Qp) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors.card ≤ M) →
      (∀ a ∈ F, ¬ColumnLowRank (tupleColumnPattern a.1 (by omega) forward a.2 j)
        (by change 0 < R; omega) h perfect cut ⌊L ^ (1 / 50 : ℝ)⌋₊) →
      (∀ a ∈ F, ∀ i ∈ perfect, ((a.1 j i).val : G) ∣ base a.1 a.2 +
        wordDisplacement h ((columnTupleWord a.1 forward a.2).take i.val)) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∀ a ∈ F, weight a ≤ W) →
      (∑ a ∈ F, weight a * columnReciprocalWeight a.1 *
        ∏ p ∈ paddingPrimeSupport a.2, (gnorm p : ℝ)⁻¹) ≤
          Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  let K := Cw + 2 * (3 + 7 * Cm + 4 * Cj) + 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK2 : 2 ≤ K := by dsimp [K]; linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_rank_floor_bounds, eventually_minor_norm,
    eventually_rank_log_budget 214 (by norm_num),
    eventually_high_rank_total K hK] with L hL hlog hr hminor hlogminor hdecay
  intro h hsize J R M Q D B H P Qp F forward j perfect cut base weight W
    hR hRL hJ hM hT hRp hmass hQmass hV hprime hlo hB hQ hD hBexp hH
    hq hd hsq hpool hcount hrank hlit hW hWexp hweight
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hU : 1 ≤ L ^ (2 : ℕ) := one_le_pow₀ hL
  have hHp : (0 : ℝ) < H := (Real.exp_pos _).trans_le hH
  have hHN : 0 < H := by exact_mod_cast hHp
  let r := ⌊L ^ (1 / 50 : ℝ)⌋₊
  let saving := Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
    (1 + (Nat.log 2 (rankProduct (2 * R * (gnorm h * Q * D) * B)) : ℝ))) ^ r)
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
      ∏ p ∈ paddingPrimeSupport a.2, (gnorm p : ℝ)⁻¹) ≤ cost * saving := by
    calc
      _ ≤ W * (∑ a ∈ F, columnReciprocalWeight a.1 *
          ∏ p ∈ paddingPrimeSupport a.2, (gnorm p : ℝ)⁻¹) := by
        rw [mul_sum]
        apply sum_le_sum
        intro a ha
        have ha' := mul_le_mul_of_nonneg_right (hweight a ha)
          (mul_nonneg (columnReciprocalWeight_nonneg a.1) (by positivity :
            0 ≤ ∏ p ∈ paddingPrimeSupport a.2, (gnorm p : ℝ)⁻¹))
        simpa only [mul_assoc] using ha'
      _ ≤ _ := by
        have hb := mul_le_mul_of_nonneg_left hraw hW
        convert hb using 1; dsimp [cost, saving]; ring
  have hm := hlogminor _ (hminor h hsize R Q D B hRL hQ hD hBexp)
  have hm' : 1 + (Nat.log 2 (rankProduct (2 * R * (gnorm h * Q * D) * B)) : ℝ) ≤
      Real.exp (K * Real.log L) := hm.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hK2 (by linarith)))
  exact hdecay r (rankProduct (2 * R * (gnorm h * Q * D) * B)) (primeHarmonicMass (P j)) H cost _
    hr.1 hr.2 hV hH hm' (by dsimp [cost]; positivity) hc htotal

end MWalksHighRankActualDecay
section MWalksTupleWordPrimeSupport

open Finset
open scoped Classical

noncomputable def tuplePrimeSupport {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) : Finset G :=
  univ.biUnion (fun j => (univ.image (w j)).image Subtype.val)

lemma mem_tuplePrimeSupport {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (p : G) :
    p ∈ tuplePrimeSupport w ↔ ∃ j i, (w j i).val = p := by
  simp only [tuplePrimeSupport, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨j, q, ⟨i, rfl⟩, rfl⟩
    exact ⟨j, i, rfl⟩
  · rintro ⟨j, i, rfl⟩
    exact ⟨j, w j i, ⟨i, rfl⟩, rfl⟩

lemma tuplePrimeSupport_reciprocal {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (∏ p ∈ tuplePrimeSupport w, (gnorm p : ℝ)⁻¹) = columnReciprocalWeight w := by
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

lemma tupleWord_primeSupport {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (q : Fin R → G)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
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
    rw [primeFactors_mul (hq i) (ht i), mem_union] at hp
    rcases hp with hp | hp
    · exact Or.inr ⟨i, hp⟩
    · rw [columnTuple_primeFactors w i hprime hdisjoint] at hp
      obtain ⟨j, _, hj⟩ := mem_image.mp hp
      exact Or.inl ⟨j, i, hj⟩
  · rintro (⟨j, i, rfl⟩ | ⟨i, hp⟩)
    · refine ⟨⟨forward i, columnTuple w i, q i⟩, ⟨i, rfl⟩, ?_⟩
      rw [primeFactors_mul (hq i) (ht i), mem_union]
      apply Or.inr
      rw [columnTuple_primeFactors w i hprime hdisjoint]
      exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
    · refine ⟨⟨forward i, columnTuple w i, q i⟩, ⟨i, rfl⟩, ?_⟩
      rw [primeFactors_mul (hq i) (ht i), mem_union]
      exact Or.inl hp

lemma tupleWord_reciprocal {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (q : Fin R → G)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (hq : ∀ i, q i ≠ 0)
    (hsep : Disjoint (tuplePrimeSupport w) (paddingPrimeSupport q)) :
    columnReciprocalWeight w * (∏ p ∈ paddingPrimeSupport q, (gnorm p : ℝ)⁻¹) =
      ∏ p ∈ wordDivisorPrimeSupport (columnTupleWord w forward q), (gnorm p : ℝ)⁻¹ := by
  rw [tupleWord_primeSupport w forward q hprime hdisjoint hq, prod_union hsep,
    tuplePrimeSupport_reciprocal w hdisjoint]

theorem columnTupleWord_injective {J R : ℕ} {P : Fin J → Finset G}
    (forward : Fin R → Bool) (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun a : ColumnPrimeAssignment J R P × (Fin R → G) =>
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

end MWalksTupleWordPrimeSupport

section MBoundsTraceCatalogMaps

open Finset
open scoped Classical

def columnNatCode {J R : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (a : ColumnPrimeAssignment J R P × (Fin R → Q)) :
    ColumnPrimeAssignment J R P × (Fin R → G) :=
  (a.1, fun i => (a.2 i).val)

lemma columnNatCode_injective {J R : ℕ} {P : Fin J → Finset G} {Q : Finset G} :
    Function.Injective (columnNatCode (P := P) (Q := Q) (R := R)) := by
  intro a b hab
  dsimp only [columnNatCode] at hab
  apply Prod.ext
  · exact congrArg (@Prod.fst (ColumnPrimeAssignment J R P) (Fin R → G)) hab
  · funext i
    exact Subtype.ext (congrFun
      (congrArg (@Prod.snd (ColumnPrimeAssignment J R P) (Fin R → G)) hab) i)

def columnStepCode {J R : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (forward : Fin R → Bool) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) :
    Fin R → SignedStep :=
  fun i => ⟨forward i, columnTuple a.1 i, (a.2 i).val⟩

lemma columnStepCode_word {J R : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (forward : Fin R → Bool) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) :
    List.ofFn (columnStepCode forward a) =
      columnTupleWord a.1 forward (fun i => (a.2 i).val) := rfl

lemma columnStepCode_injective {J R : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (forward : Fin R → Bool) (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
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

end MBoundsTraceCatalogMaps
