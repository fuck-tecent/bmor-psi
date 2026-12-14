import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1HarmanGridCore

/-!
`Part1HarmanGrid`: Complete `q`-free upper bound `drop2_sum_le` on Drop 2A + Drop 2B
(`≤ 0.785 * x / log x`), assembling `drop2_grid_boxes_le` with `m = 1` and `4-prime` tails.
-/

namespace MaynardPascadi.Part1Harman

open Finset Filter Set Real Complex
open scoped BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Part1Fund

noncomputable section

private lemma sum_le_sum_of_inj_maps {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (φ : α → β) (f : β → ℝ)
    (hmaps : ∀ a ∈ s, φ a ∈ t) (hinj : Set.InjOn φ (s : Set α)) (hf : ∀ b ∈ t, 0 ≤ f b) :
    ∑ a ∈ s, f (φ a) ≤ ∑ b ∈ t, f b := by
  rw [← Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun b hb _ => hf b hb

private lemma drop2_swap_pairs (x : ℝ) (Y_a Y_b z₀ : ℕ) :
    let P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
    let Drop2 := (P_a.powerset.filter (IsLeaf Y_a Y_b)).filter (fun S =>
      S.card = 2 ∧ (Y_b < subsetProd S ∨ (subsetProd S ≤ Y_a ∧ ∃ h : S.Nonempty, Y_b < subsetProd S * S.min' h)))
    let Pairs2 := (P_a ×ˢ P_a).filter (fun pp => pp.2 < pp.1 ∧
      (Y_b < pp.1 * pp.2 ∨ (pp.1 * pp.2 ≤ Y_a ∧ Y_b < pp.1 * pp.2 * pp.2)))
    (∑ n ∈ Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊,
      ∑ S ∈ Drop2, if h : S.Nonempty then
        if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0
      else 0) ≤
    ∑ pp ∈ Pairs2, ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2)), roughInd (pp.2 - 1) m := by
  intro P_a Drop2 Pairs2
  rw [Finset.sum_comm]
  -- Map `S ∈ Drop2` injectively to `(S.max' h, S.min' h) ∈ Pairs2`!
  have hper_S : ∀ S ∈ Drop2,
      (∑ n ∈ Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊, if h : S.Nonempty then
        if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0
      else 0) ≤
      if h : S.Nonempty then
        ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / subsetProd S), roughInd (S.min' h - 1) m
      else 0 := by
    intro S hS
    have hne : S.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1
    rw [dite_eq_left hne]
    have hSP : S ⊆ P_a := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
    have hprod_pos : 1 ≤ subsetProd S := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hSP hp)).2.pos
    simp_rw [dite_eq_left hne]
    rw [← Finset.sum_filter]
    have hinj : ∀ n ∈ (Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊).filter (fun n => subsetProd S ∣ n),
        n / subsetProd S ∈ Finset.Icc 1 (⌊x⌋₊ / subsetProd S) := by
      intro n hn
      obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hnI).1; omega) hdvd) hprod_pos,
        Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩
    have hbij : (∑ n ∈ (Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊).filter (fun n => subsetProd S ∣ n),
          roughInd (S.min' hne - 1) (n / subsetProd S)) =
        ∑ m ∈ ((Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊).filter (fun n => subsetProd S ∣ n)).image (· / subsetProd S),
          roughInd (S.min' hne - 1) m := by
      symm
      refine Finset.sum_image fun n₁ hn₁ n₂ hn₂ heq => ?_
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2
      rw [← h1, ← h2, heq]
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hinj) fun _ _ _ => roughInd_nonneg _ _
  refine (Finset.sum_le_sum hper_S).trans ?_
  -- Direct injective image into `Pairs2`:
  let φ : Finset ℕ → ℕ × ℕ := fun S => if h : S.Nonempty then (S.max' h, S.min' h) else (0, 0)
  have hcard2_eq : ∀ S ∈ Drop2, ∀ h : S.Nonempty,
      S = {S.max' h, S.min' h} ∧ S.min' h < S.max' h ∧ subsetProd S = S.max' h * S.min' h := by
    intro S hS h
    have hc2 : S.card = 2 := (Finset.mem_filter.mp hS).2.1
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    have hlt : min a b < max a b := lt_of_le_of_ne (min_le_max) (by
      intro heq
      rcases le_total a b with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at heq; exact hab heq
      · rw [min_eq_right hle, max_eq_left hle] at heq; exact hab heq.symm)
    have hmax : ({a, b} : Finset ℕ).max' h = max a b := by
      apply le_antisymm
      · exact Finset.max'_le _ _ _ fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · exact le_max_left _ _
          · rw [Finset.mem_singleton.mp hz2]; exact le_max_right _ _
      · exact max_le (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
          (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hmin : ({a, b} : Finset ℕ).min' h = min a b := by
      apply le_antisymm
      · exact le_min (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
          (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · exact Finset.le_min' _ _ _ fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · exact min_le_left _ _
          · rw [Finset.mem_singleton.mp hz2]; exact min_le_right _ _
    rw [hmax, hmin]
    have hset : ({a, b} : Finset ℕ) = {max a b, min a b} := by
      rcases le_total a b with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]; ext z; simp [or_comm]
      · rw [max_eq_left hle, min_eq_right hle]
    have hprod : subsetProd ({a, b} : Finset ℕ) = max a b * min a b := by
      unfold subsetProd; rw [Finset.prod_pair hab]
      rcases le_total a b with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, mul_comm]
      · rw [max_eq_left hle, min_eq_right hle]
    exact ⟨hset, hlt, hprod⟩
  have hmaps : ∀ S ∈ Drop2, φ S ∈ Pairs2 := by
    intro S hS
    have hne : S.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1
    have hSP : S ⊆ P_a := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
    have h2 := hcard2_eq S hS hne
    have hcond := (Finset.mem_filter.mp hS).2.2
    dsimp only [φ]; rw [dite_eq_left hne]
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hSP (Finset.max'_mem S hne), hSP (Finset.min'_mem S hne)⟩, h2.2.1, ?_⟩
    rw [← h2.2.2]
    rcases hcond with hgt | ⟨hle, ⟨h', hgt'⟩⟩
    · exact Or.inl hgt
    · exact Or.inr ⟨hle, hgt'⟩
  have hinj : Set.InjOn φ (Drop2 : Set (Finset ℕ)) := by
    intro S₁ h1 S₂ h2 heq
    have hne1 : S₁.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
    have hne2 : S₂.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
    dsimp only [φ] at heq; rw [dite_eq_left hne1, dite_eq_left hne2] at heq
    have hpair := Prod.mk.inj heq
    rw [(hcard2_eq S₁ h1 hne1).1, (hcard2_eq S₂ h2 hne2).1, hpair.1, hpair.2]
  calc ∑ S ∈ Drop2, (if h : S.Nonempty then ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / subsetProd S), roughInd (S.min' h - 1) m else 0)
      = ∑ S ∈ Drop2, ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / ((φ S).1 * (φ S).2)), roughInd ((φ S).2 - 1) m := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have hne : S.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1
        dsimp only [φ]; simp only [dite_eq_left hne, (hcard2_eq S hS hne).2.2]
    _ ≤ ∑ pp ∈ Pairs2, ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2)), roughInd (pp.2 - 1) m :=
        sum_le_sum_of_inj_maps φ
          (fun pp => ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2)), roughInd (pp.2 - 1) m)
          hmaps hinj (fun _ _ => Finset.sum_nonneg fun _ _ => roughInd_nonneg _ _)

private lemma drop2_m4_box_le {x : ℝ} (hxpos : (0 : ℝ) < x) (hx1 : (1 : ℝ) ≤ x) (hlogx : (600000 : ℝ) ≤ Real.log x)
    (hMNx : ∀ u v : ℝ, (1 / 10 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      ∑ p ∈ (Finset.Icc (⌊x ^ u⌋₊ + 1) ⌊x ^ v⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤ (v - u) / u + 1 / 1000000)
    (hpi_d : ∀ (U d_int : ℕ), 14 ≤ d_int → d_int ≤ 100 → U ≤ ⌊x⌋₊ → x ^ ((d_int : ℝ) / 100) / 2 ≤ (U : ℝ) →
      (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) ≤ (1007 / 1000 : ℝ) * (100 / (d_int : ℝ)) * ((U : ℝ) / Real.log x)) :
    let B_p1 := (Finset.Icc (⌊x ^ ((2 : ℝ) / 7 - 1 / 10000)⌋₊ + 1) ⌊x ^ ((2 : ℝ) / 7 + 1 / 10000)⌋₊).filter Nat.Prime
    let B_p2 := (Finset.Icc (⌊x ^ ((1 : ℝ) / 7 - 1 / 10000)⌋₊ + 1) ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊).filter Nat.Prime
    (∑ p₁ ∈ B_p1, ∑ p₂ ∈ B_p2, ∑ q₁ ∈ B_p2, ∑ q₂ ∈ B_p2, ∑ q₃ ∈ B_p2,
      (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁ * q₂ * q₃))).filter Nat.Prime).card : ℝ)) ≤
    (1 / 1000 : ℝ) * x / Real.log x := by
  intro B_p1 B_p2
  have hM1 : (∑ p ∈ B_p1, (1 / (p : ℝ))) ≤ 1 / 1000 :=
    (hMNx ((2 : ℝ) / 7 - 1 / 10000) ((2 : ℝ) / 7 + 1 / 10000) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hM2 : (∑ p ∈ B_p2, (1 / (p : ℝ))) ≤ 2 / 1000 :=
    (hMNx ((1 : ℝ) / 7 - 1 / 10000) ((1 : ℝ) / 7 + 1 / 10000) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hpt : ∀ p₁ ∈ B_p1, ∀ p₂ ∈ B_p2, ∀ q₁ ∈ B_p2, ∀ q₂ ∈ B_p2, ∀ q₃ ∈ B_p2,
      (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁ * q₂ * q₃))).filter Nat.Prime).card : ℝ) ≤
        10 * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) * (1 / (q₁ : ℝ)) * (1 / (q₂ : ℝ)) * (1 / (q₃ : ℝ)) * (x / Real.log x) := by
    intro p₁ hp1 p₂ hp2 q₁ hq1 q₂ hq2 q₃ hq3
    set P5 := p₁ * p₂ * q₁ * q₂ * q₃
    set U5 := ⌊x⌋₊ / P5
    have hP5_pos : 1 ≤ P5 := by
      have h1 := (Finset.mem_filter.mp hp1).2.pos
      have h2 := (Finset.mem_filter.mp hp2).2.pos
      have h3 := (Finset.mem_filter.mp hq1).2.pos
      have h4 := (Finset.mem_filter.mp hq2).2.pos
      have h5 := (Finset.mem_filter.mp hq3).2.pos
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4) h5
    have hU5_le : (U5 : ℝ) ≤ x / (P5 : ℝ) :=
      (Nat.cast_div_le (m := ⌊x⌋₊) (n := P5) (α := ℝ)).trans
        (div_le_div_of_nonneg_right (Nat.floor_le hxpos.le) (by positivity))
    by_cases hUbig : x ^ ((14 : ℝ) / 100) / 2 ≤ (U5 : ℝ)
    · have hpi := hpi_d U5 14 le_rfl (by norm_num) (Nat.div_le_self _ _) hUbig
      calc (((Finset.Icc 1 U5).filter Nat.Prime).card : ℝ)
          ≤ (1007 / 1000 : ℝ) * (100 / (14 : ℝ)) * ((U5 : ℝ) / Real.log x) := hpi
        _ ≤ 10 * ((x / (P5 : ℝ)) / Real.log x) :=
            mul_le_mul (by norm_num) (div_le_div_of_nonneg_right hU5_le (by linarith)) (by positivity) (by norm_num)
        _ = 10 * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) * (1 / (q₁ : ℝ)) * (1 / (q₂ : ℝ)) * (1 / (q₃ : ℝ)) * (x / Real.log x) := by
            dsimp only [P5]; push_cast; ring
    · push_neg at hUbig
      -- `U5 < x^{14/100} / 2`, while `P5 ≤ x^{6/7 + 5/10000}`, so `U5 ≤ x / (P5 * log x)` trivially!
      have hcard : (((Finset.Icc 1 U5).filter Nat.Prime).card : ℝ) ≤ (U5 : ℝ) := by
        have : ((Finset.Icc 1 U5).filter Nat.Prime).card ≤ U5 :=
          (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
        exact_mod_cast this
      have hP5_le : (P5 : ℝ) ≤ x ^ ((6 : ℝ) / 7 + 5 / 10000) := by
        have h1 : (p₁ : ℝ) ≤ x ^ ((2 : ℝ) / 7 + 1 / 10000) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2).trans (Nat.floor_le (by positivity))
        have h2 : (p₂ : ℝ) ≤ x ^ ((1 : ℝ) / 7 + 1 / 10000) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).2).trans (Nat.floor_le (by positivity))
        have h3 : (q₁ : ℝ) ≤ x ^ ((1 : ℝ) / 7 + 1 / 10000) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).2).trans (Nat.floor_le (by positivity))
        have h4 : (q₂ : ℝ) ≤ x ^ ((1 : ℝ) / 7 + 1 / 10000) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq2).1).2).trans (Nat.floor_le (by positivity))
        have h5 : (q₃ : ℝ) ≤ x ^ ((1 : ℝ) / 7 + 1 / 10000) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq3).1).2).trans (Nat.floor_le (by positivity))
        dsimp only [P5]; push_cast
        calc (p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)
            ≤ x ^ ((2 : ℝ) / 7 + 1 / 10000) * x ^ ((1 : ℝ) / 7 + 1 / 10000) *
              x ^ ((1 : ℝ) / 7 + 1 / 10000) * x ^ ((1 : ℝ) / 7 + 1 / 10000) * x ^ ((1 : ℝ) / 7 + 1 / 10000) :=
              mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity))
                h3 (Nat.cast_nonneg _) (by positivity)) h4 (Nat.cast_nonneg _) (by positivity))
                h5 (Nat.cast_nonneg _) (by positivity)
          _ = x ^ ((6 : ℝ) / 7 + 5 / 10000) := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
      have htriv : (U5 : ℝ) ≤ 10 * (x / (P5 : ℝ)) / Real.log x := by
        rw [le_div_iff₀ (by linarith), ← mul_div_assoc, le_div_iff₀ (by positivity)]
        have hprod_lt : (U5 : ℝ) * Real.log x * (P5 : ℝ) ≤ (x ^ ((14 : ℝ) / 100) / 2) * Real.log x * x ^ ((6 : ℝ) / 7 + 5 / 10000) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hUbig.le (by linarith)) hP5_le (by positivity) (by positivity)
        refine hprod_lt.trans ?_
        have hcomb : (x ^ ((14 : ℝ) / 100) / 2) * Real.log x * x ^ ((6 : ℝ) / 7 + 5 / 10000) =
            x ^ ((14 : ℝ) / 100 + ((6 : ℝ) / 7 + 5 / 10000)) * (Real.log x / 2) := by
          rw [Real.rpow_add hxpos ((14 : ℝ) / 100)]; ring
        -- Note: `14/100 + 6/7 + 5/10000 = 0.99764... < 0.998`!
        have hexp : x ^ ((14 : ℝ) / 100 + ((6 : ℝ) / 7 + 5 / 10000)) * Real.log x ≤ x := by
          have h1 : Real.log x ≤ x ^ ((1 : ℝ) / 500) := by
            rw [Real.rpow_def_of_pos hxpos]
            have hlin : Real.log x ≤ (Real.log x * ((1 : ℝ) / 500)) ^ 2 / 2 := by nlinarith only [hlogx]
            have hexp2 : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t := fun t ht => by
              have := Real.sum_le_exp_of_nonneg ht 3
              simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
            exact hlin.trans (hexp2 _ (by positivity))
          calc x ^ ((14 : ℝ) / 100 + ((6 : ℝ) / 7 + 5 / 10000)) * Real.log x
              ≤ x ^ ((14 : ℝ) / 100 + ((6 : ℝ) / 7 + 5 / 10000)) * x ^ ((1 : ℝ) / 500) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = x ^ ((14 : ℝ) / 100 + ((6 : ℝ) / 7 + 5 / 10000) + (1 : ℝ) / 500) := (Real.rpow_add hxpos _ _).symm
            _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            _ = x := Real.rpow_one x
        linarith only [hcomb, hexp, hxpos]
      refine (hcard.trans htriv).trans_eq ?_
      dsimp only [P5]; push_cast; ring
  calc _ ≤ ∑ p₁ ∈ B_p1, ∑ p₂ ∈ B_p2, ∑ q₁ ∈ B_p2, ∑ q₂ ∈ B_p2, ∑ q₃ ∈ B_p2,
          (10 * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) * (1 / (q₁ : ℝ)) * (1 / (q₂ : ℝ)) * (1 / (q₃ : ℝ)) * (x / Real.log x)) :=
        Finset.sum_le_sum fun p₁ hp1 => Finset.sum_le_sum fun p₂ hp2 =>
          Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 =>
            Finset.sum_le_sum fun q₃ hq3 => hpt p₁ hp1 p₂ hp2 q₁ hq1 q₂ hq2 q₃ hq3
    _ = 10 * (∑ p₁ ∈ B_p1, (1 / (p₁ : ℝ))) * (∑ p₂ ∈ B_p2, (1 / (p₂ : ℝ))) ^ 4 * (x / Real.log x) := by
        have hrew : ∀ p₁ p₂ q₁ q₂ q₃ : ℕ,
            10 * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) * (1 / (q₁ : ℝ)) * (1 / (q₂ : ℝ)) * (1 / (q₃ : ℝ)) * (x / Real.log x) =
            (10 * (x / Real.log x)) * ((1 / (p₁ : ℝ)) * ((1 / (p₂ : ℝ)) * ((1 / (q₁ : ℝ)) * ((1 / (q₂ : ℝ)) * (1 / (q₃ : ℝ)))))) :=
          fun _ _ _ _ _ => by ring
        simp_rw [hrew, ← Finset.mul_sum]
        simp_rw [← Finset.sum_mul]
        ring
    _ ≤ 10 * (1 / 1000) * (2 / 1000) ^ 4 * (x / Real.log x) := by
        have h4 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hM2 4
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hM1 (by norm_num)) h4
          (by positivity) (by norm_num)) (by positivity)
    _ ≤ (1 / 1000 : ℝ) * x / Real.log x := by
        have : 0 ≤ x / Real.log x := by positivity
        have h1 : 10 * (1 / 1000 : ℝ) * (2 / 1000 : ℝ) ^ 4 * (x / Real.log x) ≤ (1 / 1000 : ℝ) * (x / Real.log x) :=
          mul_le_mul_of_nonneg_right (by norm_num) this
        linarith only [h1, (show (1 / 1000 : ℝ) * (x / Real.log x) = (1 / 1000 : ℝ) * x / Real.log x by ring)]

private lemma drop2_S4_sum_le {x δ : ℝ} (hxpos : (0 : ℝ) < x) (hx1 : (1 : ℝ) ≤ x)
    (hlogx : (600000 : ℝ) ≤ Real.log x) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8)
    (h32_x : (32 : ℝ) < x ^ ((1 : ℝ) / 20000))
    (Pairs2 : Finset (ℕ × ℕ))
    (hPairs2_sub : ∀ pp ∈ Pairs2, pp.1.Prime ∧ pp.2.Prime)
    (hpp_bounds : ∀ pp ∈ Pairs2,
      ⌊x ^ ((14 : ℝ) / 100)⌋₊ < pp.2 ∧ pp.2 < pp.1 ∧ pp.1 ≤ ⌊x ^ ((43 : ℝ) / 100)⌋₊ ∧
      x ^ ((1 : ℝ) / 7 - 12 * δ) / 2 < (pp.2 : ℝ) ∧
      x ^ ((4 : ℝ) / 7 - 6 * δ) - 1 < (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ))
    (hm4_bd : (∑ p₁ ∈ (Finset.Icc (⌊x ^ ((2 : ℝ) / 7 - 1 / 10000)⌋₊ + 1) ⌊x ^ ((2 : ℝ) / 7 + 1 / 10000)⌋₊).filter Nat.Prime,
      ∑ p₂ ∈ (Finset.Icc (⌊x ^ ((1 : ℝ) / 7 - 1 / 10000)⌋₊ + 1) ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊).filter Nat.Prime,
      ∑ q₁ ∈ (Finset.Icc (⌊x ^ ((1 : ℝ) / 7 - 1 / 10000)⌋₊ + 1) ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊).filter Nat.Prime,
      ∑ q₂ ∈ (Finset.Icc (⌊x ^ ((1 : ℝ) / 7 - 1 / 10000)⌋₊ + 1) ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊).filter Nat.Prime,
      ∑ q₃ ∈ (Finset.Icc (⌊x ^ ((1 : ℝ) / 7 - 1 / 10000)⌋₊ + 1) ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊).filter Nat.Prime,
        (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁ * q₂ * q₃))).filter Nat.Prime).card : ℝ)) ≤
      (1 / 1000 : ℝ) * x / Real.log x) :
    (∑ pp ∈ Pairs2,
      (((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2))).filter
        (fun m => 2 ≤ m ∧ (∀ q ∈ m.primeFactors, pp.2 ≤ q) ∧ m.primeFactorsList.length = 4)).card : ℝ)) ≤
    (1 / 1000 : ℝ) * x / Real.log x := by
  set B_p1 := (Finset.Icc (⌊x ^ ((2 : ℝ) / 7 - 1 / 10000)⌋₊ + 1) ⌊x ^ ((2 : ℝ) / 7 + 1 / 10000)⌋₊).filter Nat.Prime
  set B_p2 := (Finset.Icc (⌊x ^ ((1 : ℝ) / 7 - 1 / 10000)⌋₊ + 1) ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊).filter Nat.Prime
  set S4 : ℕ × ℕ → Finset ℕ := fun pp =>
    (Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2))).filter
      (fun m => 2 ≤ m ∧ (∀ q ∈ m.primeFactors, pp.2 ≤ q) ∧ m.primeFactorsList.length = 4)
  let T4 := Pairs2.sigma S4
  let f4 : (Σ _ : ℕ × ℕ, ℕ) → (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ := fun ⟨pp, m⟩ =>
    match m.primeFactorsList with
    | [q₁, q₂, q₃, q₄] => ((pp.1, pp.2, q₁, q₂, q₃), q₄)
    | _ => ((0, 0, 0, 0, 0), 0)
  let U4 := (B_p1 ×ˢ B_p2 ×ˢ B_p2 ×ˢ B_p2 ×ˢ B_p2).sigma (fun t =>
    (Finset.Icc 1 (⌊x⌋₊ / (t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2))).filter Nat.Prime)
  have hf4_inj : Set.InjOn f4 (T4 : Set (Σ _ : ℕ × ℕ, ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨pp₁, m₁⟩ := x₁; obtain ⟨pp₂, m₂⟩ := x₂
    have hm1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).2
    have hm2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).2
    dsimp only at hm1 hm2
    obtain ⟨q₁, q₂, q₃, q₄, hL1⟩ : ∃ q₁ q₂ q₃ q₄, m₁.primeFactorsList = [q₁, q₂, q₃, q₄] := by
      match h : m₁.primeFactorsList with
      | [a, b, c, d] => exact ⟨a, b, c, d, rfl⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        rw [h] at hm1; simp at hm1
    obtain ⟨r₁, r₂, r₃, r₄, hL2⟩ : ∃ r₁ r₂ r₃ r₄, m₂.primeFactorsList = [r₁, r₂, r₃, r₄] := by
      match h : m₂.primeFactorsList with
      | [a, b, c, d] => exact ⟨a, b, c, d, rfl⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        rw [h] at hm2; simp at hm2
    dsimp only [f4] at heq; rw [hL1, hL2] at heq
    have hpp_eq : pp₁ = pp₂ := Prod.ext (by injection heq with h1 _; injection h1) (by injection heq with h1 _; injection h1 with _ h2; injection h2)
    have hq_eq : [q₁, q₂, q₃, q₄] = [r₁, r₂, r₃, r₄] := by
      injection heq with h1 hq4
      injection h1 with _ h2; injection h2 with _ h3; injection h3 with hq1 h4; injection h4 with hq2 hq3
      rw [hq1, hq2, hq3, hq4]
    have hm_eq : m₁ = m₂ := by
      rw [← Nat.prod_primeFactorsList (by omega : m₁ ≠ 0), ← Nat.prod_primeFactorsList (by omega : m₂ ≠ 0),
        hL1, hL2, hq_eq]
    cases hpp_eq; cases hm_eq; rfl
  have hf4_maps : ∀ z ∈ T4, f4 z ∈ U4.image (fun w => (w.1, w.2)) := by
    intro ⟨pp, m⟩ hz
    obtain ⟨hpp, hmS4⟩ := Finset.mem_sigma.mp hz
    dsimp only at hpp hmS4
    obtain ⟨hmI, hm2, hrough, hlen4⟩ := Finset.mem_filter.mp hmS4
    have hb := hpp_bounds pp hpp
    have hm0 : m ≠ 0 := by omega
    obtain ⟨q₁, q₂, q₃, q₄, hL⟩ : ∃ q₁ q₂ q₃ q₄, m.primeFactorsList = [q₁, q₂, q₃, q₄] := by
      match h : m.primeFactorsList with
      | [a, b, c, d] => exact ⟨a, b, c, d, rfl⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        rw [h] at hlen4; simp at hlen4
    have hprod_m : q₁ * q₂ * q₃ * q₄ = m := by
      have h1 := Nat.prod_primeFactorsList hm0; rw [hL] at h1; simp at h1; linarith only [h1]
    have hpr : ∀ q ∈ [q₁, q₂, q₃, q₄], q.Prime := fun q hq => Nat.prime_of_mem_primeFactorsList (hL ▸ hq)
    have hge : ∀ q ∈ [q₁, q₂, q₃, q₄], pp.2 ≤ q := fun q hq =>
      hrough q (Nat.mem_primeFactors.mpr ⟨hpr q hq, Nat.dvd_of_mem_primeFactorsList (hL ▸ hq), hm0⟩)
    have hsort : List.Pairwise (· ≤ ·) ([q₁, q₂, q₃, q₄] : List ℕ) := hL ▸ (Nat.primeFactorsList_sorted m).pairwise
    simp at hsort
    have hq1p := hpr q₁ (by simp); have hq2p := hpr q₂ (by simp)
    have hq3p := hpr q₃ (by simp); have hq4p := hpr q₄ (by simp)
    have hp2_le_q1 : pp.2 ≤ q₁ := hge q₁ (by simp)
    have hq12 : q₁ ≤ q₂ := hsort.1.1
    have hq23 : q₂ ≤ q₃ := hsort.2.1.1
    have hq34 : q₃ ≤ q₄ := hsort.2.2
    have hprod_all_le : pp.1 * pp.2 * q₁ * q₂ * q₃ * q₄ ≤ ⌊x⌋₊ := by
      calc pp.1 * pp.2 * q₁ * q₂ * q₃ * q₄ = pp.1 * pp.2 * (q₁ * q₂ * q₃ * q₄) := by ring
        _ = pp.1 * pp.2 * m := by rw [hprod_m]
        _ ≤ pp.1 * pp.2 * (⌊x⌋₊ / (pp.1 * pp.2)) := Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hmI).2
        _ ≤ ⌊x⌋₊ := Nat.mul_div_le _ _
    have hprod_R : (pp.1 : ℝ) * (pp.2 : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) ≤ x := by
      have h1 : ((pp.1 * pp.2 * q₁ * q₂ * q₃ * q₄ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hprod_all_le
      push_cast at h1; exact h1.trans (Nat.floor_le hxpos.le)
    have hYb_half : x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 ≤ (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) := by
      have h2 : (2 : ℝ) ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := by
        rw [Real.rpow_def_of_pos hxpos]
        exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans
          (Real.exp_le_exp.mpr (by nlinarith))
      linarith only [hb.2.2.2.2, h2]
    have hp2_loR : x ^ ((1 : ℝ) / 7 - 12 * δ) / 2 < (pp.2 : ℝ) := hb.2.2.2.1
    have hq3_hiR : (q₃ : ℝ) ≤ x ^ ((1 : ℝ) / 7 + 1 / 10000) := by
      have hsq_le : (x ^ ((4 : ℝ) / 7 - 6 * δ) / 2) * (x ^ ((1 : ℝ) / 7 - 12 * δ) / 2) * (q₃ : ℝ) ^ 2 ≤ x := by
        have h1 : (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) * (q₃ : ℝ) ^ 2 ≤
            (pp.1 : ℝ) * (pp.2 : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
          have hle1 : (pp.2 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hp2_le_q1
          have hle2 : (pp.2 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast (hp2_le_q1.trans hq12)
          have hle4 : (q₃ : ℝ) ≤ (q₄ : ℝ) := by exact_mod_cast hq34
          have h12 := mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have h34 := mul_le_mul_of_nonneg_left hle4 (Nat.cast_nonneg q₃)
          have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left h1234 (by positivity : (0 : ℝ) ≤ (pp.1 : ℝ) * (pp.2 : ℝ))
          linarith only [hmul,
            (show (pp.1 : ℝ) * (pp.2 : ℝ) * ((pp.2 : ℝ) * (pp.2 : ℝ) * ((q₃ : ℝ) * (q₃ : ℝ))) =
              (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) * (q₃ : ℝ) ^ 2 by ring),
            (show (pp.1 : ℝ) * (pp.2 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ) * ((q₃ : ℝ) * (q₄ : ℝ))) =
              (pp.1 : ℝ) * (pp.2 : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) by ring)]
        have h2 : (x ^ ((4 : ℝ) / 7 - 6 * δ) / 2) * (x ^ ((1 : ℝ) / 7 - 12 * δ) / 2) ≤
            (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) := by
          have := mul_le_mul hYb_half hp2_loR.le (by positivity) (by positivity)
          linarith only [this]
        exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans (h1.trans hprod_R)
      have hq3_sq : (q₃ : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 7 + 1 / 10000)) ^ 2 := by
        have hcomb : (x ^ ((4 : ℝ) / 7 - 6 * δ) / 2) * (x ^ ((1 : ℝ) / 7 - 12 * δ) / 2) =
            x ^ ((5 : ℝ) / 7 - 18 * δ) / 4 := by rw [div_mul_div_comm, ← Real.rpow_add hxpos]; ring_nf
        rw [hcomb] at hsq_le
        have h4_le : (q₃ : ℝ) ^ 2 ≤ 4 * x ^ ((2 : ℝ) / 7 + 18 * δ) := by
          have hpos := Real.rpow_pos_of_pos hxpos ((5 : ℝ) / 7 - 18 * δ)
          have hxsplit : x = x ^ ((5 : ℝ) / 7 - 18 * δ) * x ^ ((2 : ℝ) / 7 + 18 * δ) := by
            rw [← Real.rpow_add hxpos]; norm_num
          nlinarith only [hsq_le, hpos, hxsplit]
        refine h4_le.trans ?_
        rw [sq, ← Real.rpow_add hxpos]
        calc (4 : ℝ) * x ^ ((2 : ℝ) / 7 + 18 * δ)
            ≤ x ^ ((1 : ℝ) / 20000) * x ^ ((2 : ℝ) / 7 + 18 * δ) :=
              mul_le_mul_of_nonneg_right (by linarith only [h32_x]) (by positivity)
          _ = x ^ ((1 : ℝ) / 20000 + ((2 : ℝ) / 7 + 18 * δ)) := (Real.rpow_add hxpos _ _).symm
          _ ≤ x ^ (((1 : ℝ) / 7 + 1 / 10000) + ((1 : ℝ) / 7 + 1 / 10000)) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      nlinarith [hq3_sq, Real.rpow_pos_of_pos hxpos ((1 : ℝ) / 7 + 1 / 10000)]
    have hp2_hiR : (pp.2 : ℝ) ^ 3 ≤ 2 * x ^ ((3 : ℝ) / 7 + 6 * δ) := by
      have h1 : (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) ^ 3 ≤
          (pp.1 : ℝ) * (pp.2 : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
        have hle1 : (pp.2 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hp2_le_q1
        have hle2 : (pp.2 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast (hp2_le_q1.trans hq12)
        have hle3 : (pp.2 : ℝ) ≤ (q₃ : ℝ) := by exact_mod_cast (hp2_le_q1.trans (hq12.trans hq23))
        have hle4 : (pp.2 : ℝ) ≤ (q₄ : ℝ) := by exact_mod_cast (hp2_le_q1.trans (hq12.trans (hq23.trans hq34)))
        have hprod4 : (pp.2 : ℝ) ^ 4 ≤ (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
          have ha := mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hb' := mul_le_mul hle3 hle4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hc := mul_le_mul ha hb' (by positivity) (by positivity)
          linarith only [hc]
        have := mul_le_mul_of_nonneg_left hprod4 (by positivity : (0 : ℝ) ≤ (pp.1 : ℝ) * (pp.2 : ℝ))
        linarith only [this]
      have h2 := (mul_le_mul_of_nonneg_right hYb_half (pow_nonneg (Nat.cast_nonneg _) 3)).trans (h1.trans hprod_R)
      have hxsplit : x = x ^ ((4 : ℝ) / 7 - 6 * δ) * x ^ ((3 : ℝ) / 7 + 6 * δ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      have hpos := Real.rpow_pos_of_pos hxpos ((4 : ℝ) / 7 - 6 * δ)
      nlinarith only [h2, hxsplit, hpos]
    have hp2_gt_lo : ⌊x ^ ((1 : ℝ) / 7 - 1 / 10000)⌋₊ < pp.2 := by
      have h1 : x ^ ((1 : ℝ) / 7 - 1 / 10000) ≤ x ^ ((1 : ℝ) / 7 - 12 * δ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        calc x ^ ((1 : ℝ) / 7 - 1 / 10000) * 2
            ≤ x ^ ((1 : ℝ) / 7 - 1 / 10000) * x ^ ((1 : ℝ) / 20000) :=
              mul_le_mul_of_nonneg_left (by linarith only [h32_x]) (by positivity)
          _ = x ^ ((1 : ℝ) / 7 - 1 / 10000 + 1 / 20000) := (Real.rpow_add hxpos _ _).symm
          _ ≤ x ^ ((1 : ℝ) / 7 - 12 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      exact_mod_cast lt_of_le_of_lt ((Nat.floor_le (by positivity)).trans h1) hp2_loR
    have hq3_le_hi : q₃ ≤ ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊ := Nat.le_floor hq3_hiR
    have hBp2 : ∀ r : ℕ, r.Prime → pp.2 ≤ r → r ≤ q₃ → r ∈ B_p2 := fun r hrp hr1 hr2 =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hr2.trans hq3_le_hi⟩, hrp⟩
    have hp1_in : pp.1 ∈ B_p1 := by
      have hp1p := (hPairs2_sub pp hpp).1
      have hp1_lo : ⌊x ^ ((2 : ℝ) / 7 - 1 / 10000)⌋₊ < pp.1 := by
        have hp2_sq_le : (pp.2 : ℝ) ^ 2 ≤ x ^ ((2 : ℝ) / 7 + 1 / 20000) := by
          have h6 : ((pp.2 : ℝ) ^ 2) ^ 3 ≤ (x ^ ((2 : ℝ) / 7 + 1 / 20000)) ^ 3 := by
            have hsq2 : ((pp.2 : ℝ) ^ 3) ^ 2 ≤ (2 * x ^ ((3 : ℝ) / 7 + 6 * δ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hp2_hiR 2
            calc ((pp.2 : ℝ) ^ 2) ^ 3 = ((pp.2 : ℝ) ^ 3) ^ 2 := by ring
              _ ≤ 4 * (x ^ ((3 : ℝ) / 7 + 6 * δ)) ^ 2 := by linarith only [hsq2]
              _ = 4 * x ^ ((6 : ℝ) / 7 + 12 * δ) := by rw [sq, ← Real.rpow_add hxpos]; ring_nf
              _ ≤ x ^ ((1 : ℝ) / 20000) * x ^ ((6 : ℝ) / 7 + 12 * δ) :=
                  mul_le_mul_of_nonneg_right (by linarith only [h32_x]) (by positivity)
              _ = x ^ ((6 : ℝ) / 7 + 12 * δ + 1 / 20000) := by rw [← Real.rpow_add hxpos]; congr 1; ring
              _ ≤ x ^ (((2 : ℝ) / 7 + 1 / 20000) * 3) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
              _ = (x ^ ((2 : ℝ) / 7 + 1 / 20000)) ^ 3 := by
                  rw [Real.rpow_mul hxpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          by_contra hgt; push_neg at hgt
          have hlt3 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
          linarith only [h6, hlt3]
        have hp1_gt : x ^ ((2 : ℝ) / 7 - 1 / 10000) < (pp.1 : ℝ) := by
          have hpos := Real.rpow_pos_of_pos hxpos ((2 : ℝ) / 7 + 1 / 20000)
          have h2_x : (2 : ℝ) < x ^ ((1 : ℝ) / 100000) := by
            rw [Real.rpow_def_of_pos hxpos]
            have h2e : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
            exact h2e.trans_le (Real.exp_le_exp.mpr (by linarith only [hlogx]))
          have hprod_lt : x ^ ((2 : ℝ) / 7 - 1 / 10000) * x ^ ((2 : ℝ) / 7 + 1 / 20000) <
              x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 := by
            rw [← Real.rpow_add hxpos, lt_div_iff₀ (by norm_num)]
            calc x ^ (((2 : ℝ) / 7 - 1 / 10000) + ((2 : ℝ) / 7 + 1 / 20000)) * 2
                < x ^ (((2 : ℝ) / 7 - 1 / 10000) + ((2 : ℝ) / 7 + 1 / 20000)) * x ^ ((1 : ℝ) / 100000) :=
                  mul_lt_mul_of_pos_left h2_x (by positivity)
              _ = x ^ ((4 : ℝ) / 7 - 4 / 100000) := by rw [← Real.rpow_add hxpos]; congr 1; ring
              _ ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          have h1 : (pp.1 : ℝ) * (pp.2 : ℝ) ^ 2 ≤ (pp.1 : ℝ) * x ^ ((2 : ℝ) / 7 + 1 / 20000) :=
            mul_le_mul_of_nonneg_left hp2_sq_le (Nat.cast_nonneg _)
          nlinarith only [hprod_lt, hYb_half, h1, hpos]
        exact_mod_cast lt_of_le_of_lt (Nat.floor_le (by positivity)) hp1_gt
      have hp1_hi : pp.1 ≤ ⌊x ^ ((2 : ℝ) / 7 + 1 / 10000)⌋₊ := by
        have hp2_5 : (x ^ ((1 : ℝ) / 7 - 12 * δ) / 2) ^ 5 ≤ (pp.2 : ℝ) ^ 5 :=
          pow_le_pow_left₀ (by positivity) hp2_loR.le 5
        have h1 : (pp.1 : ℝ) * (pp.2 : ℝ) ^ 5 ≤ x := by
          have hle1 : (pp.2 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hp2_le_q1
          have hle2 : (pp.2 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast (hp2_le_q1.trans hq12)
          have hle3 : (pp.2 : ℝ) ≤ (q₃ : ℝ) := by exact_mod_cast (hp2_le_q1.trans (hq12.trans hq23))
          have hle4 : (pp.2 : ℝ) ≤ (q₄ : ℝ) := by exact_mod_cast (hp2_le_q1.trans (hq12.trans (hq23.trans hq34)))
          have hprod4 : (pp.2 : ℝ) ^ 4 ≤ (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
            have ha := mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            have hb' := mul_le_mul hle3 hle4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            linarith only [mul_le_mul ha hb' (by positivity) (by positivity)]
          have := mul_le_mul_of_nonneg_left hprod4 (by positivity : (0 : ℝ) ≤ (pp.1 : ℝ) * (pp.2 : ℝ))
          linarith only [this, hprod_R]
        have h2 : (pp.1 : ℝ) * (x ^ ((5 : ℝ) / 7 - 60 * δ) / 32) ≤ x := by
          have heq : (x ^ ((1 : ℝ) / 7 - 12 * δ) / 2) ^ 5 = x ^ ((5 : ℝ) / 7 - 60 * δ) / 32 := by
            rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; push_cast; norm_num; ring_nf
          exact (mul_le_mul_of_nonneg_left (heq ▸ hp2_5) (Nat.cast_nonneg _)).trans h1
        have h3 : (pp.1 : ℝ) ≤ 32 * x ^ ((2 : ℝ) / 7 + 60 * δ) := by
          have hxsplit : x = x ^ ((5 : ℝ) / 7 - 60 * δ) * x ^ ((2 : ℝ) / 7 + 60 * δ) := by
            rw [← Real.rpow_add hxpos]; norm_num
          have hpos := Real.rpow_pos_of_pos hxpos ((5 : ℝ) / 7 - 60 * δ)
          nlinarith only [h2, hxsplit, hpos]
        refine Nat.le_floor (h3.trans ?_)
        calc (32 : ℝ) * x ^ ((2 : ℝ) / 7 + 60 * δ)
            ≤ x ^ ((1 : ℝ) / 20000) * x ^ ((2 : ℝ) / 7 + 60 * δ) :=
              mul_le_mul_of_nonneg_right h32_x.le (by positivity)
          _ = x ^ ((2 : ℝ) / 7 + 60 * δ + 1 / 20000) := by rw [← Real.rpow_add hxpos]; congr 1; ring
          _ ≤ x ^ ((2 : ℝ) / 7 + 1 / 10000) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp1_hi⟩, hp1p⟩
    have hq4_in : q₄ ∈ (Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2 * q₁ * q₂ * q₃))).filter Nat.Prime := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq4p.pos, ?_⟩, hq4p⟩
      have hP5_pos : 0 < pp.1 * pp.2 * q₁ * q₂ * q₃ :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hb.1; omega) (by have := hb.1; omega)) hq1p.pos) hq2p.pos) hq3p.pos
      exact (Nat.le_div_iff_mul_le hP5_pos).mpr (by simpa [mul_comm] using hprod_all_le)
    have hp2p := (hPairs2_sub pp hpp).2
    have hmemU4 : ⟨(pp.1, pp.2, q₁, q₂, q₃), q₄⟩ ∈ U4 :=
      Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hp1_in, Finset.mem_product.mpr ⟨hBp2 pp.2 hp2p le_rfl (hp2_le_q1.trans (hq12.trans hq23)),
        Finset.mem_product.mpr ⟨hBp2 q₁ hq1p hp2_le_q1 (hq12.trans hq23),
          Finset.mem_product.mpr ⟨hBp2 q₂ hq2p (hp2_le_q1.trans hq12) hq23, hBp2 q₃ hq3p (hp2_le_q1.trans (hq12.trans hq23)) le_rfl⟩⟩⟩⟩, hq4_in⟩
    exact Finset.mem_image.mpr ⟨⟨(pp.1, pp.2, q₁, q₂, q₃), q₄⟩, hmemU4, by dsimp only [f4]; rw [hL]⟩
  have hc4 : T4.card ≤ U4.card := by
    calc T4.card = (T4.image f4).card := (Finset.card_image_of_injOn hf4_inj).symm
      _ ≤ (U4.image (fun w => (w.1, w.2))).card := Finset.card_le_card (Finset.image_subset_iff.mpr hf4_maps)
      _ ≤ U4.card := Finset.card_image_le
  have hU4_card : (U4.card : ℝ) = ∑ p₁ ∈ B_p1, ∑ p₂ ∈ B_p2, ∑ q₁ ∈ B_p2, ∑ q₂ ∈ B_p2, ∑ q₃ ∈ B_p2,
      (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁ * q₂ * q₃))).filter Nat.Prime).card : ℝ) := by
    dsimp only [U4]
    rw [Finset.card_sigma, Nat.cast_sum]
    simp_rw [Finset.sum_product]
  have hT4_card : (∑ pp ∈ Pairs2, ((S4 pp).card : ℝ)) = (T4.card : ℝ) := by
    dsimp only [T4]; rw [Finset.card_sigma, Nat.cast_sum]
  rw [hT4_card]
  exact (by exact_mod_cast hc4 : (T4.card : ℝ) ≤ (U4.card : ℝ)).trans (hU4_card ▸ hm4_bd)

private def drop2GridTerm (x : ℝ) (i j p₁ p₂ : ℕ) : ℝ :=
  (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂))).filter (fun m => m.Prime ∧ p₂ ≤ m)).card : ℝ) +
  (if i + 3 * j ≤ 100 then
    ∑ k ∈ Finset.Ico j ((100 - i - j) / 2 + 1),
      if i + j + 2 * k ≤ 100 then
        ∑ q₁ ∈ gridPrimeBand x k, (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁))).filter (fun q₂ => q₂.Prime ∧ q₁ ≤ q₂)).card : ℝ)
      else 0
  else 0) +
  (if i + 4 * j ≤ 100 then
    ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1),
      ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1),
        if i + j + k + 2 * l ≤ 100 then
          ∑ q₁ ∈ gridPrimeBand x k, ∑ q₂ ∈ gridPrimeBand x l,
            (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁ * q₂))).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃)).card : ℝ)
        else 0
  else 0)

private lemma drop2GridTerm_nonneg (x : ℝ) (i j p₁ p₂ : ℕ) : 0 ≤ drop2GridTerm x i j p₁ p₂ := by
  unfold drop2GridTerm; positivity

private lemma grid_exp_le_of_prod4 {x : ℝ} (hxpos : (0 : ℝ) < x)
    (hA_le_100 : ∀ A : ℕ, x ^ ((A : ℝ) / 100) ≤ 32 * x → A ≤ 100)
    {a b c d : ℕ} {p1 p2 p3 p4 : ℝ}
    (h1 : x ^ ((a : ℝ) / 100) / 2 < p1) (h2 : x ^ ((b : ℝ) / 100) / 2 < p2)
    (h3 : x ^ ((c : ℝ) / 100) / 2 < p3) (h4 : x ^ ((d : ℝ) / 100) / 2 < p4)
    (hprod : p1 * p2 * p3 * p4 ≤ x) : a + b + c + d ≤ 100 := by
  refine hA_le_100 (a + b + c + d) ?_
  have hp1 : 0 ≤ p1 := le_trans (by positivity) h1.le
  have hp2 : 0 ≤ p2 := le_trans (by positivity) h2.le
  have hp3 : 0 ≤ p3 := le_trans (by positivity) h3.le
  have h5 : (x ^ ((a : ℝ) / 100) / 2) * (x ^ ((b : ℝ) / 100) / 2) *
      (x ^ ((c : ℝ) / 100) / 2) * (x ^ ((d : ℝ) / 100) / 2) ≤ x :=
    (mul_le_mul (mul_le_mul (mul_le_mul h1.le h2.le (by positivity) hp1)
      h3.le (by positivity) (mul_nonneg hp1 hp2)) h4.le (by positivity) (mul_nonneg (mul_nonneg hp1 hp2) hp3)).trans hprod
  have hc : (x ^ ((a : ℝ) / 100) / 2) * (x ^ ((b : ℝ) / 100) / 2) *
      (x ^ ((c : ℝ) / 100) / 2) * (x ^ ((d : ℝ) / 100) / 2) =
      x ^ (((a + b + c + d : ℕ) : ℝ) / 100) / 16 := by
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    congr 1
    · congr 1; push_cast; ring
    · norm_num
  rw [hc] at h5; linarith only [h5, hxpos]

private lemma grid_exp_le_of_prod5 {x : ℝ} (hxpos : (0 : ℝ) < x)
    (hA_le_100 : ∀ A : ℕ, x ^ ((A : ℝ) / 100) ≤ 32 * x → A ≤ 100)
    {a b c d e : ℕ} {p1 p2 p3 p4 p5 : ℝ}
    (h1 : x ^ ((a : ℝ) / 100) / 2 < p1) (h2 : x ^ ((b : ℝ) / 100) / 2 < p2)
    (h3 : x ^ ((c : ℝ) / 100) / 2 < p3) (h4 : x ^ ((d : ℝ) / 100) / 2 < p4)
    (h5 : x ^ ((e : ℝ) / 100) / 2 < p5)
    (hprod : p1 * p2 * p3 * p4 * p5 ≤ x) : a + b + c + d + e ≤ 100 := by
  refine hA_le_100 (a + b + c + d + e) ?_
  have hp1 : 0 ≤ p1 := le_trans (by positivity) h1.le
  have hp2 : 0 ≤ p2 := le_trans (by positivity) h2.le
  have hp3 : 0 ≤ p3 := le_trans (by positivity) h3.le
  have hp4 : 0 ≤ p4 := le_trans (by positivity) h4.le
  have h6 : (x ^ ((a : ℝ) / 100) / 2) * (x ^ ((b : ℝ) / 100) / 2) *
      (x ^ ((c : ℝ) / 100) / 2) * (x ^ ((d : ℝ) / 100) / 2) * (x ^ ((e : ℝ) / 100) / 2) ≤ x :=
    (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1.le h2.le (by positivity) hp1)
      h3.le (by positivity) (mul_nonneg hp1 hp2)) h4.le (by positivity) (mul_nonneg (mul_nonneg hp1 hp2) hp3))
      h5.le (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg hp1 hp2) hp3) hp4)).trans hprod
  have hc : (x ^ ((a : ℝ) / 100) / 2) * (x ^ ((b : ℝ) / 100) / 2) *
      (x ^ ((c : ℝ) / 100) / 2) * (x ^ ((d : ℝ) / 100) / 2) * (x ^ ((e : ℝ) / 100) / 2) =
      x ^ (((a + b + c + d + e : ℕ) : ℝ) / 100) / 32 := by
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    congr 1
    · congr 1; push_cast; ring
    · norm_num
  rw [hc] at h6; linarith only [h6, hxpos]

private lemma drop2_S123_card_le {x : ℝ} (hxpos : (0 : ℝ) < x) (hx1 : (1 : ℝ) ≤ x)
    (hIg_lo : ∀ r : ℕ, 14 ≤ r → ∀ p ∈ gridPrimeBand x r, x ^ ((r : ℝ) / 100) / 2 < (p : ℝ))
    (hA_le_100 : ∀ A : ℕ, x ^ ((A : ℝ) / 100) ≤ 32 * x → A ≤ 100)
    {i j : ℕ} (hi14 : 14 ≤ i) (hj14 : 14 ≤ j)
    {pp : ℕ × ℕ} (hp1_in : pp.1 ∈ gridPrimeBand x i) (hp2_in' : pp.2 ∈ gridPrimeBand x j)
    (hp1_pos : 1 ≤ pp.1) (hp2_pos : 1 ≤ pp.2)
    (hj_lo : ⌊x ^ ((j : ℝ) / 100)⌋₊ < pp.2) :
    (((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2))).filter
        (fun m => 2 ≤ m ∧ (∀ q ∈ m.primeFactors, pp.2 ≤ q) ∧ m.primeFactorsList.length ≤ 3)).card : ℝ) ≤
      drop2GridTerm x i j pp.1 pp.2 := by
  set I_g := gridPrimeBand x
  set S123 : ℕ × ℕ → Finset ℕ := fun pp =>
    (Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2))).filter
      (fun m => 2 ≤ m ∧ (∀ q ∈ m.primeFactors, pp.2 ≤ q) ∧ m.primeFactorsList.length ≤ 3)
  let g123 := drop2GridTerm x
  let A1 := (Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2))).filter (fun m => m.Prime ∧ pp.2 ≤ m)
  let A2 := if i + 3 * j ≤ 100 then
    (Finset.Ico j ((100 - i - j) / 2 + 1)).biUnion fun k =>
      if i + j + 2 * k ≤ 100 then
        (I_g k).biUnion fun q₁ =>
          ((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2 * q₁))).filter (fun q₂ => q₂.Prime ∧ q₁ ≤ q₂)).image (fun q₂ => q₁ * q₂)
      else ∅
    else ∅
  let A3 := if i + 4 * j ≤ 100 then
    (Finset.Ico j ((100 - i - j) / 3 + 1)).biUnion fun k =>
      (Finset.Ico k ((100 - i - j - k) / 2 + 1)).biUnion fun l =>
        if i + j + k + 2 * l ≤ 100 then
          (I_g k).biUnion fun q₁ => (I_g l).biUnion fun q₂ =>
            ((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2 * q₁ * q₂))).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃)).image (fun q₃ => q₁ * q₂ * q₃)
        else ∅
    else ∅
  have hsub123 : S123 pp ⊆ A1 ∪ (A2 ∪ A3) := by
    intro m hm
    obtain ⟨hmI, hm2, hrough, hlen3⟩ := Finset.mem_filter.mp hm
    have hcases := rough_factor_cases hm2 hrough (by omega)
    rcases hcases with h1 | ⟨q₁, q₂, hq1p, hq2p, hp2q1, hq12, rfl⟩ |
        ⟨q₁, q₂, q₃, hq1p, hq2p, hq3p, hp2q1, hq12, hq23, rfl⟩ |
        ⟨q₁, q₂, q₃, q₄, hq1p, hq2p, hq3p, hq4p, _, _, _, _, hmeq⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      have hprod_le : (pp.1 : ℝ) * (pp.2 : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) ≤ x := by
        have h1 : pp.1 * pp.2 * (q₁ * q₂) ≤ ⌊x⌋₊ :=
          (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hmI).2).trans (Nat.mul_div_le _ _)
        have h2 : ((pp.1 * pp.2 * (q₁ * q₂) : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
        push_cast at h2; linarith only [h2, Nat.floor_le hxpos.le]
      have h3j : i + 3 * j ≤ 100 := by
        have h1 := hIg_lo i hi14 pp.1 hp1_in
        have h2 := hIg_lo j hj14 pp.2 hp2_in'
        have hle1 : (pp.2 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hp2q1
        have hle2 : (pp.2 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast (hp2q1.trans hq12)
        have := grid_exp_le_of_prod4 hxpos hA_le_100 h1 h2 (h2.trans_le hle1) (h2.trans_le hle2) hprod_le
        omega
      have hq1_le_x : q₁ ≤ ⌊x ^ ((100 : ℝ) / 100)⌋₊ := by
        rw [show (100 : ℝ) / 100 = 1 by norm_num, Real.rpow_one]
        exact (Nat.le_mul_of_pos_right _ hq2p.pos).trans ((Finset.mem_Icc.mp hmI).2.trans (Nat.div_le_self _ _))
      obtain ⟨k, hk100, hk_lo, hk_hi⟩ := exists_grid_idx hx1 (lt_of_lt_of_le hj_lo hp2q1) hq1_le_x
      have hjk : j ≤ k := (Finset.mem_Ico.mp hk100).1
      have hq1_in : q₁ ∈ I_g k := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk_hi⟩, hq1p⟩
      have h2k : i + j + 2 * k ≤ 100 := by
        have h1 := hIg_lo i hi14 pp.1 hp1_in
        have h2 := hIg_lo j hj14 pp.2 hp2_in'
        have h3 := hIg_lo k (hj14.trans hjk) q₁ hq1_in
        have hle2 : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq12
        have := grid_exp_le_of_prod4 hxpos hA_le_100 h1 h2 h3 (h3.trans_le hle2) hprod_le
        omega
      dsimp only [A2]; rw [ite_eq_left h3j]
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨hjk, by omega⟩, ?_⟩
      rw [ite_eq_left h2k]
      refine Finset.mem_biUnion.mpr ⟨q₁, hq1_in, Finset.mem_image.mpr ⟨q₂, ?_, rfl⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq2p.pos, ?_⟩, hq2p, hq12⟩
      have hP3_pos : 0 < pp.1 * pp.2 * q₁ := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hq1p.pos
      refine (Nat.le_div_iff_mul_le hP3_pos).mpr ?_
      have h1 : pp.1 * pp.2 * (q₁ * q₂) ≤ ⌊x⌋₊ :=
        (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hmI).2).trans (Nat.mul_div_le _ _)
      nlinarith only [h1]
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      have hprod_le : (pp.1 : ℝ) * (pp.2 : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) ≤ x := by
        have h1 : pp.1 * pp.2 * (q₁ * q₂ * q₃) ≤ ⌊x⌋₊ :=
          (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hmI).2).trans (Nat.mul_div_le _ _)
        have h2 : ((pp.1 * pp.2 * (q₁ * q₂ * q₃) : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
        push_cast at h2; linarith only [h2, Nat.floor_le hxpos.le]
      have h4j : i + 4 * j ≤ 100 := by
        have h1 := hIg_lo i hi14 pp.1 hp1_in
        have h2 := hIg_lo j hj14 pp.2 hp2_in'
        have hle1 : (pp.2 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hp2q1
        have hle2 : (pp.2 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast (hp2q1.trans hq12)
        have hle3 : (pp.2 : ℝ) ≤ (q₃ : ℝ) := by exact_mod_cast (hp2q1.trans (hq12.trans hq23))
        have := grid_exp_le_of_prod5 hxpos hA_le_100 h1 h2 (h2.trans_le hle1) (h2.trans_le hle2) (h2.trans_le hle3) hprod_le
        omega
      have hq1_le_x : q₁ ≤ ⌊x ^ ((100 : ℝ) / 100)⌋₊ := by
        rw [show (100 : ℝ) / 100 = 1 by norm_num, Real.rpow_one]
        have hq1_div : q₁ ≤ ⌊x⌋₊ / (pp.1 * pp.2) :=
          (Nat.le_mul_of_pos_right q₁ (Nat.mul_pos hq2p.pos hq3p.pos)).trans
            (by rw [← mul_assoc]; exact (Finset.mem_Icc.mp hmI).2)
        exact hq1_div.trans (Nat.div_le_self _ _)
      obtain ⟨k, hk100, hk_lo, hk_hi⟩ := exists_grid_idx hx1 (lt_of_lt_of_le hj_lo hp2q1) hq1_le_x
      have hjk : j ≤ k := (Finset.mem_Ico.mp hk100).1
      have hq1_in : q₁ ∈ I_g k := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk_hi⟩, hq1p⟩
      have hq2_le_x : q₂ ≤ ⌊x ^ ((100 : ℝ) / 100)⌋₊ := by
        rw [show (100 : ℝ) / 100 = 1 by norm_num, Real.rpow_one]
        have hq2_le : q₂ ≤ q₁ * q₂ * q₃ :=
          (Nat.le_mul_of_pos_left q₂ hq1p.pos).trans (Nat.le_mul_of_pos_right _ hq3p.pos)
        exact hq2_le.trans ((Finset.mem_Icc.mp hmI).2.trans (Nat.div_le_self _ _))
      obtain ⟨l, hl100, hl_lo, hl_hi⟩ := exists_grid_idx hx1 (lt_of_lt_of_le hk_lo hq12) hq2_le_x
      have hkl : k ≤ l := (Finset.mem_Ico.mp hl100).1
      have hq2_in : q₂ ∈ I_g l := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hl_hi⟩, hq2p⟩
      have h3k : i + j + 3 * k ≤ 100 := by
        have h1 := hIg_lo i hi14 pp.1 hp1_in
        have h2 := hIg_lo j hj14 pp.2 hp2_in'
        have h3 := hIg_lo k (hj14.trans hjk) q₁ hq1_in
        have hle2 : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq12
        have hle3 : (q₁ : ℝ) ≤ (q₃ : ℝ) := by exact_mod_cast (hq12.trans hq23)
        have := grid_exp_le_of_prod5 hxpos hA_le_100 h1 h2 h3 (h3.trans_le hle2) (h3.trans_le hle3) hprod_le
        omega
      have h2l : i + j + k + 2 * l ≤ 100 := by
        have h1 := hIg_lo i hi14 pp.1 hp1_in
        have h2 := hIg_lo j hj14 pp.2 hp2_in'
        have h3 := hIg_lo k (hj14.trans hjk) q₁ hq1_in
        have h4 := hIg_lo l (hj14.trans (hjk.trans hkl)) q₂ hq2_in
        have hle3 : (q₂ : ℝ) ≤ (q₃ : ℝ) := by exact_mod_cast hq23
        have := grid_exp_le_of_prod5 hxpos hA_le_100 h1 h2 h3 h4 (h4.trans_le hle3) hprod_le
        omega
      dsimp only [A3]; rw [ite_eq_left h4j]
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨hjk, by omega⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_Ico.mpr ⟨hkl, by omega⟩, ?_⟩
      rw [ite_eq_left h2l]
      refine Finset.mem_biUnion.mpr ⟨q₁, hq1_in, Finset.mem_biUnion.mpr ⟨q₂, hq2_in, Finset.mem_image.mpr ⟨q₃, ?_, rfl⟩⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3p.pos, ?_⟩, hq3p, hq23⟩
      have hP4_pos : 0 < pp.1 * pp.2 * q₁ * q₂ :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hq1p.pos) hq2p.pos
      refine (Nat.le_div_iff_mul_le hP4_pos).mpr ?_
      have h1 : pp.1 * pp.2 * (q₁ * q₂ * q₃) ≤ ⌊x⌋₊ :=
        (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hmI).2).trans (Nat.mul_div_le _ _)
      nlinarith only [h1]
    · exfalso
      have hperm : [q₁, q₂, q₃, q₄].Perm m.primeFactorsList :=
        Nat.primeFactorsList_unique (by simp [hmeq, mul_assoc]) (by simp [hq1p, hq2p, hq3p, hq4p])
      have hlen4 : m.primeFactorsList.length = 4 := by rw [← hperm.length_eq]; rfl
      omega
  have hA2_le : (A2.card : ℝ) ≤ if i + 3 * j ≤ 100 then
      ∑ k ∈ Finset.Ico j ((100 - i - j) / 2 + 1),
        if i + j + 2 * k ≤ 100 then
          ∑ q₁ ∈ I_g k, (((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2 * q₁))).filter (fun q₂ => q₂.Prime ∧ q₁ ≤ q₂)).card : ℝ)
        else 0
      else 0 := by
    dsimp only [A2]; split_ifs with h3j
    · have h1 : ((Finset.Ico j ((100 - i - j) / 2 + 1)).biUnion fun k =>
          if i + j + 2 * k ≤ 100 then
            (I_g k).biUnion fun q₁ =>
              ((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2 * q₁))).filter (fun q₂ => q₂.Prime ∧ q₁ ≤ q₂)).image (fun q₂ => q₁ * q₂)
          else ∅).card ≤
        ∑ k ∈ Finset.Ico j ((100 - i - j) / 2 + 1),
          if i + j + 2 * k ≤ 100 then
            ∑ q₁ ∈ I_g k, ((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2 * q₁))).filter (fun q₂ => q₂.Prime ∧ q₁ ≤ q₂)).card
          else 0 := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
        split_ifs
        · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
        · simp
      exact_mod_cast h1
    · simp
  have hA3_le : (A3.card : ℝ) ≤ if i + 4 * j ≤ 100 then
      ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1),
        ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1),
          if i + j + k + 2 * l ≤ 100 then
            ∑ q₁ ∈ I_g k, ∑ q₂ ∈ I_g l,
              (((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2 * q₁ * q₂))).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃)).card : ℝ)
          else 0
      else 0 := by
    dsimp only [A3]; split_ifs with h4j
    · have h1 : ((Finset.Ico j ((100 - i - j) / 3 + 1)).biUnion fun k =>
          (Finset.Ico k ((100 - i - j - k) / 2 + 1)).biUnion fun l =>
            if i + j + k + 2 * l ≤ 100 then
              (I_g k).biUnion fun q₁ => (I_g l).biUnion fun q₂ =>
                ((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2 * q₁ * q₂))).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃)).image (fun q₃ => q₁ * q₂ * q₃)
            else ∅).card ≤
        ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1),
          ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1),
            if i + j + k + 2 * l ≤ 100 then
              ∑ q₁ ∈ I_g k, ∑ q₂ ∈ I_g l,
                ((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2 * q₁ * q₂))).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃)).card
            else 0 := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ =>
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ => ?_))
        split_ifs
        · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
        · simp
      exact_mod_cast h1
    · simp
  have htot : ((S123 pp).card : ℝ) ≤ (A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ) := by
    have : (S123 pp).card ≤ A1.card + A2.card + A3.card := by
      calc (S123 pp).card ≤ (A1 ∪ (A2 ∪ A3)).card := Finset.card_le_card hsub123
        _ ≤ A1.card + (A2 ∪ A3).card := Finset.card_union_le _ _
        _ ≤ A1.card + (A2.card + A3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = A1.card + A2.card + A3.card := by omega
    exact_mod_cast this
  dsimp only [g123, drop2GridTerm]; linarith only [htot, hA2_le, hA3_le]

private lemma drop2_S123_pt_le {x δ : ℝ} (hxpos : (0 : ℝ) < x) (hx1 : (1 : ℝ) ≤ x)
    (hlogx : (600000 : ℝ) ≤ Real.log x) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8)
    (h32_x : (32 : ℝ) < x ^ ((1 : ℝ) / 20000))
    (hIg_lo : ∀ r : ℕ, 14 ≤ r → ∀ p ∈ gridPrimeBand x r, x ^ ((r : ℝ) / 100) / 2 < (p : ℝ))
    (hIg_hi : ∀ r : ℕ, ∀ p ∈ gridPrimeBand x r, (p : ℝ) ≤ x ^ (((r + 1 : ℕ) : ℝ) / 100))
    (hA_le_100 : ∀ A : ℕ, x ^ ((A : ℝ) / 100) ≤ 32 * x → A ≤ 100)
    {z₀ : ℕ}
    (pp : ℕ × ℕ)
    (hpp : pp ∈ (((Finset.Icc (z₀ + 1) ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊).filter Nat.Prime) ×ˢ
        ((Finset.Icc (z₀ + 1) ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊).filter Nat.Prime)).filter (fun pp => pp.2 < pp.1 ∧
      (⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊ < pp.1 * pp.2 ∨
        (pp.1 * pp.2 ≤ ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊ ∧ ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊ < pp.1 * pp.2 * pp.2))))
    (hb : ⌊x ^ ((14 : ℝ) / 100)⌋₊ < pp.2 ∧ pp.2 < pp.1 ∧ pp.1 ≤ ⌊x ^ ((43 : ℝ) / 100)⌋₊ ∧
      x ^ ((1 : ℝ) / 7 - 12 * δ) / 2 < (pp.2 : ℝ) ∧
      x ^ ((4 : ℝ) / 7 - 6 * δ) - 1 < (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ)) :
    (((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2))).filter
        (fun m => 2 ≤ m ∧ (∀ q ∈ m.primeFactors, pp.2 ≤ q) ∧ m.primeFactorsList.length ≤ 3)).card : ℝ) ≤
      ∑ i ∈ Finset.Ico 14 43, ∑ j ∈ Finset.Ico 14 (i + 1),
        if ((7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100) ∨ (7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400)) ∧
            pp.1 ∈ gridPrimeBand x i ∧ pp.2 ∈ (gridPrimeBand x j).filter (· < pp.1) then
          drop2GridTerm x i j pp.1 pp.2
        else 0 := by
  set I_g := gridPrimeBand x
  set Y_a := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
  set Y_b := ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊
  set S123 : ℕ × ℕ → Finset ℕ := fun pp =>
    (Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2))).filter
      (fun m => 2 ≤ m ∧ (∀ q ∈ m.primeFactors, pp.2 ≤ q) ∧ m.primeFactorsList.length ≤ 3)
  let g123 := drop2GridTerm x
  have hg123_nn := drop2GridTerm_nonneg x
  by_cases hemp : (S123 pp).card = 0
  · rw [hemp, Nat.cast_zero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hg123_nn _ _ _ _; exact le_rfl
  · obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
    obtain ⟨i, hi, hi_lo, hi_hi⟩ := exists_grid_idx hx1 (lt_trans hb.1 hb.2.1) hb.2.2.1
    obtain ⟨j, hj43, hj_lo, hj_hi⟩ := exists_grid_idx hx1 hb.1 (le_trans hb.2.1.le hb.2.2.1)
    have hji : j ≤ i := by
      by_contra hlt
      have hlt' : i < j := Nat.lt_of_not_le hlt
      have h1 : ⌊x ^ (((i + 1 : ℕ) : ℝ) / 100)⌋₊ ≤ ⌊x ^ ((j : ℝ) / 100)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by
          have hR : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt'
          linarith))
      omega
    have hj : j ∈ Finset.Ico 14 (i + 1) := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj43).1, by omega⟩
    have hi14 : 14 ≤ i := (Finset.mem_Ico.mp hi).1
    have hj14 : 14 ≤ j := (Finset.mem_Ico.mp hj).1
    have hp1_in : pp.1 ∈ I_g i := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hi_hi⟩, (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpp).1).1).2⟩
    have hp2_in : pp.2 ∈ (I_g j).filter (· < pp.1) := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩,
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpp).1).2).2⟩, hb.2.1⟩
    have hp2_in' : pp.2 ∈ I_g j := (Finset.mem_filter.mp hp2_in).1
    -- Check `i + 2 * j ≤ 100` from `m₀ ∈ S123 pp`:
    have hi2j : i + 2 * j ≤ 100 := by
      obtain ⟨hm0I, hm02, hm0r, _⟩ := Finset.mem_filter.mp hm₀
      have hm0_ge : pp.2 ≤ m₀ := by
        have hne := Nat.exists_prime_and_dvd (by omega : m₀ ≠ 1)
        obtain ⟨q, hqp, hqd⟩ := hne
        exact (hm0r q (Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩)).trans (Nat.le_of_dvd (by omega) hqd)
      have hle_x : (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) ≤ x := by
        have h1 : pp.1 * pp.2 * pp.2 ≤ ⌊x⌋₊ :=
          (Nat.mul_le_mul_left _ hm0_ge).trans ((Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hm0I).2).trans (Nat.mul_div_le _ _))
        have h2 : ((pp.1 * pp.2 * pp.2 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
        push_cast at h2; exact h2.trans (Nat.floor_le hxpos.le)
      refine hA_le_100 (i + 2 * j) ?_
      have h1 := hIg_lo i hi14 pp.1 hp1_in
      have h2 := hIg_lo j hj14 pp.2 hp2_in'
      have hprod : (x ^ ((i : ℝ) / 100) / 2) * (x ^ ((j : ℝ) / 100) / 2) * (x ^ ((j : ℝ) / 100) / 2) ≤ x := by
        exact (mul_le_mul (mul_le_mul h1.le h2.le (by positivity) (by positivity)) h2.le (by positivity) (by positivity)).trans hle_x
      have hcomb : (x ^ ((i : ℝ) / 100) / 2) * (x ^ ((j : ℝ) / 100) / 2) * (x ^ ((j : ℝ) / 100) / 2) =
          x ^ (((i + 2 * j : ℕ) : ℝ) / 100) / 8 := by
        rw [div_mul_div_comm, div_mul_div_comm, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        congr 1
        · congr 1; push_cast; ring
        · norm_num
      rw [hcomb] at hprod; linarith only [hprod, hxpos]
    -- Verify the grid condition `(7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100) ∨ (7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400)`:
    have hcond_ij : (7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100) ∨ (7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400) := by
      have hcond_pp := (Finset.mem_filter.mp hpp).2.2
      have hYb_half : x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 < (Y_b : ℝ) := by
        have h2 : (2 : ℝ) ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := by
          rw [Real.rpow_def_of_pos hxpos]
          exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans
            (Real.exp_le_exp.mpr (by nlinarith))
        linarith only [Nat.lt_floor_add_one (x ^ ((4 : ℝ) / 7 - 6 * δ)), h2]
      rcases hcond_pp with h2A | ⟨h2B_le, h2B_gt⟩
      · left; refine ⟨?_, hi2j⟩
        by_contra hle; push_neg at hle
        have h57 : i + j + 2 ≤ 57 := by omega
        have hprod_le : (pp.1 : ℝ) * (pp.2 : ℝ) ≤ x ^ ((57 : ℝ) / 100) := by
          calc (pp.1 : ℝ) * (pp.2 : ℝ) ≤ x ^ (((i + 1 : ℕ) : ℝ) / 100) * x ^ (((j + 1 : ℕ) : ℝ) / 100) :=
                mul_le_mul (hIg_hi i pp.1 hp1_in) (hIg_hi j pp.2 hp2_in') (Nat.cast_nonneg _) (by positivity)
            _ = x ^ (((i + j + 2 : ℕ) : ℝ) / 100) := by rw [← Real.rpow_add hxpos]; congr 1; push_cast; ring
            _ ≤ x ^ ((57 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hx1 (by
                have hR : ((i + j + 2 : ℕ) : ℝ) ≤ 57 := by exact_mod_cast h57
                linarith)
        have hgt : x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 < x ^ ((57 : ℝ) / 100) :=
          lt_of_lt_of_le (hYb_half.trans (by exact_mod_cast h2A : (Y_b : ℝ) < (pp.1 : ℝ) * (pp.2 : ℝ))) hprod_le
        have hcontra : x ^ ((57 : ℝ) / 100) * 2 ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := by
          calc x ^ ((57 : ℝ) / 100) * 2 ≤ x ^ ((57 : ℝ) / 100) * x ^ ((1 : ℝ) / 20000) :=
                mul_le_mul_of_nonneg_left (by linarith only [h32_x]) (by positivity)
            _ = x ^ ((57 : ℝ) / 100 + 1 / 20000) := (Real.rpow_add hxpos _ _).symm
            _ ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        linarith only [hgt, hcontra]
      · right; refine ⟨?_, ?_⟩
        · by_contra hgt; push_neg at hgt
          have h43 : 43 ≤ i + j := by omega
          have hprod_ge : x ^ ((43 : ℝ) / 100) / 4 < (pp.1 : ℝ) * (pp.2 : ℝ) := by
            calc x ^ ((43 : ℝ) / 100) / 4 ≤ x ^ (((i + j : ℕ) : ℝ) / 100) / 4 :=
                  div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by
                    have hR : (43 : ℝ) ≤ ((i + j : ℕ) : ℝ) := by exact_mod_cast h43
                    linarith)) (by norm_num)
              _ = (x ^ ((i : ℝ) / 100) / 2) * (x ^ ((j : ℝ) / 100) / 2) := by
                  rw [div_mul_div_comm, ← Real.rpow_add hxpos]
                  congr 1
                  · congr 1; push_cast; ring
                  · norm_num
              _ < (pp.1 : ℝ) * (pp.2 : ℝ) := mul_lt_mul'' (hIg_lo i hi14 pp.1 hp1_in) (hIg_lo j hj14 pp.2 hp2_in') (by positivity) (by positivity)
          have hprod_le : (pp.1 : ℝ) * (pp.2 : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
            (by exact_mod_cast h2B_le : ((pp.1 * pp.2 : ℕ) : ℝ) ≤ (Y_a : ℝ)).trans (Nat.floor_le (by positivity)) |>.trans' (by push_cast; exact le_rfl)
          have hcontra : x ^ ((3 : ℝ) / 7 + 6 * δ) * 4 ≤ x ^ ((43 : ℝ) / 100) := by
            calc x ^ ((3 : ℝ) / 7 + 6 * δ) * 4 ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ ((1 : ℝ) / 20000) :=
                  mul_le_mul_of_nonneg_left (by linarith only [h32_x]) (by positivity)
              _ = x ^ ((3 : ℝ) / 7 + 6 * δ + 1 / 20000) := (Real.rpow_add hxpos _ _).symm
              _ ≤ x ^ ((43 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          linarith only [hprod_ge, hprod_le, hcontra]
        · by_contra hle; push_neg at hle
          have h57 : i + 2 * j + 3 ≤ 57 := by omega
          have hprod_le : (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) ≤ x ^ ((57 : ℝ) / 100) := by
            calc (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ)
                ≤ x ^ (((i + 1 : ℕ) : ℝ) / 100) * x ^ (((j + 1 : ℕ) : ℝ) / 100) * x ^ (((j + 1 : ℕ) : ℝ) / 100) :=
                  mul_le_mul (mul_le_mul (hIg_hi i pp.1 hp1_in) (hIg_hi j pp.2 hp2_in') (Nat.cast_nonneg _) (by positivity)) (hIg_hi j pp.2 hp2_in') (Nat.cast_nonneg _) (by positivity)
              _ = x ^ (((i + 2 * j + 3 : ℕ) : ℝ) / 100) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
              _ ≤ x ^ ((57 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hx1 (by
                  have hR : ((i + 2 * j + 3 : ℕ) : ℝ) ≤ 57 := by exact_mod_cast h57
                  linarith)
          have hgt : x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 < x ^ ((57 : ℝ) / 100) :=
            lt_of_lt_of_le (hYb_half.trans (by exact_mod_cast h2B_gt : (Y_b : ℝ) < (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ))) hprod_le
          have hcontra : x ^ ((57 : ℝ) / 100) * 2 ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := by
            calc x ^ ((57 : ℝ) / 100) * 2 ≤ x ^ ((57 : ℝ) / 100) * x ^ ((1 : ℝ) / 20000) :=
                  mul_le_mul_of_nonneg_left (by linarith only [h32_x]) (by positivity)
              _ = x ^ ((57 : ℝ) / 100 + 1 / 20000) := (Real.rpow_add hxpos _ _).symm
              _ ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          linarith only [hgt, hcontra]
    -- Now bound `(S123 pp).card ≤ g123 i j pp.1 pp.2` by splitting `S123 pp` into `length = 1, 2, 3` via `biUnion`!
    have hcard_123 : ((S123 pp).card : ℝ) ≤ g123 i j pp.1 pp.2 :=
      drop2_S123_card_le hxpos hx1 hIg_lo hA_le_100 hi14 hj14 hp1_in hp2_in'
        (Finset.mem_filter.mp hp1_in).2.pos (Finset.mem_filter.mp hp2_in').2.pos hj_lo
    -- Single term `≤` double sum over `(i, j)`:
    have hsingle_j : g123 i j pp.1 pp.2 ≤ ∑ j' ∈ Finset.Ico 14 (i + 1),
        if ((7 * (i + j' + 2) > 400 ∧ i + 2 * j' ≤ 100) ∨ (7 * (i + j') ≤ 300 ∧ 7 * (i + 2 * j' + 3) > 400)) ∧
            pp.1 ∈ I_g i ∧ pp.2 ∈ (I_g j').filter (· < pp.1) then
          g123 i j' pp.1 pp.2
        else 0 := by
      have h := Finset.single_le_sum (f := fun j' =>
        if ((7 * (i + j' + 2) > 400 ∧ i + 2 * j' ≤ 100) ∨ (7 * (i + j') ≤ 300 ∧ 7 * (i + 2 * j' + 3) > 400)) ∧
            pp.1 ∈ I_g i ∧ pp.2 ∈ (I_g j').filter (· < pp.1) then
          g123 i j' pp.1 pp.2
        else 0) (fun _ _ => by split_ifs; exact hg123_nn _ _ _ _; exact le_rfl) hj
      rwa [if_pos ⟨hcond_ij, hp1_in, hp2_in⟩] at h
    have hsingle_i : (∑ j' ∈ Finset.Ico 14 (i + 1),
        if ((7 * (i + j' + 2) > 400 ∧ i + 2 * j' ≤ 100) ∨ (7 * (i + j') ≤ 300 ∧ 7 * (i + 2 * j' + 3) > 400)) ∧
            pp.1 ∈ I_g i ∧ pp.2 ∈ (I_g j').filter (· < pp.1) then
          g123 i j' pp.1 pp.2
        else 0) ≤
        ∑ i' ∈ Finset.Ico 14 43, ∑ j' ∈ Finset.Ico 14 (i' + 1),
          if ((7 * (i' + j' + 2) > 400 ∧ i' + 2 * j' ≤ 100) ∨ (7 * (i' + j') ≤ 300 ∧ 7 * (i' + 2 * j' + 3) > 400)) ∧
              pp.1 ∈ I_g i' ∧ pp.2 ∈ (I_g j').filter (· < pp.1) then
            g123 i' j' pp.1 pp.2
          else 0 :=
      Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.Ico 14 (i' + 1),
        if ((7 * (i' + j' + 2) > 400 ∧ i' + 2 * j' ≤ 100) ∨ (7 * (i' + j') ≤ 300 ∧ 7 * (i' + 2 * j' + 3) > 400)) ∧
            pp.1 ∈ I_g i' ∧ pp.2 ∈ (I_g j').filter (· < pp.1) then
          g123 i' j' pp.1 pp.2
        else 0) (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hg123_nn _ _ _ _; exact le_rfl) hi
    exact hcard_123.trans (hsingle_j.trans hsingle_i)

/-- Upper bound on the Drop-2 sum (`S.card = 2`, Drop 2A ∪ Drop 2B):
at most `(785 / 1000) * x / Real.log x` uniformly for all `0 < δ ≤ 1e-8` and `x ≥ x₀`! -/
theorem drop2_sum_le :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x δ : ℝ, x₀ ≤ x → 0 < δ → δ ≤ 1e-8 →
      ∀ z₀ : ℕ, 2 ≤ z₀ → (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 10) →
        let Y_a := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
        let Y_b := ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊
        let P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
        let Drop2 := (P_a.powerset.filter (IsLeaf Y_a Y_b)).filter (fun S =>
          S.card = 2 ∧ (Y_b < subsetProd S ∨
            (subsetProd S ≤ Y_a ∧ ∃ h : S.Nonempty, Y_b < subsetProd S * S.min' h)))
        (∑ n ∈ Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊,
          ∑ S ∈ Drop2, if h : S.Nonempty then
            if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0
          else 0) ≤ (785 / 1000 : ℝ) * x / Real.log x := by
  obtain ⟨X_pi, hX_pi, hPI⟩ := pi_Icc_upper_logU
  obtain ⟨X_gb, hX_gb, hGB⟩ := drop2_grid_boxes_le
  obtain ⟨X_mn, hX_mn, hMN⟩ := mertens_narrow_upper
  refine ⟨max (max (max X_pi X_gb) X_mn) (Real.exp 600000), by
    have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h10 : (10000 : ℝ) ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (10000 : ℝ) ≤ (2.71 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
    exact (h10.trans (Real.exp_le_exp.mpr (by norm_num))).trans (le_max_right _ _), ?_⟩
  intro x δ hx hδ0 hδ z₀ hz2 hz_le
  dsimp only
  have hx_pi : X_pi ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx_gb : X_gb ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx_mn : X_mn ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 600000 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : (1 : ℝ) ≤ x := by linarith only [Real.add_one_le_exp (600000 : ℝ), hxe]
  have hlogx : (600000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  set Y_a := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
  set Y_b := ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊
  set P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
  set Drop2 := (P_a.powerset.filter (IsLeaf Y_a Y_b)).filter (fun S =>
    S.card = 2 ∧ (Y_b < subsetProd S ∨ (subsetProd S ≤ Y_a ∧ ∃ h : S.Nonempty, Y_b < subsetProd S * S.min' h)))
  -- Swap `n` inside `S`: for each `S = {p₁, p₂}` (`p₂ < p₁`), count `m = n / (p₁ p₂) ≤ ⌊x / (p₁ p₂)⌋₊` with `P⁻(m) ≥ p₂`!
  -- Biject `Drop2` into ordered pairs `(p₁, p₂)` in `Pairs2`:
  set Pairs2 := (P_a ×ˢ P_a).filter (fun pp => pp.2 < pp.1 ∧
    (Y_b < pp.1 * pp.2 ∨ (pp.1 * pp.2 ≤ Y_a ∧ Y_b < pp.1 * pp.2 * pp.2)))
  have hswap := drop2_swap_pairs x Y_a Y_b z₀
  dsimp only at hswap
  -- Step 2: Every `(p₁, p₂) ∈ Pairs2` satisfies `⌊x^{14/100}⌋₊ < p₂ < p₁ ≤ ⌊x^{43/100}⌋₊`, and every `m` with `roughInd (p₂ - 1) m = 1`
  -- has EITHER `m = 1`, OR `m` has `1, 2, 3` prime factors (covered by `drop2GridNatSum`), OR `m` has `4` prime factors (tiny)!
  have hpp_bounds : ∀ pp ∈ Pairs2,
      ⌊x ^ ((14 : ℝ) / 100)⌋₊ < pp.2 ∧ pp.2 < pp.1 ∧ pp.1 ≤ ⌊x ^ ((43 : ℝ) / 100)⌋₊ ∧
      x ^ ((1 : ℝ) / 7 - 12 * δ) / 2 < (pp.2 : ℝ) ∧
      x ^ ((4 : ℝ) / 7 - 6 * δ) - 1 < (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) := by
    intro pp hpp
    obtain ⟨hppP, hlt, hcond⟩ := Finset.mem_filter.mp hpp
    obtain ⟨hp1m, hp2m⟩ := Finset.mem_product.mp hppP
    have hp1_le_Ya : pp.1 ≤ Y_a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1m).1).2
    have hYa_le : Y_a ≤ ⌊x ^ ((43 : ℝ) / 100)⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have hp1_le43 : pp.1 ≤ ⌊x ^ ((43 : ℝ) / 100)⌋₊ := hp1_le_Ya.trans hYa_le
    have hp1_R : (pp.1 : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
      (by exact_mod_cast hp1_le_Ya : (pp.1 : ℝ) ≤ (Y_a : ℝ)).trans (Nat.floor_le (by positivity))
    have hp2_pos : 1 ≤ pp.2 := (Finset.mem_filter.mp hp2m).2.pos
    have hYb_lt_p1p22 : Y_b < pp.1 * pp.2 * pp.2 := by
      rcases hcond with hgt | ⟨_, hgt⟩
      · exact lt_of_lt_of_le hgt (Nat.le_mul_of_pos_right _ hp2_pos)
      · exact hgt
    have hp1p22_gt : x ^ ((4 : ℝ) / 7 - 6 * δ) - 1 < (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) := by
      have h1 : (Y_b : ℝ) + 1 ≤ ((pp.1 * pp.2 * pp.2 : ℕ) : ℝ) := by exact_mod_cast hYb_lt_p1p22
      push_cast at h1; linarith only [h1, Nat.lt_floor_add_one (x ^ ((4 : ℝ) / 7 - 6 * δ))]
    have hp2_gt_exp : x ^ ((1 : ℝ) / 7 - 12 * δ) / 2 < (pp.2 : ℝ) := by
      have hYb_half : x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 < (Y_b : ℝ) := by
        have h1 := Nat.lt_floor_add_one (x ^ ((4 : ℝ) / 7 - 6 * δ))
        have h2 : (2 : ℝ) ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := by
          rw [Real.rpow_def_of_pos hxpos]
          exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans
            (Real.exp_le_exp.mpr (by nlinarith))
        linarith only [h1, h2]
      rcases hcond with hgt | ⟨hle, hgt⟩
      · have hp1p2 : (Y_b : ℝ) < (pp.1 : ℝ) * (pp.2 : ℝ) := by exact_mod_cast hgt
        have h1 : x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 < x ^ ((3 : ℝ) / 7 + 6 * δ) * (pp.2 : ℝ) := by
          calc x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 < (pp.1 : ℝ) * (pp.2 : ℝ) := lt_trans hYb_half hp1p2
            _ ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) * (pp.2 : ℝ) := mul_le_mul_of_nonneg_right hp1_R (Nat.cast_nonneg _)
        have h2 : x ^ ((4 : ℝ) / 7 - 6 * δ) = x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ ((1 : ℝ) / 7 - 12 * δ) := by
          rw [← Real.rpow_add hxpos]; congr 1; ring
        rw [h2] at h1
        have hpos : (0 : ℝ) < x ^ ((3 : ℝ) / 7 + 6 * δ) := by positivity
        nlinarith only [h1, hpos]
      · have hp1p2_le : (pp.1 : ℝ) * (pp.2 : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
          (by exact_mod_cast hle : ((pp.1 * pp.2 : ℕ) : ℝ) ≤ (Y_a : ℝ)).trans (Nat.floor_le (by positivity)) |>.trans' (by push_cast; exact le_rfl)
        have h1 : x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 < x ^ ((3 : ℝ) / 7 + 6 * δ) * (pp.2 : ℝ) := by
          have hgtR : (Y_b : ℝ) < (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) := by exact_mod_cast hgt
          calc x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 < (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) := lt_trans hYb_half hgtR
            _ ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) * (pp.2 : ℝ) := mul_le_mul_of_nonneg_right hp1p2_le (Nat.cast_nonneg _)
        have h2 : x ^ ((4 : ℝ) / 7 - 6 * δ) = x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ ((1 : ℝ) / 7 - 12 * δ) := by
          rw [← Real.rpow_add hxpos]; congr 1; ring
        rw [h2] at h1
        have hpos : (0 : ℝ) < x ^ ((3 : ℝ) / 7 + 6 * δ) := by positivity
        nlinarith only [h1, hpos]
    have hp2_gt14 : ⌊x ^ ((14 : ℝ) / 100)⌋₊ < pp.2 := by
      have hgap : x ^ ((14 : ℝ) / 100) ≤ x ^ ((1 : ℝ) / 7 - 12 * δ) / 2 := by
        rw [le_div_iff₀ (by norm_num), Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hxpos]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        calc Real.exp (Real.log x * ((14 : ℝ) / 100)) * 2
            ≤ Real.exp (Real.log x * ((14 : ℝ) / 100)) * Real.exp 1 := mul_le_mul_of_nonneg_left h2e (Real.exp_pos _).le
          _ = Real.exp (Real.log x * ((14 : ℝ) / 100) + 1) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (Real.log x * ((1 : ℝ) / 7 - 12 * δ)) := Real.exp_le_exp.mpr (by nlinarith)
      have hltR : (⌊x ^ ((14 : ℝ) / 100)⌋₊ : ℝ) < (pp.2 : ℝ) :=
        lt_of_le_of_lt ((Nat.floor_le (by positivity)).trans hgap) hp2_gt_exp
      exact_mod_cast hltR
    exact ⟨hp2_gt14, hlt, hp1_le43, hp2_gt_exp, hp1p22_gt⟩
  -- For any `(p₁, p₂) ∈ Pairs2` and `m ∈ Icc 1 (⌊x⌋₊ / (p₁ * p₂))` with `roughInd (p₂ - 1) m = 1`, `m.primeFactorsList.length ≤ 4`!
  have hlen_le4 : ∀ pp ∈ Pairs2, ∀ m ∈ Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2)),
      (∀ q ∈ m.primeFactors, pp.2 ≤ q) → m.primeFactorsList.length ≤ 4 := by
    intro pp hpp m hm hrough
    by_contra hge5; push_neg at hge5
    have hb := hpp_bounds pp hpp
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hpow := pow_primeFactorsList_length_le hm1 hrough
    have hp2_pos : 1 ≤ pp.2 := by have := hb.1; omega
    have hpow5 : pp.2 ^ 5 ≤ m := (Nat.pow_le_pow_right hp2_pos hge5).trans hpow
    have hprod_le : pp.1 * pp.2 * pp.2 ^ 5 ≤ ⌊x⌋₊ := by
      calc pp.1 * pp.2 * pp.2 ^ 5 ≤ pp.1 * pp.2 * m := Nat.mul_le_mul_left _ hpow5
        _ ≤ pp.1 * pp.2 * (⌊x⌋₊ / (pp.1 * pp.2)) := Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hm).2
        _ ≤ ⌊x⌋₊ := Nat.mul_div_le _ _
    have hR_le : (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) ^ 4 ≤ x := by
      have h1 : ((pp.1 * pp.2 * pp.2 ^ 5 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hprod_le
      have h2 := h1.trans (Nat.floor_le hxpos.le)
      push_cast at h2; linarith only [h2]
    have hYb_half : x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 ≤ (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) := by
      have h2 : (2 : ℝ) ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := by
        rw [Real.rpow_def_of_pos hxpos]
        exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans
          (Real.exp_le_exp.mpr (by nlinarith))
      linarith only [hb.2.2.2.2, h2]
    have hp2_4 : (x ^ ((1 : ℝ) / 7 - 12 * δ) / 2) ^ 4 ≤ (pp.2 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hb.2.2.2.1.le 4
    have hR_gt : x < (pp.1 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) * (pp.2 : ℝ) ^ 4 := by
      have h1 : x < (x ^ ((4 : ℝ) / 7 - 6 * δ) / 2) * (x ^ ((1 : ℝ) / 7 - 12 * δ) / 2) ^ 4 := by
        have heq : (x ^ ((4 : ℝ) / 7 - 6 * δ) / 2) * (x ^ ((1 : ℝ) / 7 - 12 * δ) / 2) ^ 4 =
            x ^ ((8 : ℝ) / 7 - 54 * δ) / 32 := by
          rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
          push_cast; rw [div_mul_div_comm, ← Real.rpow_add hxpos]; norm_num; ring_nf
        rw [heq, lt_div_iff₀ (by norm_num)]
        have h32 : (32 : ℝ) < Real.exp 10 := by
          have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          calc (32 : ℝ) < (2.71 : ℝ) ^ 10 := by norm_num
            _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
        calc x * 32 < x * Real.exp 10 := mul_lt_mul_of_pos_left h32 hxpos
          _ = Real.exp (Real.log x + 10) := by rw [Real.exp_add, Real.exp_log hxpos]
          _ ≤ Real.exp (Real.log x * ((8 : ℝ) / 7 - 54 * δ)) := Real.exp_le_exp.mpr (by nlinarith)
          _ = x ^ ((8 : ℝ) / 7 - 54 * δ) := (Real.rpow_def_of_pos hxpos _).symm
      exact lt_of_lt_of_le h1 (mul_le_mul hYb_half hp2_4 (by positivity) (by positivity))
    linarith only [hR_le, hR_gt]
  -- Split `∑ pp ∈ Pairs2, ∑ m, roughInd (pp.2 - 1) m` into `m = 1` + `1/2/3-prime` (grid-bounded!) + `4-prime` (tiny)!
  -- Define grid intervals `I_r := (Icc (⌊x^{r/100}⌋₊ + 1) ⌊x^{(r+1)/100}⌋₊).filter Nat.Prime`
  set I_g := gridPrimeBand x
  -- Helper: `π(U) ≤ (1007 / 1000) * (100 / d_int) * (U / log x)` whenever `U ≥ x^{d_int / 100} / 2` and `14 ≤ d_int`!
  have hpi_d : ∀ (U d_int : ℕ), 14 ≤ d_int → d_int ≤ 100 → U ≤ ⌊x⌋₊ →
      x ^ ((d_int : ℝ) / 100) / 2 ≤ (U : ℝ) →
      (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) ≤
        (1007 / 1000 : ℝ) * (100 / (d_int : ℝ)) * ((U : ℝ) / Real.log x) := by
    intro U d_int hd14 hd100 hUhi hUlo
    have hU10 : ⌊x ^ ((1 : ℝ) / 10)⌋₊ ≤ U := by
      have h1 : x ^ ((1 : ℝ) / 10) ≤ x ^ ((d_int : ℝ) / 100) / 2 := by
        rw [le_div_iff₀ (by norm_num), Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hxpos]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have hdR : (14 : ℝ) ≤ (d_int : ℝ) := by exact_mod_cast hd14
        calc Real.exp (Real.log x * ((1 : ℝ) / 10)) * 2
            ≤ Real.exp (Real.log x * ((1 : ℝ) / 10)) * Real.exp 1 := mul_le_mul_of_nonneg_left h2e (Real.exp_pos _).le
          _ = Real.exp (Real.log x * ((1 : ℝ) / 10) + 1) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (Real.log x * ((d_int : ℝ) / 100)) := Real.exp_le_exp.mpr (by nlinarith)
      have h2 : (⌊x ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ≤ (U : ℝ) := (Nat.floor_le (by positivity)).trans (h1.trans hUlo)
      exact_mod_cast h2
    have hpi1 := hPI x hx_pi U hU10 hUhi
    have hUpos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le (by positivity) hUlo
    have hdpos : (0 : ℝ) < (d_int : ℝ) := by exact_mod_cast (show 0 < d_int by omega)
    have hlogU_ge : ((d_int : ℝ) / 100) * Real.log x * (999 / 1000 : ℝ) ≤ Real.log (U : ℝ) := by
      have h1 : Real.log (x ^ ((d_int : ℝ) / 100) / 2) ≤ Real.log (U : ℝ) := Real.log_le_log (by positivity) hUlo
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos] at h1
      have hdR : (14 : ℝ) ≤ (d_int : ℝ) := by exact_mod_cast hd14
      have h2 : (2800 : ℝ) ≤ ((d_int : ℝ) / 100) * Real.log x := by nlinarith only [hdR, hlogx]
      linarith only [h1, h2, Real.log_two_lt_d9]
    calc (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ)
        ≤ (1005 / 1000 : ℝ) * (U : ℝ) / Real.log (U : ℝ) := hpi1
      _ ≤ (1005 / 1000 : ℝ) * (U : ℝ) / (((d_int : ℝ) / 100) * Real.log x * (999 / 1000 : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogU_ge
      _ = ((1005 / 999 : ℝ) * (100 / (d_int : ℝ))) * ((U : ℝ) / Real.log x) := by
          field_simp [hdpos.ne', (by linarith : Real.log x ≠ 0)]
      _ ≤ (1007 / 1000 : ℝ) * (100 / (d_int : ℝ)) * ((U : ℝ) / Real.log x) := by
          have h1 : (1005 / 999 : ℝ) ≤ 1007 / 1000 := by norm_num
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 100 / (d_int : ℝ)))
            (by positivity : 0 ≤ (U : ℝ) / Real.log x)
          linarith only [h2]
  -- Bound the 3 parts of `∑ pp ∈ Pairs2, ∑ m, roughInd (pp.2 - 1) m`:
  -- Part A (`m = 1`): `≤ Pairs2.card ≤ (x^{43/100})^2 = x^{86/100} ≤ (1 / 1000) * x / log x`!
  have hm1_bd : (Pairs2.card : ℝ) ≤ (1 / 1000 : ℝ) * x / Real.log x := by
    have hsub : Pairs2 ⊆ Finset.Icc 1 ⌊x ^ ((43 : ℝ) / 100)⌋₊ ×ˢ Finset.Icc 1 ⌊x ^ ((43 : ℝ) / 100)⌋₊ := by
      intro pp hpp; have hb := hpp_bounds pp hpp
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb.2.2.1⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hc : (Pairs2.card : ℝ) ≤ x ^ ((86 : ℝ) / 100) := by
      calc (Pairs2.card : ℝ) ≤ ((Finset.Icc 1 ⌊x ^ ((43 : ℝ) / 100)⌋₊ ×ˢ Finset.Icc 1 ⌊x ^ ((43 : ℝ) / 100)⌋₊).card : ℝ) :=
            by exact_mod_cast Finset.card_le_card hsub
        _ = (⌊x ^ ((43 : ℝ) / 100)⌋₊ : ℝ) * (⌊x ^ ((43 : ℝ) / 100)⌋₊ : ℝ) := by
            rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
        _ ≤ x ^ ((43 : ℝ) / 100) * x ^ ((43 : ℝ) / 100) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
        _ = x ^ ((86 : ℝ) / 100) := by rw [← Real.rpow_add hxpos]; norm_num
    refine hc.trans ?_
    rw [le_div_iff₀ (by linarith)]
    have h1 : 1000 * Real.log x ≤ x ^ ((14 : ℝ) / 100) := by
      rw [Real.rpow_def_of_pos hxpos]
      have hlog2 : (1000 : ℝ) * Real.log x ≤ Real.exp (Real.log x * ((14 : ℝ) / 100)) := by
        have hlin : (1000 : ℝ) * Real.log x ≤ (Real.log x * ((14 : ℝ) / 100)) ^ 2 / 2 := by nlinarith only [hlogx]
        have hexp2 : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t := fun t ht => by
          have := Real.sum_le_exp_of_nonneg ht 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        exact hlin.trans (hexp2 _ (by positivity))
      exact hlog2
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hxpos ((86 : ℝ) / 100)).le
    have hcomb : x ^ ((86 : ℝ) / 100) * x ^ ((14 : ℝ) / 100) = x := by
      rw [← Real.rpow_add hxpos]; norm_num
    linarith only [hmul, hcomb]
  -- Part B (`4-prime m`): for every `pp ∈ Pairs2` and `m = q₁ q₂ q₃ q₄` with `pp.2 ≤ q₁ ≤ q₂ ≤ q₃ ≤ q₄`,
  -- we have `pp.1 ∈ (x^{2/7 - 1/10000}, x^{2/7 + 1/10000}]`, `pp.2, q₁, q₂, q₃ ∈ (x^{1/7 - 1/10000}, x^{1/7 + 1/10000}]`,
  -- and `q₄ ≤ ⌊x / (pp.1 pp.2 q₁ q₂ q₃)⌋₊`! By `hMN`, total sum is `≤ (1 / 1000) * x / log x`!
  have hm4_bd := drop2_m4_box_le hxpos hx1 hlogx (hMN x hx_mn) hpi_d
  dsimp only at hm4_bd
  -- Part C (`1/2/3-prime m` over the `D = 100` grid): bounded by `(drop2GridNatSum / 10^6) * x / log x ≤ 0.780 * x / log x`!
  -- Every `(p₁, p₂) ∈ Pairs2` falls in a box `(I_g i, I_g j)` (`14 ≤ j ≤ i < 43`) with `in2A ∨ in2B`!
  have hgrid_bd := hGB x hx_gb
  dsimp only at hgrid_bd
  -- Step 3: Split `∑ pp ∈ Pairs2, ∑ m, roughInd (pp.2 - 1) m` into `m = 1`, `1/2/3-prime`, and `4-prime`!
  have h32_x : (32 : ℝ) < x ^ ((1 : ℝ) / 20000) := by
    rw [Real.rpow_def_of_pos hxpos]
    have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h5 : (32 : ℝ) < Real.exp 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (32 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
    exact h5.trans_le (Real.exp_le_exp.mpr (by linarith only [hlogx]))
  have hIg_lo : ∀ r : ℕ, 14 ≤ r → ∀ p ∈ I_g r, x ^ ((r : ℝ) / 100) / 2 < (p : ℝ) := by
    intro r hr p hp
    have h1 : (⌊x ^ ((r : ℝ) / 100)⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have h2 : (2 : ℝ) ≤ x ^ ((r : ℝ) / 100) := by
      rw [Real.rpow_def_of_pos hxpos]
      have hrR : (14 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans
        (Real.exp_le_exp.mpr (by nlinarith))
    linarith only [h1, h2, Nat.lt_floor_add_one (x ^ ((r : ℝ) / 100))]
  have hIg_hi : ∀ r : ℕ, ∀ p ∈ I_g r, (p : ℝ) ≤ x ^ (((r + 1 : ℕ) : ℝ) / 100) := fun r p hp =>
    (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le (by positivity))
  have hA_le_100 : ∀ A : ℕ, x ^ ((A : ℝ) / 100) ≤ 32 * x → A ≤ 100 := by
    intro A hA
    by_contra hgt; push_neg at hgt
    have h101 : (101 : ℝ) / 100 ≤ (A : ℝ) / 100 := by
      have : (101 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hgt
      linarith only [this]
    have hbig : 32 * x < x ^ ((A : ℝ) / 100) := by
      have h32_100 : (32 : ℝ) < x ^ ((1 : ℝ) / 100) :=
        h32_x.trans_le (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
      calc 32 * x < x ^ ((1 : ℝ) / 100) * x := mul_lt_mul_of_pos_right h32_100 hxpos
        _ = x ^ ((101 : ℝ) / 100) := by rw [← Real.rpow_add_one hxpos.ne']; congr 1; norm_num
        _ ≤ x ^ ((A : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hx1 h101
    linarith only [hA, hbig]
  let S123 : ℕ × ℕ → Finset ℕ := fun pp =>
    (Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2))).filter
      (fun m => 2 ≤ m ∧ (∀ q ∈ m.primeFactors, pp.2 ≤ q) ∧ m.primeFactorsList.length ≤ 3)
  let S4 : ℕ × ℕ → Finset ℕ := fun pp =>
    (Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2))).filter
      (fun m => 2 ≤ m ∧ (∀ q ∈ m.primeFactors, pp.2 ≤ q) ∧ m.primeFactorsList.length = 4)
  have hsplit_pp : ∀ pp ∈ Pairs2,
      (∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2)), roughInd (pp.2 - 1) m) ≤
        1 + ((S123 pp).card : ℝ) + ((S4 pp).card : ℝ) := by
    intro pp hpp
    have hp2_ge2 : 2 ≤ pp.2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpp).1).2).2.two_le
    have hrough_eq : (∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2)), roughInd (pp.2 - 1) m) =
        (((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2))).filter (fun m => ∀ q ∈ m.primeFactors, pp.2 ≤ q)).card : ℝ) := by
      have hite : ∀ m, roughInd (pp.2 - 1) m = if (∀ q ∈ m.primeFactors, pp.2 ≤ q) then (1 : ℝ) else 0 := fun m => by
        unfold roughInd; refine if_congr ?_ rfl rfl
        exact ⟨fun h q hq => by have := h q hq; omega, fun h q hq => by have := h q hq; omega⟩
      simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hrough_eq]
    have hsub : (Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2))).filter (fun m => ∀ q ∈ m.primeFactors, pp.2 ≤ q) ⊆
        ({1} : Finset ℕ) ∪ (S123 pp ∪ S4 pp) := by
      intro m hm
      obtain ⟨hmI, hrough⟩ := Finset.mem_filter.mp hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
      by_cases hm_eq : m = 1
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hm_eq)
      · have hle4 := hlen_le4 pp hpp m hmI hrough
        refine Finset.mem_union_right _ ?_
        by_cases hle3 : m.primeFactorsList.length ≤ 3
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, by omega, hrough, hle3⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmI, by omega, hrough, by omega⟩)
    have hc : ((Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2))).filter (fun m => ∀ q ∈ m.primeFactors, pp.2 ≤ q)).card ≤
        1 + (S123 pp).card + (S4 pp).card := by
      calc _ ≤ (({1} : Finset ℕ) ∪ (S123 pp ∪ S4 pp)).card := Finset.card_le_card hsub
        _ ≤ ({1} : Finset ℕ).card + (S123 pp ∪ S4 pp).card := Finset.card_union_le _ _
        _ ≤ 1 + ((S123 pp).card + (S4 pp).card) := by
            rw [Finset.card_singleton]; exact Nat.add_le_add_left (Finset.card_union_le _ _) 1
        _ = 1 + (S123 pp).card + (S4 pp).card := by omega
    exact_mod_cast hc
  -- Bound `∑ pp ∈ Pairs2, ((S4 pp).card : ℝ) ≤ (1 / 1000) * x / log x` via `hm4_bd`:
  have hS4_sum : (∑ pp ∈ Pairs2, ((S4 pp).card : ℝ)) ≤ (1 / 1000 : ℝ) * x / Real.log x :=
    drop2_S4_sum_le hxpos hx1 hlogx hδ0 hδ h32_x Pairs2
      (fun pp hpp => ⟨(Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpp).1).1).2,
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpp).1).2).2⟩)
      hpp_bounds hm4_bd
  let g123 := drop2GridTerm x
  have hg123_nn := drop2GridTerm_nonneg x
  have hS123_pt : ∀ pp ∈ Pairs2,
      ((S123 pp).card : ℝ) ≤ ∑ i ∈ Finset.Ico 14 43, ∑ j ∈ Finset.Ico 14 (i + 1),
        if ((7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100) ∨ (7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400)) ∧
            pp.1 ∈ I_g i ∧ pp.2 ∈ (I_g j).filter (· < pp.1) then
          g123 i j pp.1 pp.2
        else 0 := fun pp hpp =>
    drop2_S123_pt_le hxpos hx1 hlogx hδ0 hδ h32_x hIg_lo hIg_hi hA_le_100 pp hpp (hpp_bounds pp hpp)
  have hS123_sum : (∑ pp ∈ Pairs2, ((S123 pp).card : ℝ)) ≤ (780 / 1000 : ℝ) * x / Real.log x := by
    calc ∑ pp ∈ Pairs2, ((S123 pp).card : ℝ)
        ≤ ∑ pp ∈ Pairs2, ∑ i ∈ Finset.Ico 14 43, ∑ j ∈ Finset.Ico 14 (i + 1),
            if ((7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100) ∨ (7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400)) ∧
                pp.1 ∈ I_g i ∧ pp.2 ∈ (I_g j).filter (· < pp.1) then
              g123 i j pp.1 pp.2
            else 0 := Finset.sum_le_sum hS123_pt
      _ = ∑ i ∈ Finset.Ico 14 43, ∑ j ∈ Finset.Ico 14 (i + 1),
            ∑ pp ∈ Pairs2,
              if ((7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100) ∨ (7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400)) ∧
                  pp.1 ∈ I_g i ∧ pp.2 ∈ (I_g j).filter (· < pp.1) then
                g123 i j pp.1 pp.2
              else 0 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.Ico 14 43, ∑ j ∈ Finset.Ico 14 (i + 1),
            if (7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100) ∨ (7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400) then
              ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), g123 i j p₁ p₂
            else 0 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            by_cases hc : (7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100) ∨ (7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400)
            · rw [ite_eq_left hc]
              have hrew : (∑ pp ∈ Pairs2,
                    if ((7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100) ∨ (7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400)) ∧
                        pp.1 ∈ I_g i ∧ pp.2 ∈ (I_g j).filter (· < pp.1) then g123 i j pp.1 pp.2 else 0) =
                  ∑ pp ∈ Pairs2.filter (fun pp => pp.1 ∈ I_g i ∧ pp.2 ∈ (I_g j).filter (· < pp.1)), g123 i j pp.1 pp.2 := by
                rw [Finset.sum_filter (s := Pairs2)]; refine Finset.sum_congr rfl fun pp _ => by simp [hc]
              have hsubP : Pairs2.filter (fun pp => pp.1 ∈ I_g i ∧ pp.2 ∈ (I_g j).filter (· < pp.1)) ⊆
                  (I_g i ×ˢ I_g j).filter (fun pp => pp.2 < pp.1) := by
                intro pp hpp
                obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hpp).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, (Finset.mem_filter.mp h2).1⟩, (Finset.mem_filter.mp h2).2⟩
              rw [hrew]
              calc _ ≤ ∑ pp ∈ (I_g i ×ˢ I_g j).filter (fun pp => pp.2 < pp.1), g123 i j pp.1 pp.2 :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsubP fun _ _ _ => hg123_nn _ _ _ _
                _ = ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), g123 i j p₁ p₂ := by
                    rw [Finset.sum_filter, Finset.sum_product]
                    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
            · simp [hc]
      _ ≤ ((drop2GridNatSum : ℝ) / 1000000) * (x / Real.log x) := hgrid_bd
      _ ≤ ((780000 : ℝ) / 1000000) * (x / Real.log x) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast drop2GridNatSum_le) (by norm_num)) (by positivity)
      _ = (780 / 1000 : ℝ) * x / Real.log x := by ring
  -- Combine all three bounds!
  calc (∑ n ∈ Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊,
        ∑ S ∈ Drop2, if h : S.Nonempty then
          if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0
        else 0)
      ≤ ∑ pp ∈ Pairs2, ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / (pp.1 * pp.2)), roughInd (pp.2 - 1) m := hswap
    _ ≤ ∑ pp ∈ Pairs2, (1 + ((S123 pp).card : ℝ) + ((S4 pp).card : ℝ)) := Finset.sum_le_sum hsplit_pp
    _ = (Pairs2.card : ℝ) + (∑ pp ∈ Pairs2, ((S123 pp).card : ℝ)) + (∑ pp ∈ Pairs2, ((S4 pp).card : ℝ)) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (1 / 1000 : ℝ) * x / Real.log x + (780 / 1000 : ℝ) * x / Real.log x + (1 / 1000 : ℝ) * x / Real.log x := by
          linarith only [hm1_bd, hS123_sum, hS4_sum]
    _ ≤ (785 / 1000 : ℝ) * x / Real.log x := by
          have : 0 ≤ x / Real.log x := by positivity
          have h1 : (782 / 1000 : ℝ) * (x / Real.log x) ≤ (785 / 1000 : ℝ) * (x / Real.log x) :=
            mul_le_mul_of_nonneg_right (by norm_num) this
          linarith only [h1, (show (1 / 1000 : ℝ) * x / Real.log x + (780 / 1000 : ℝ) * x / Real.log x +
            (1 / 1000 : ℝ) * x / Real.log x = (782 / 1000 : ℝ) * (x / Real.log x) by ring),
            (show (785 / 1000 : ℝ) * x / Real.log x = (785 / 1000 : ℝ) * (x / Real.log x) by ring)]

end
end MaynardPascadi.Part1Harman
