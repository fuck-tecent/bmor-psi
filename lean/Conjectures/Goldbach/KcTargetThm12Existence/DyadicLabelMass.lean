import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorRedProd

open scoped BigOperators Classical
open Finset

namespace KcThm26.MinRed

open KcThm26

/-- The labels with `D Y / 2 ≤ c ≤ 8 D Y`, written without division in ℕ. -/
noncomputable def labelWindow (C_all : Finset ℕ) (Y D : ℕ) : Finset ℕ :=
  C_all.filter (fun c => D * Y ≤ 2 * c ∧ c ≤ 8 * D * Y)

/-- The weighted label mass in one dyadic scale in (10.5). -/
noncomputable def dyadicLabelMass (κ : ℝ) (C_all : Finset ℕ) (Y D : ℕ) : ℝ :=
  κ * ∑ c ∈ labelWindow C_all Y D, (1 : ℝ) / (c : ℝ)

/-- A global cap above the top of this window can be dropped in the
finite label set used at a single scale. -/
theorem labelWindow_eq_local {cap Y D : ℕ} (F : ℕ → Prop) [DecidablePred F]
    (hcap : 8 * D * Y ≤ cap) :
    labelWindow ((Icc 1 cap).filter F) Y D =
      (Icc 1 (8 * D * Y)).filter (fun c => F c ∧ D * Y ≤ 2 * c) := by
  ext c
  simp only [labelWindow, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hlo, _⟩, hFc⟩, hlow, hhigh⟩
    exact ⟨⟨hlo, hhigh⟩, hFc, hlow⟩
  · rintro ⟨⟨hlo, hhigh⟩, hFc, hlow⟩
    exact ⟨⟨⟨hlo, hhigh.trans hcap⟩, hFc⟩, hlow, hhigh⟩

theorem dyadicLabelMass_nonneg (C_all : Finset ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (Y D : ℕ) :
    0 ≤ dyadicLabelMass κ C_all Y D := by
  unfold dyadicLabelMass
  positivity

theorem dyadicLabelMass_le_total (C_all : Finset ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (Y D : ℕ) :
    dyadicLabelMass κ C_all Y D ≤ κ * ∑ c ∈ C_all, (1 : ℝ) / (c : ℝ) := by
  unfold dyadicLabelMass labelWindow
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)) hκ

/-- A fixed label meets at most five dyadic scales in the window above. -/
theorem card_dyadic_label_ranges (Rset : Finset ℕ) {Y : ℕ} (hY : 0 < Y) (c : ℕ) :
    (Rset.filter (fun r => 2 ^ r * Y ≤ 2 * c ∧ c ≤ 8 * 2 ^ r * Y)).card ≤ 5 := by
  let scales := Rset.filter (fun r => 2 ^ r * Y ≤ 2 * c ∧ c ≤ 8 * 2 ^ r * Y)
  obtain hempty | hnonempty := scales.eq_empty_or_nonempty
  · change scales.card ≤ 5
    simp [hempty]
  let m := scales.min' hnonempty
  have hm := (mem_filter.mp (scales.min'_mem hnonempty)).2
  have hsub : scales ⊆ Icc m (m + 4) := by
    intro r hr
    refine mem_Icc.mpr ⟨scales.min'_le r hr, ?_⟩
    have hr' := (mem_filter.mp hr).2.1
    have hpow : 2 ^ r * Y ≤ 2 ^ (m + 4) * Y := by
      calc
        _ ≤ 2 * c := hr'
        _ ≤ 2 * (8 * 2 ^ m * Y) := Nat.mul_le_mul_left _ hm.2
        _ = _ := by rw [pow_add]; ring
    exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
      ((mul_le_mul_iff_right₀ hY).mp (by simpa only [mul_comm] using hpow))
  calc
    _ ≤ (Icc m (m + 4)).card := card_le_card hsub
    _ = 5 := by rw [Nat.card_Icc]; omega

/-- The sum of the dyadic masses is at most five times the normalized total
reciprocal mass of the label universe. -/
theorem sum_dyadicLabelMass_le (Rset C_all : Finset ℕ) (κ : ℝ) {Y : ℕ}
    (hY : 0 < Y) (hκ : 0 ≤ κ) :
    (∑ r ∈ Rset, dyadicLabelMass κ C_all Y (2 ^ r)) ≤
      5 * (κ * ∑ c ∈ C_all, (1 : ℝ) / (c : ℝ)) := by
  classical
  let ok (r c : ℕ) : Prop := 2 ^ r * Y ≤ 2 * c ∧ c ≤ 8 * 2 ^ r * Y
  let cost (c : ℕ) := (1 : ℝ) / (c : ℝ)
  have hcol (c : ℕ) :
      (∑ r ∈ Rset, if ok r c then cost c else 0) ≤ 5 * cost c := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_dyadic_label_ranges Rset hY c)
      (by positivity)
  calc
    _ = κ * ∑ r ∈ Rset, ∑ c ∈ C_all, if ok r c then cost c else 0 := by
      simp only [dyadicLabelMass, labelWindow, sum_filter, mul_sum, ok, cost]
    _ = κ * ∑ c ∈ C_all, ∑ r ∈ Rset, if ok r c then cost c else 0 := by rw [sum_comm]
    _ ≤ κ * ∑ c ∈ C_all, 5 * cost c :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hcol c) hκ
    _ = _ := by rw [← mul_sum]; unfold cost; ring

/-- The normalized sum of dyadic masses in (10.5). -/
theorem sum_dyadicLabelMass_le_six (Rset C_all : Finset ℕ) (κ : ℝ) {Y : ℕ}
    (hY : 0 < Y) (hκ : 0 ≤ κ) (hAll : κ * ∑ c ∈ C_all, (1 : ℝ) / (c : ℝ) ≤ 1) :
    (∑ r ∈ Rset, dyadicLabelMass κ C_all Y (2 ^ r)) ≤ 6 := by
  have h := sum_dyadicLabelMass_le Rset C_all κ hY hκ
  linarith only [h, hAll]

/-- The normalized dyadic sum bound with the proof assistant mark-product labels of PairA. -/
theorem sum_normalized_prodCard_dyadicLabelMass {H k m cap Y : ℕ} {lam : ℕ → ℝ}
    (Rset : Finset ℕ) (hY : 0 < Y) (hV : 0 < Vmass H k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j)) :
    let C_all := (Icc 1 cap).filter (fun c =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (markSet H k lam i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p)
    let κ := ((m.factorial : ℝ) ^ k) / (Vmass H k lam ^ m)
    (∑ r ∈ Rset, dyadicLabelMass κ C_all Y (2 ^ r)) ≤ 6 := by
  intro C_all κ
  have hpow : 0 < Vmass H k lam ^ m := pow_pos hV _
  apply sum_dyadicLabelMass_le_six Rset C_all κ hY
  · exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hpow.le
  · dsimp only [κ, C_all]
    rw [div_mul_eq_mul_div, div_le_one hpow]
    exact prodCard_sum_inv_le (m := m) (M := cap) hdisj


end KcThm26.MinRed
