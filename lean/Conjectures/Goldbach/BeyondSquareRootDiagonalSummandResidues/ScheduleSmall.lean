import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleDefs

namespace GBDiag.Schedule
open Finset
open scoped Classical BigOperators
noncomputable section

theorem short_prob {j B Z Y : ℕ} (hB : 1 ≤ B) (hY : B^3 ≤ Y) :
    (𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y, if ∃ i ∈ band B,
      B^4 * ((i:ℤ) * (if j = 3 then h else 1) + g).natAbs < Y
      then (1 : ℝ) else 0) ≤ 2 / (B:ℝ)^2 := by
  have hradZ : (rad Z).Nonempty := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hcardY : (rad Y).card = 2 * Y + 1 := by
    rw [rad, Int.card_Icc]
    omega
  have hcardB : (band B).card = B := by
    rw [band, Nat.card_Ico]
    omega
  have hB4_pos : 0 < B^4 := Nat.pow_pos hB
  refine expect_le hradZ fun h _ => ?_
  let s : ℤ := if j = 3 then h else 1
  change (𝔼 g ∈ rad Y, if ∃ i ∈ band B,
    B^4 * ((i:ℤ) * s + g).natAbs < Y then (1 : ℝ) else 0) ≤ 2 / (B:ℝ)^2
  rw [expect_eq_sum_div_card, hcardY]
  let K := Y / B^4
  have hunion (g : ℤ) :
      (if ∃ i ∈ band B, B^4 * ((i:ℤ) * s + g).natAbs < Y
        then (1 : ℝ) else 0) ≤
      ∑ i ∈ band B, if B^4 * ((i:ℤ) * s + g).natAbs < Y
        then (1 : ℝ) else 0 := by
    have hnn : ∀ i ∈ band B, (0 : ℝ) ≤
        if B^4 * ((i:ℤ) * s + g).natAbs < Y then 1 else 0 := by
      intro _ _
      split <;> norm_num
    split
    case isTrue hex =>
      obtain ⟨i, hi, hlt⟩ := hex
      refine le_trans ?_ (single_le_sum hnn hi)
      simp only [hlt, ite_true]
      exact le_rfl
    case isFalse =>
      exact sum_nonneg hnn
  have hsingle (i : ℕ) :
      (∑ g ∈ rad Y, if B^4 * ((i:ℤ) * s + g).natAbs < Y
        then (1 : ℝ) else 0) ≤ ((2 * K + 1 : ℕ) : ℝ) := by
    let c : ℤ := (i:ℤ) * s
    rw [sum_boole]
    norm_cast
    have hsub : (rad Y).filter (fun g => B^4 * (c + g).natAbs < Y) ⊆
        Icc (-(K : ℤ) - c) ((K : ℤ) - c) := by
      intro g hg
      have hlt : B^4 * (c + g).natAbs < Y := (mem_filter.mp hg).2
      have hle : (c + g).natAbs ≤ K :=
        (Nat.le_div_iff_mul_le hB4_pos).mpr (by linarith)
      rw [mem_Icc]
      omega
    have hIcc : (Icc (-(K : ℤ) - c) ((K : ℤ) - c)).card = 2 * K + 1 := by
      rw [Int.card_Icc]
      omega
    exact (card_le_card hsub).trans hIcc.le
  have hsum :
      (∑ g ∈ rad Y, if ∃ i ∈ band B,
        B^4 * ((i:ℤ) * s + g).natAbs < Y then (1 : ℝ) else 0) ≤
      (B : ℝ) * ((2 * K + 1 : ℕ) : ℝ) := by
    calc
      (∑ g ∈ rad Y, if ∃ i ∈ band B,
          B^4 * ((i:ℤ) * s + g).natAbs < Y then (1 : ℝ) else 0)
        ≤ ∑ g ∈ rad Y, ∑ i ∈ band B,
          if B^4 * ((i:ℤ) * s + g).natAbs < Y then (1 : ℝ) else 0 :=
        sum_le_sum fun g _ => hunion g
      _ = ∑ i ∈ band B, ∑ g ∈ rad Y,
          if B^4 * ((i:ℤ) * s + g).natAbs < Y then (1 : ℝ) else 0 :=
        sum_comm
      _ ≤ ∑ _i ∈ band B, ((2 * K + 1 : ℕ) : ℝ) :=
        sum_le_sum fun i _ => hsingle i
      _ = (B : ℝ) * ((2 * K + 1 : ℕ) : ℝ) := by
        rw [sum_const, hcardB, nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hB34 : B^3 ≤ B^4 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hB
  have hKB : K * B^3 ≤ Y :=
    (Nat.mul_le_mul_left K hB34).trans (Nat.div_mul_le_self Y (B^4))
  have hnat : (2 * K + 1) * B^3 ≤ 2 * (2 * Y + 1) := by
    have h1 : (2 * K + 1) * B^3 = 2 * (K * B^3) + B^3 := by ring
    omega
  have hreal : (((2 * K + 1) * B^3 : ℕ) : ℝ) ≤ ((2 * (2 * Y + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal ⊢
  linarith

end
end GBDiag.Schedule
