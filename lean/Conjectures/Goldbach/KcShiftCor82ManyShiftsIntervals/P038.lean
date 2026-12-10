import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem51.
Source SHA256 92e87bb3c467e2daef8c32fbe78562e943db0c79ec96c863a9219cac08de131d; Git blob be0d79b2c82429ff6628f4a7692e83c288d97239.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Lemma 5.1 (neighbours) of the fixed-shift paper, relative coordinates

(i) With `τ_i = w_{i,1} + r w_{i,2}` one has
`w_{i,1} w_{i+1,2} - w_{i,2} w_{i+1,1} = τ_i w_{i+1,2} - w_{i,2} τ_{i+1}`, so the quantity
`w_{i,2} / τ_i` moves by at most `10 H * 256` per step; it vanishes at `w_0 = (1, 0)`, hence
`|w_{i,2}| ≤ 16 * 2560 * i * H ≤ 2^16 * i * H`.  The bound on `w_{i,1}` is immediate from
`τ_i ∈ [1/16, 16]` and `0 ≤ r < 1`.
(ii) For fixed `w₂` the map `w ↦ ⌊τ(w)⌋ ∈ [0, 16]` is injective, so the count is at most
`17 (2^18 R H + 1) ≤ 2^23 R H`.
-/

namespace KcShiftTII
namespace C2L51

lemma chain_bound (H : ℕ) (r : ℝ) (hH : 1 ≤ H) (j : ℕ) (w : ℕ → ℤ × ℤ) (hw0 : w 0 = (1, 0))
    (hτ : ∀ i, i ≤ j → 1 / 16 ≤ (w i).1 + r * (w i).2 ∧ (w i).1 + r * (w i).2 ≤ (16 : ℝ))
    (hdet : ∀ i, i < j → |(w i).1 * (w (i + 1)).2 - (w i).2 * (w (i + 1)).1| < 10 * (H : ℤ)) :
    ∀ i, i ≤ j → |((w i).2 : ℝ) / (((w i).1 : ℝ) + r * (w i).2)| ≤ 2560 * (H : ℝ) * i := by
  intro i
  induction i with
  | zero => intro _; simp [hw0]
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    obtain ⟨h1, h2⟩ := hτ i (by omega)
    obtain ⟨h1', h2'⟩ := hτ (i + 1) hi
    set a1 : ℝ := ((w i).1 : ℝ)
    set a2 : ℝ := ((w i).2 : ℝ)
    set b1 : ℝ := ((w (i + 1)).1 : ℝ)
    set b2 : ℝ := ((w (i + 1)).2 : ℝ)
    have hd := hdet i (by omega)
    have hdR : |a1 * b2 - a2 * b1| ≤ 10 * (H : ℝ) := by
      have : |(w i).1 * (w (i + 1)).2 - (w i).2 * (w (i + 1)).1| ≤ 10 * (H : ℤ) := hd.le
      have h' : ((|(w i).1 * (w (i + 1)).2 - (w i).2 * (w (i + 1)).1| : ℤ) : ℝ) ≤
          ((10 * (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      simpa [a1, a2, b1, b2] using h'
    have hτpos : 0 < a1 + r * a2 := by linarith
    have hτpos' : 0 < b1 + r * b2 := by linarith
    have hdiff : b2 / (b1 + r * b2) - a2 / (a1 + r * a2) =
        (a1 * b2 - a2 * b1) / ((a1 + r * a2) * (b1 + r * b2)) := by
      rw [div_sub_div _ _ hτpos'.ne' hτpos.ne']
      congr 1 <;> ring
    have hprod : 1 / 256 ≤ (a1 + r * a2) * (b1 + r * b2) := by nlinarith
    have hppos : 0 < (a1 + r * a2) * (b1 + r * b2) := by positivity
    have hstep : |(a1 * b2 - a2 * b1) / ((a1 + r * a2) * (b1 + r * b2))| ≤ 2560 * (H : ℝ) := by
      rw [abs_div, abs_of_pos hppos, div_le_iff₀ hppos]
      nlinarith [abs_nonneg (a1 * b2 - a2 * b1)]
    have htri : |b2 / (b1 + r * b2)| ≤
        |a2 / (a1 + r * a2)| + |b2 / (b1 + r * b2) - a2 / (a1 + r * a2)| := by
      have := abs_add_le (a2 / (a1 + r * a2)) (b2 / (b1 + r * b2) - a2 / (a1 + r * a2))
      simpa using this
    rw [hdiff] at htri
    push_cast
    linarith

end C2L51

open C2L51 in
theorem lem51 : Lem51Stmt := by
  refine ⟨?_, ?_⟩
  · intro H r hH hr0 hr1 j w hw0 hτ hdet i hi
    have hb := chain_bound H r hH j w hw0 hτ hdet i hi
    obtain ⟨h1, h2⟩ := hτ i hi
    set a1 : ℝ := ((w i).1 : ℝ)
    set a2 : ℝ := ((w i).2 : ℝ)
    have hτpos : 0 < a1 + r * a2 := by linarith
    have hA2 : |a2| ≤ 2560 * (H : ℝ) * i * 16 := by
      have : a2 = a2 / (a1 + r * a2) * (a1 + r * a2) := (div_mul_cancel₀ a2 hτpos.ne').symm
      rw [this, abs_mul, abs_of_pos hτpos]
      have hi0 : (0 : ℝ) ≤ 2560 * (H : ℝ) * i := by positivity
      calc |a2 / (a1 + r * a2)| * (a1 + r * a2) ≤ (2560 * (H : ℝ) * i) * 16 := by
            gcongr
        _ = _ := by ring
    have hA2' : |a2| ≤ 2 ^ 16 * (i : ℝ) * (H : ℝ) := by
      have : (0 : ℝ) ≤ (H : ℝ) * i := by positivity
      nlinarith
    refine ⟨?_, ?_⟩
    · have : ((|(w i).2| : ℤ) : ℝ) ≤ ((2 ^ 16 * (i : ℤ) * (H : ℤ) : ℤ) : ℝ) := by
        push_cast
        have h := hA2'
        norm_num at h ⊢
        exact h
      exact_mod_cast this
    · have hr : |r * a2| ≤ |a2| := by
        rw [abs_mul, abs_of_nonneg hr0]
        exact mul_le_of_le_one_left (abs_nonneg _) hr1.le
      have habs : |a1| ≤ 16 + |a2| := by
        rw [abs_le]
        constructor
        · have := neg_abs_le (r * a2); have := le_abs_self (r * a2); linarith
        · have := neg_abs_le (r * a2); linarith
      have : ((|(w i).1| : ℤ) : ℝ) ≤ ((16 + |(w i).2| : ℤ) : ℝ) := by
        push_cast; simpa [a1, a2] using habs
      exact_mod_cast this
  · intro H R r hH hR hr0 hr1
    set M1 : ℤ := 2 ^ 18 * (R : ℤ) * (H : ℤ)
    set M2 : ℤ := 2 ^ 17 * (R : ℤ) * (H : ℤ)
    set S := ((Finset.Icc (-M1) M1 ×ˢ Finset.Icc (-M2) M2).filter
          (fun w : ℤ × ℤ => (1 : ℝ) / 16 ≤ ((w.1 : ℤ) : ℝ) + r * ((w.2 : ℤ) : ℝ) ∧
            ((w.1 : ℤ) : ℝ) + r * ((w.2 : ℤ) : ℝ) ≤ 16)) with hS
    have hcard : S.card ≤ (Finset.Icc (-M2) M2 ×ˢ Finset.Icc (0 : ℤ) 16).card := by
      refine Finset.card_le_card_of_injOn
        (fun w => (w.2, ⌊((w.1 : ℤ) : ℝ) + r * ((w.2 : ℤ) : ℝ)⌋)) ?_ ?_
      · intro w hw
        rw [hS, Finset.coe_filter] at hw
        obtain ⟨hmem, hlo, hhi⟩ := hw
        rw [Finset.mem_product] at hmem
        simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
        refine ⟨(Finset.mem_Icc.mp hmem.2), ?_, ?_⟩
        · exact Int.floor_nonneg.mpr (by linarith)
        · have := Int.floor_le_floor hhi
          simpa using this
      · intro w _ w' _ he
        simp only [Prod.mk.injEq] at he
        obtain ⟨h2, hf⟩ := he
        have e1 : ⌊((w.1 : ℤ) : ℝ) + r * ((w.2 : ℤ) : ℝ)⌋ = w.1 + ⌊r * ((w.2 : ℤ) : ℝ)⌋ :=
          Int.floor_intCast_add _ _
        have e2 : ⌊((w'.1 : ℤ) : ℝ) + r * ((w'.2 : ℤ) : ℝ)⌋ = w'.1 + ⌊r * ((w'.2 : ℤ) : ℝ)⌋ :=
          Int.floor_intCast_add _ _
        rw [e1, e2, h2] at hf
        exact Prod.ext (by omega) h2
    have hR1 : (1 : ℝ) ≤ (R : ℝ) * (H : ℝ) := by
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      nlinarith
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hcard
    have hM2 : 0 ≤ M2 := by positivity
    have e1 : ((M2 + 1 - -M2).toNat : ℝ) = 2 * (M2 : ℝ) + 1 := by
      rw [show M2 + 1 - -M2 = 2 * M2 + 1 by ring]
      have : (0 : ℤ) ≤ 2 * M2 + 1 := by omega
      rw [show (((2 * M2 + 1).toNat : ℕ) : ℝ) = (((2 * M2 + 1).toNat : ℤ) : ℝ) by rfl,
        Int.toNat_of_nonneg this]
      push_cast; ring
    have e2 : ((16 + 1 - 0 : ℤ).toNat : ℝ) = 17 := by norm_num
    have hc : (S.card : ℝ) ≤ (2 * (M2 : ℝ) + 1) * 17 := by
      have : (S.card : ℝ) ≤ (((M2 + 1 - -M2).toNat * (16 + 1 - 0 : ℤ).toNat : ℕ) : ℝ) := by
        exact_mod_cast hcard
      rw [Nat.cast_mul, e1, e2] at this
      exact this
    have hM2r : (M2 : ℝ) = 2 ^ 17 * (R : ℝ) * (H : ℝ) := by simp only [M2]; push_cast; ring
    rw [hM2r] at hc
    nlinarith

end KcShiftTII
end SourcePart001

