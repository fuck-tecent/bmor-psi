import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.OverlapStrip
import Conjectures.Goldbach.KcTargetThm12Existence.SliceCongruences

open ChowlaRUON ChowlaRMC Classical

noncomputable section

namespace KCSevenOverlap

theorem distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  unfold distInt
  apply le_antisymm
  · have h := round_le (-x) (-(round x))
    rw [Int.cast_neg] at h
    simpa only [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring,
      abs_neg] using h
  · have h := round_le x (-(round (-x)))
    rw [Int.cast_neg] at h
    simpa only [show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring,
      abs_neg] using h

theorem common_modular_line {g p : ℕ} [Fact p.Prime] (hg : ¬p ∣ g)
    (w : Point) (hw : Int.gcd w.1 w.2 = 1) (S : Finset Point)
    (hS : ∀ z ∈ S, Int.gcd z.1 z.2 = 1 ∧ (g : ℤ) ∣ det w z)
    (hline : ∀ z ∈ S, ∀ z' ∈ S, line p z = line p z') :
    ∃ γ₁ γ₂ : ZMod p, (γ₁ ≠ 0 ∨ γ₂ ≠ 0) ∧ ∀ z ∈ S,
      γ₁ * (coord w z : ZMod p) + γ₂ * (frameHeight w z g : ZMod p) = 0 := by
  obtain hEmpty | ⟨d, hd⟩ := S.eq_empty_or_nonempty
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hEmpty]⟩
  let a₁ : ZMod p := w.1
  let a₂ : ZMod p := w.2
  let b₁ : ZMod p := -(g : ZMod p) * ((wstar w).1 : ZMod p)
  let b₂ : ZMod p := -(g : ZMod p) * ((wstar w).2 : ZMod p)
  have hmat : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) (COORDS_det_wstar w hw)
    push_cast at h
    have hG : (g : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr hg
    have he : a₁ * b₂ - a₂ * b₁ = -(g : ZMod p) := by
      dsimp [a₁, a₂, b₁, b₂]
      linear_combination -(g : ZMod p) * h
    rw [he]
    exact neg_ne_zero.mpr hG
  have hD : (d.1 : ZMod p) ≠ 0 ∨ (d.2 : ZMod p) ≠ 0 := by
    by_cases h : (d.1 : ZMod p) = 0
    · exact Or.inr (primitive_reduction (hS d hd).1 h)
    · exact Or.inl h
  obtain ⟨γ₁, γ₂, hne, hγ⟩ := KcChangedInterval.exists_line_form
    a₁ a₂ b₁ b₂ (d.1 : ZMod p) (d.2 : ZMod p) hmat hD
  refine ⟨γ₁, γ₂, hne, fun z hz => hγ _ _ ?_⟩
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd (det d z) p).mpr
    ((line_eq_iff (hS d hd).1 (hS z hz).1).mp (hline d hd z hz))
  obtain ⟨hz1, hz2⟩ := COORDS_decomp w z (COORDS_det_wstar w hw)
  change z.1 = coord w z * w.1 + det w z * (wstar w).1 at hz1
  change z.2 = coord w z * w.2 + det w z * (wstar w).2 at hz2
  rw [frameHeight_det (hS z hz).2] at hz1 hz2
  have hz1' := congrArg (Int.cast : ℤ → ZMod p) hz1
  have hz2' := congrArg (Int.cast : ℤ → ZMod p) hz2
  simp only [det, Int.cast_sub, Int.cast_mul] at ht
  push_cast at hz1' hz2'
  rw [hz1', hz2'] at ht
  dsimp only [a₁, a₂, b₁, b₂]
  linear_combination ht

end KCSevenOverlap

namespace KcThm26.CM.MomentParams

variable (P : MomentParams)

/-- The stronger state restriction used by the improved moment bound. -/
def strongGood (w : P.states) : Prop :=
  ∀ b ∈ P.divisors w.val.2, ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ (49 / 100 : ℝ)⌋₊,
    (P.Y : ℝ) ^ (-51 / 100 : ℝ) <
      distInt ((l : ℝ) * ((w.val.2 / b : ℕ) : ℝ) * rrel P.r w.val.1)

theorem strongGood_frame {w : P.states} (h : P.strongGood w)
    {b d : ℕ} (hb : b ∈ P.divisors w.val.2) (hd : w.val.2 / b = d)
    (q : ℤ) (hq : 1 ≤ q) (hqY : (q : ℝ) ≤ (P.Y : ℝ) ^ (49 / 100 : ℝ)) :
    (P.Y : ℝ) ^ (-51 / 100 : ℝ) <
      distInt ((q : ℝ) * (-(d : ℝ) * rrel P.r w.val.1)) := by
  have hq0 : 0 ≤ q := by omega
  have hc : (q.toNat : ℝ) = (q : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hq0
  have hn : q.toNat ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ (49 / 100 : ℝ)⌋₊ :=
    Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor (hc.symm ▸ hqY)⟩
  have he := h b hb q.toNat hn
  rw [hc, hd] at he
  rw [show (q : ℝ) * (-(d : ℝ) * rrel P.r w.val.1) =
    -((q : ℝ) * (d : ℝ) * rrel P.r w.val.1) by ring, KCSevenOverlap.distInt_neg]
  exact he

end KcThm26.CM.MomentParams
