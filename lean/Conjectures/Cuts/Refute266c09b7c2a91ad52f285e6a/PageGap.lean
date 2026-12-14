import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SignedArcs

theorem arbitrarily_large_empty_exception_window
    {E : Type*} (level : E → ℕ) (bad : E → ℝ → Prop) {c : ℝ}
    (hc : 0 < c) (hpos : ∀ e δ, bad e δ → 0 < δ)
    (hunique : ∀ K : ℝ, 2 ≤ K → ∀ e f u v,
       (level e : ℝ) ≤ K → (level f : ℝ) ≤ K →
       u ≤ c / Real.log (K+2) → v ≤ c / Real.log (K+2) →
       bad e u → bad f v → u = v) (K₀ : ℝ) :
    ∃ K : ℝ, 2 ≤ K ∧ K₀ ≤ K ∧
      ∀ e δ, (level e : ℝ) ≤ K → δ ≤ c/Real.log (K+2) → ¬ bad e δ := by
  let L := max 2 K₀
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL0 : 0 ≤ L := by linarith
  have hLlog : 0 < Real.log (L+2) := Real.log_pos (by linarith)
  by_cases he : ∃ e δ, (level e : ℝ) ≤ L ∧ δ ≤ c / Real.log (L+2) ∧ bad e δ
  · obtain ⟨e,δ,heL,hδ,he⟩ := he
    have hd := hpos e δ he
    let R := Real.exp (c/δ) - 2
    have hLR : L ≤ R := by
      have hh := (le_div_iff₀ hLlog).1 hδ
      have h' : Real.log (L+2) ≤ c/δ :=
        (le_div_iff₀ hd).2 (by simpa only [mul_comm] using hh)
      have hb := (Real.log_le_iff_le_exp (by linarith : 0 < L+2)).1 h'
      dsimp [R]
      linarith only [hb]
    have hR0 : 0 ≤ R := hL0.trans hLR
    have hRlog : Real.log (R+2) = c/δ := by
      dsimp [R]
      rw [sub_add_cancel, Real.log_exp]
    have hRδ : c / Real.log (R+2) = δ := by
      rw [hRlog, div_div_cancel₀ hc.ne']
    let K := (R + (⌊R⌋₊ : ℝ) + 1)/2
    have hRK : R < K := by
      have h := Nat.lt_floor_add_one R
      dsimp [K]
      linarith only [h]
    have hKlt : K < (⌊R⌋₊ : ℝ) + 1 := by
      have h := Nat.lt_floor_add_one R
      dsimp [K]
      linarith only [h]
    refine ⟨K, hL2.trans (hLR.trans hRK.le), (le_max_right _ _).trans (hLR.trans hRK.le), ?_⟩
    intro f γ hfK hg hf
    have hfR : (level f : ℝ) ≤ R := by
      have h := hfK.trans_lt hKlt
      have hf' : level f < ⌊R⌋₊ + 1 := by exact_mod_cast h
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hf')).trans (Nat.floor_le hR0)
    have hlogR : 0 < Real.log (R+2) := Real.log_pos (by linarith)
    have hlogK : Real.log (R+2) < Real.log (K+2) :=
      Real.log_lt_log (by linarith) (by linarith)
    have hstrict : c / Real.log (K+2) < δ := by
      rw [← hRδ]
      exact div_lt_div_of_pos_left hc hlogR hlogK
    have hy := hg.trans_lt hstrict
    have hγ : γ ≤ c / Real.log (R+2) := by simpa only [hRδ] using hy.le
    have hh := hunique R (hL2.trans hLR) e f δ γ (heL.trans hLR) hfR
      (by simp only [hRδ, le_refl]) hγ he hf
    exact (ne_of_gt hy) hh
  · refine ⟨L,hL2,le_max_right _ _,?_⟩
    exact fun e δ h₁ h₂ h₃ => he ⟨e,δ,h₁,h₂,h₃⟩

end SignedArcs
