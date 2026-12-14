import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.ExceptionalFamily
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.G3Switch
namespace KcShift95.Switch
open Finset Polynomial Classical KcSec10.Cells
noncomputable section
lemma G3sum_eq_trig (H : ℕ) (Nr : ℝ) (k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y : ℕ) (X : ℝ)
    (b d l : ℕ) (ξ ρ : ℝ) :
    Exceptional.G3sum H Nr k lam T Y X b d l ξ ρ = trig (Born.Nb H Nr k lam T Y b) (fun a => l * d * a)
      (fun a => (KcThm114.varpi H k lam a : ℂ) * eC ((l : ℝ) * (T a).1 * ξ / X)) ρ := by
  unfold Exceptional.G3sum trig
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Int.cast_natCast]

/-- The triples `(b, l, j)` of the test (G3). -/
noncomputable def G3triples (H k : ℕ) (lam : ℕ → ℝ) (Y D : ℕ) (d₁ γ₀ : ℝ) (c : ℕ) :
    Finset (ℕ × ℕ × ℕ) :=
  G3divs H k lam Y D c ×ˢ Finset.Icc 1 ⌊Real.log (H : ℝ) ^ (2 * K0of d₁)⌋₊ ×ˢ
    Finset.range (⌊8 / deltaX H d₁ γ₀⌋₊ + 1)

lemma G3_iff_triples (H : ℕ) (Nr : ℝ) (k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y D : ℕ) (d₁ γ₀ X : ℝ)
    (c : ℕ) (hL : 1 ≤ Real.log (H : ℝ)) (ρ : ℝ) :
    Born.G3 H Nr k lam T Y D d₁ γ₀ X c ρ ↔ ∀ t ∈ G3triples H k lam Y D d₁ γ₀ c,
      ¬ (Real.log (H : ℝ) ^ (-(2 * K0of d₁)) <
        ‖Exceptional.G3sum H Nr k lam T Y X t.1 (c / t.1) t.2.1 (xiG H d₁ γ₀ t.2.2) ρ‖) := by
  have hA : 0 ≤ Real.log (H : ℝ) ^ (2 * K0of d₁) := Real.rpow_nonneg (by linarith) _
  have hδ : 0 < deltaX H d₁ γ₀ := Real.rpow_pos_of_pos (by linarith) _
  have hB : 0 ≤ 8 / deltaX H d₁ γ₀ := by positivity
  constructor
  · intro h t ht
    simp only [G3triples, G3divs, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_range] at ht
    obtain ⟨⟨hb, hbc, hD1, hD2⟩, ⟨hl1, hl2⟩, hj⟩ := ht
    rw [not_lt]
    exact h t.1 hb hbc hD1 hD2 t.2.1 hl1 ((Nat.le_floor_iff hA).mp hl2) t.2.2
      ((Nat.le_floor_iff hB).mp (Nat.lt_succ_iff.mp hj))
  · intro h b hb hbc hD1 hD2 l hl1 hl2 j hj
    have := h (b, l, j) (by
      simp only [G3triples, G3divs, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_range]
      exact ⟨⟨hb, hbc, hD1, hD2⟩, ⟨hl1, Nat.le_floor hl2⟩, Nat.lt_succ_of_le (Nat.le_floor hj)⟩)
    exact not_lt.mp this

/-- **Lemma 10.16, second assertion.**  There is a finite set `Z ⊂ [0,1)` with
`#Z ≤ #(triples) · 2 ⌊L^(2K₀)⌋ (2D) (4Y)` such that, for a label `c`, the truth value of (G3) at
`ρ` changes only when `ρ` crosses a point of `Z + ℤ`. -/
theorem lemma1016_switch (H : ℕ) (Nr : ℝ) (k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y D : ℕ) (d₁ γ₀ X : ℝ)
    (c : ℕ) (hL : 1 ≤ Real.log (H : ℝ)) :
    ∃ Z : Finset ℝ,
      Z.card ≤ (G3triples H k lam Y D d₁ γ₀ c).card *
        (2 * (⌊Real.log (H : ℝ) ^ (2 * K0of d₁)⌋₊ * (2 * D) * (4 * Y))) ∧
      (∀ z ∈ Z, 0 ≤ z ∧ z < 1) ∧
      ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + m ∧ z + m ≤ ρ')) →
        (Born.G3 H Nr k lam T Y D d₁ γ₀ X c ρ ↔ Born.G3 H Nr k lam T Y D d₁ γ₀ X c ρ') := by
  set I := G3triples H k lam Y D d₁ γ₀ c
  set ε := Real.log (H : ℝ) ^ (-(2 * K0of d₁))
  have hε : 0 ≤ ε := Real.rpow_nonneg (by linarith) _
  set F := ⌊Real.log (H : ℝ) ^ (2 * K0of d₁)⌋₊
  have hex : ∀ t ∈ I, ∃ Z : Finset ℝ, Z.card ≤ 2 * (F * (2 * D) * (4 * Y)) ∧
      (∀ z ∈ Z, 0 ≤ z ∧ z < 1) ∧
      ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + m ∧ z + m ≤ ρ')) →
        (ε < ‖Exceptional.G3sum H Nr k lam T Y X t.1 (c / t.1) t.2.1 (xiG H d₁ γ₀ t.2.2) ρ‖ ↔
          ε < ‖Exceptional.G3sum H Nr k lam T Y X t.1 (c / t.1) t.2.1 (xiG H d₁ γ₀ t.2.2) ρ'‖) := by
    intro t ht
    simp only [I, G3triples, G3divs, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_range] at ht
    obtain ⟨⟨_, _, _, hD2⟩, ⟨_, hl2⟩, _⟩ := ht
    have hn : ∀ a ∈ Born.Nb H Nr k lam T Y t.1, t.2.1 * (c / t.1) * a ≤ F * (2 * D) * (4 * Y) := by
      intro a ha
      have haY : a ≤ 4 * Y := by
        simp only [Born.Nb, KcThm26.AY, Finset.mem_filter, Finset.mem_Icc] at ha
        exact ha.1.1.2
      exact Nat.mul_le_mul (Nat.mul_le_mul hl2 hD2.le) haY
    obtain ⟨Z, hZc, hZ01, hZ⟩ := trig_switch (Born.Nb H Nr k lam T Y t.1)
      (fun a => t.2.1 * (c / t.1) * a)
      (fun a => (KcThm114.varpi H k lam a : ℂ) *
        eC ((t.2.1 : ℝ) * (T a).1 * xiG H d₁ γ₀ t.2.2 / X)) ε hε _ hn
    refine ⟨Z, hZc, hZ01, fun ρ ρ' h1 h2 => ?_⟩
    rw [G3sum_eq_trig, G3sum_eq_trig]
    exact hZ ρ ρ' h1 h2
  choose! Zf hZf using hex
  refine ⟨I.biUnion Zf, ?_, ?_, ?_⟩
  · calc (I.biUnion Zf).card ≤ ∑ t ∈ I, (Zf t).card := Finset.card_biUnion_le
      _ ≤ ∑ t ∈ I, 2 * (F * (2 * D) * (4 * Y)) := Finset.sum_le_sum fun t ht => (hZf t ht).1
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  · intro z hz
    obtain ⟨t, ht, hzt⟩ := Finset.mem_biUnion.mp hz
    exact (hZf t ht).2.1 z hzt
  · intro ρ ρ' h1 h2
    rw [G3_iff_triples _ Nr _ _ _ _ _ _ _ _ _ hL, G3_iff_triples _ Nr _ _ _ _ _ _ _ _ _ hL]
    refine forall₂_congr fun t ht => not_congr ?_
    exact (hZf t ht).2.2 ρ ρ' h1 fun z hz m => h2 z (Finset.mem_biUnion.mpr ⟨t, ht, hz⟩) m

end
end KcShift95.Switch
