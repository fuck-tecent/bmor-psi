import Conjectures.Goldbach.Anon12Artin.Fixed
import Conjectures.Goldbach.Anon12Artin.Window

namespace Conjectures.Goldbach.Anon12Artin_aux

open Finset Filter

lemma tail_step (b : ℤ) (X : ℕ) {low high : ℝ} (hl : 0 ≤ low) (hh : 0 ≤ high) :
    count (block X) (tail b low) ≤ faults b X (band low high) + count (block X) (tail b high) := by
  unfold faults count
  rw [← Nat.cast_sum, ← Nat.cast_add, Nat.cast_le]
  let pieces := fun q => select (block X) (offender b q)
  refine le_trans (card_le_card ?_) ((card_union_le ((band low high).biUnion pieces)
    (select (block X) (tail b high))).trans (Nat.add_le_add_right card_biUnion_le _))
  intro p hp
  obtain ⟨hmem, hu, q, hq, hlow, hd⟩ := mem_select.mp hp
  rcases le_or_gt (q : ℝ) high with hhi | hhi
  · exact mem_union_left _ (mem_biUnion.mpr ⟨q, (mem_band hl hh).mpr ⟨⟨hlow,hhi⟩,hq⟩,
      mem_select.mpr ⟨hmem,hu,hd⟩⟩)
  · exact mem_union_right _ (mem_select.mpr ⟨hmem,hu,q,hq,hhi,hd⟩)

lemma tail_bound {b : ℤ} (hb : 1 < |b|) (hs : SmallSieve b) (hw : WindowSieve) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2*b.natAbs+3 ≤ B → ∀ᶠ X : ℕ in atTop,
      count (block X) (tail b B) ≤ C/B * scale X := by
  obtain ⟨cost,hcost,hsmall⟩ := small_bound hs
  refine ⟨cost+3, by positivity, fun B hB => ?_⟩
  have hn : 1 < b.natAbs := by rw [← Int.natCast_natAbs] at hb; exact_mod_cast hb
  have hb0 : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : 0 < 1/(B : ℝ) := by positivity
  filter_upwards [hsmall B hB, middle hn he, window_bound hw b he, huge hb he] with X hs' hm hw' hh
  have hc : 0 ≤ cutoff X := by unfold cutoff; positivity
  have hl : 0 ≤ lowerEdge X := div_nonneg (Real.sqrt_nonneg _) hc
  have hu : 0 ≤ upperEdge X := by unfold upperEdge; positivity
  have hfirst := tail_step b X hb0.le hc
  have hsecond := tail_step b X hc hl
  have hthird := tail_step b X hl hu
  simp only [div_eq_mul_inv] at hs' hm hw' hh ⊢
  linarith only [hfirst, hsecond, hthird, hs', hm, hw', hh]

lemma primitive_of_sieves (hs : ∀ b : ℤ, ¬ IsSquare b.natAbs → SmallSieve b)
    (hw : WindowSieve) : (by
  classical
  exact
    let F := fun p : ℕ => Nat.Prime p ∧ ∃ l m : ℕ, Nat.Prime l ∧ p = l^2+m^2
    ∀ b : ℤ, (¬ IsSquare b.natAbs) → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    c * X / (Real.log X)^2 ≤ (((Finset.Ioc (X/2) X).filter (fun p => F p ∧ IsUnit (b : ZMod p) ∧ orderOf (b : ZMod p) = p-1)).card : ℝ)) := by
  classical
  intro F b hb
  obtain ⟨hlarge, hn⟩ := nonsquare hb
  obtain ⟨c,hc,hmain⟩ := (QuadraticPrimes.FiSingleBaseArtinAssembly.2.2 coefficient b
    hlarge fixed mertens (tail_bound hlarge (hs b hb) hw)).1 hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp hmain
  refine ⟨c,hc,N,fun X hx => ?_⟩
  rw [mul_div_assoc, ← primitiveCount]
  exact hN X hx

end Conjectures.Goldbach.Anon12Artin_aux
