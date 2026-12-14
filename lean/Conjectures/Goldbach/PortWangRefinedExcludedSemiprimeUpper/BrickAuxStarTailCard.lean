import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailCard

/- BrickAuxStarTailCard -/
section

/-!
Adapted from our WeakChenLi2026S2SieveLower.TailCard (Goldbach-Proofs,
Apache-2.0). Two successive erasures bound the weight above size five
by the full odd tail times the squared total mass divided by 42.
-/
open Finset Wang2.Tail
open scoped Classical
noncomputable section
namespace EXBrick.Star

def oddTail (A : Finset ℕ) := A.powerset.filter fun s => 5 ≤ s.card ∧ Odd s.card

theorem moment_odd {A : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ i ∈ A, 0 ≤ w i)
    (hm : (∑ i ∈ A, w i) ≤ 1.66) :
    (∑ s ∈ oddTail A, ∏ i ∈ s, w i) ≤ 1.072 * (∑ i ∈ A, w i)^5 / 120 := by
  let E := oddTail A
  let U := E.filter (fun s => ¬ s.card = 5)
  let V := A.powerset.filter fun s => 6 ≤ s.card ∧ Even s.card
  have e_sub : ∀ s ∈ E, s ⊆ A := fun _ h => mem_powerset.mp (mem_filter.mp h).1
  have v_sub : ∀ s ∈ V, s ⊆ A := fun _ h => mem_powerset.mp (mem_filter.mp h).1
  have a := mark_card (S := U) (T := V) (k := 7) hw v_sub (by
    intro s hs
    obtain ⟨he,hn⟩ := mem_filter.mp hs
    obtain ⟨_,h5,hev⟩ := mem_filter.mp he
    rw [Nat.odd_iff] at hev
    refine ⟨by omega, e_sub s he, fun i hi => mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (e_sub s he)), ?_⟩⟩
    rw [card_erase_of_mem hi, Nat.even_iff]
    omega)
  have b := mark_card (S := V) (T := E) (k := 6) hw e_sub (by
    intro s hs
    obtain ⟨_,h6,hev⟩ := mem_filter.mp hs
    rw [Nat.even_iff] at hev
    refine ⟨h6, v_sub s hs, fun i hi => mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (v_sub s hs)), ?_⟩⟩
    rw [card_erase_of_mem hi, Nat.odd_iff]
    omega)
  replace a := a.trans (mul_le_mul_of_nonneg_left hm
    (sum_nonneg fun s hs => prod_nonneg fun i hi => hw i (v_sub s hs hi)))
  replace b := b.trans (mul_le_mul_of_nonneg_left hm
    (sum_nonneg fun s hs => prod_nonneg fun i hi => hw i (e_sub s hs hi)))
  have ep : 0 ≤ ∑ s ∈ E, ∏ i ∈ s, w i :=
    sum_nonneg fun s hs => prod_nonneg fun i hi => hw i (e_sub s hs hi)
  have mc := moment_card hw 5
  have ke : E.filter (fun s => s.card = 5) = powersetCard 5 A := by
    ext s
    simp only [E, oddTail, mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨h,e⟩
      exact ⟨⟨h, by rw [e]; norm_num [Nat.odd_iff]⟩, e⟩
  have hr := sum_filter_add_sum_filter_not E (fun s => s.card = 5) (fun s => ∏ i ∈ s, w i)
  rw [ke] at hr
  change (∑ s ∈ powersetCard 5 A, ∏ i ∈ s, w i) + (∑ s ∈ U, ∏ i ∈ s, w i) =
    (∑ s ∈ E, ∏ i ∈ s, w i) at hr
  norm_num [Nat.factorial] at a b mc
  change (∑ s ∈ E, ∏ i ∈ s, w i) ≤ _
  linarith only [a, b, ep, mc, hr]

end EXBrick.Star
end

end
