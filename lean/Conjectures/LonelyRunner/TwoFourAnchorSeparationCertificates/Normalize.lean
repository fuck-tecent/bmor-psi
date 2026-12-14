import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Base
import Conjectures.LonelyRunner.FourAnchorLowBranchReplay
namespace TF
open Finset

abbrev Vec := Fin 11 → ZMod 401

private lemma moveCard (x y : Finset (ZMod 401)) (z : ZMod 401)
    (h : ∀ t, t ∈ x ↔ t + z ∈ y) : x.card = y.card := by
  refine card_bij (fun t _ => t + z) (fun t ht => (h t).mp ht)
    (fun _ _ _ _ a => add_right_cancel a) ?_
  intro t ht
  exact ⟨t-z, (h _).mpr (by simpa), sub_add_cancel t z⟩

lemma normScore (v s : Vec) (A : Finset (Fin 11)) (z : ZMod 401) :
    score v A (fun i => s i - v i * z) = score v A s := by
  let M := A.biUnion (fun i => arc (v i) (s i - v i * z))
  let N := A.biUnion (fun i => arc (v i) (s i))
  have ha (a h x : ZMod 401) : x ∈ arc a (h - a*z) ↔ x+z ∈ arc a h := by
    simp only [arc,mem_filter,mem_univ,true_and]
    rw [show a*x-(h-a*z) = a*(x+z)-h by ring]
  have eq (x : ZMod 401) : x ∈ M ↔ x + z ∈ N := by
    simp only [M,N,mem_biUnion,ha]
  have inter (r : Fin 11) (h : ZMod 401) :
      (M ∩ arc (v r) (h - v r*z)).card = (N ∩ arc (v r) h).card := by
    apply moveCard _ _ z
    intro x
    rw [mem_inter,mem_inter,eq,ha]
  unfold score
  dsimp only
  rw [moveCard M N z eq]
  apply congrArg (fun x : ℕ => 41 * A.card - N.card + x)
  apply sum_congr rfl
  intro r _
  split
  · rfl
  change lo (fun h => (M ∩ arc (v r) h).card) = lo (fun h => (N ∩ arc (v r) h).card)
  unfold lo
  apply Nat.le_antisymm
  · apply le_inf'
    intro h _
    rw [← inter r h]
    exact inf'_le (fun h => (M ∩ arc (v r) h).card) (mem_univ _)
  · apply le_inf'
    intro h _
    have e := inter r (h + v r*z)
    rw [add_sub_cancel_right] at e
    rw [e]
    exact inf'_le (fun h => (N ∩ arc (v r) h).card) (mem_univ _)

lemma recover (v : Vec) (hv : ∀ i, v i ≠ 0)
    (low : ∀ s : Vec, s 6 = 0 → score v J s ≤ 50 → 51 ≤ score v Q s) :
    ∀ s : Vec, 51 ≤ score v Q s := by
  intro s
  let _ : Fact (Nat.Prime 401) := ⟨by decide +kernel⟩
  let z := (v 6)⁻¹ * s 6
  let t := fun i => s i - v i * z
  rw [← normScore v s Q z]
  have ht : t 6 = 0 := by simp [t,z,← mul_assoc,hv]
  rcases le_or_gt (score v J t) 50 with h|h
  · exact low t ht h
  have he : 51 ≤ score v J t := h
  have mono := (Conjectures.LonelyRunner.FourAnchorLowBranchReplay v J 6 0 hv
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).1 t
  exact he.trans mono

lemma nz₁ (i : Fin 11) : v₁ i ≠ 0 := by fin_cases i <;> decide +kernel
lemma nz₂ (i : Fin 11) : v₂ i ≠ 0 := by fin_cases i <;> decide +kernel
end TF
