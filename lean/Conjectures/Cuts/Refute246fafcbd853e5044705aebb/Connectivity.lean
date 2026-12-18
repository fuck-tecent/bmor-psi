import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.Graph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Zhan62

private def root (d : Fin 63) : Fin 62 := if d.val = 11 then 12 else 11

-- Scan both directions around the two overlapping cycles, then attach the other vertices.
private def scanOrder : List (Fin 62) :=
  let c₁ : List (Fin 62) := (List.range 26).map (Fin.ofNat 62) ++ [53]
  let c₂ : List (Fin 62) := (List.range 26).map (fun n => Fin.ofNat 62 (n + 11)) ++ [54]
  c₁ ++ c₁ ++ c₁.reverse ++ c₁.reverse ++
    c₂ ++ c₂ ++ c₂.reverse ++ c₂.reverse ++
    (List.range 25).map (fun n => Fin.ofNat 62 (n + 37))

private def member (seen : Nat) (v : Fin 62) : Bool := seen.testBit v.val

private def singleton (v : Fin 62) : Nat := 2 ^ v.val

private theorem member_singleton (v w : Fin 62) :
    member (singleton v) w = true ↔ w = v := by
  simp only [member, singleton, Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩

private def addSeen (d : Fin 63) (seen : Nat) (v : Fin 62) : Nat :=
  if v.val != d.val && (neighbors v).any (member seen) then
    singleton v ||| seen
  else seen

private def reached (d : Fin 63) : Nat :=
  scanOrder.foldl (addSeen d) (singleton (root d))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem coverage :
    ((List.finRange 63).all fun d =>
      (reached d ||| (2 ^ d.val)) == (((2 : Nat) ^ 62 - 1) ||| (2 ^ d.val))) = true := by
  decide +kernel

private theorem covered (d : Fin 63) (v : Fin 62) (h : v.val ≠ d.val) :
    member (reached d) v = true := by
  have hcov := beq_iff_eq.mp (List.all_eq_true.mp coverage d (List.mem_finRange d))
  have hbit := congrArg (fun n : Nat => n.testBit v.val) hcov
  simpa only [member, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one,
    decide_eq_false h.symm, decide_eq_true v.isLt, Bool.or_false] using hbit

private theorem root_ne (d : Fin 63) : (root d).val ≠ d.val := by
  by_cases h : d.val = 11
  · simp [root, h]
  · simpa [root, h] using Ne.symm h

private abbrev Surv (S : Finset (Fin 62)) := ((S : Set (Fin 62))ᶜ)

private theorem scan_sound (d : Fin 63) (S : Finset (Fin 62))
    (hd : ∀ v : Fin 62, v ∈ S ↔ v.val = d.val)
    (r : Surv S) (seen : Nat) (order : List (Fin 62))
    (hseen : ∀ v, member seen v = true →
      ∃ hv : v ∉ S, (G.induce (Surv S)).Reachable r ⟨v, hv⟩) :
    ∀ v, member (order.foldl (addSeen d) seen) v = true →
      ∃ hv : v ∉ S, (G.induce (Surv S)).Reachable r ⟨v, hv⟩ := by
  induction order generalizing seen with
  | nil => simpa only [List.foldl_nil] using hseen
  | cons a order ih =>
    simp only [List.foldl_cons]
    apply ih
    intro v hv
    unfold addSeen at hv
    split at hv
    next h =>
      rw [member, Nat.testBit_or, Bool.or_eq_true] at hv
      rcases hv with hnew | hv
      · have he := (member_singleton a v).mp hnew
        subst v
        simp only [Bool.and_eq_true, bne_iff_ne] at h
        have ha : a ∉ S := fun hm => h.1 ((hd a).mp hm)
        obtain ⟨w, hw, hmem⟩ := List.any_eq_true.mp h.2
        obtain ⟨hwS, hreach⟩ := hseen w hmem
        have hadj : G.Adj a w := hw
        exact ⟨ha, hreach.trans
          (SimpleGraph.Adj.reachable (G := G.induce (Surv S))
            (u := ⟨w, hwS⟩) (v := ⟨a, ha⟩) hadj.symm)⟩
      · exact hseen v hv
    next => exact hseen v hv

private theorem connected_of_code (S : Finset (Fin 62)) (d : Fin 63)
    (hd : ∀ v : Fin 62, v ∈ S ↔ v.val = d.val) :
    (G.induce (Surv S)).Connected := by
  let r : Surv S := ⟨root d, fun hm => root_ne d ((hd _).mp hm)⟩
  have hreach (u : Surv S) : (G.induce (Surv S)).Reachable r u := by
    obtain ⟨v, hv⟩ := u
    have hne : v.val ≠ d.val := fun he => hv ((hd v).mpr he)
    have hmem := covered d v hne
    obtain ⟨_, hr⟩ := scan_sound d S hd r (singleton (root d)) scanOrder (by
      intro u hu
      have he : u = root d := (member_singleton (root d) u).mp hu
      subst u
      exact ⟨r.property, SimpleGraph.Reachable.refl r⟩) v hmem
    exact hr
  letI : Nonempty (Surv S) := ⟨r⟩
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

theorem connected_small_delete : ∀ S : Finset (Fin 62), S.card < 2 →
    (G.induce ((S : Set (Fin 62))ᶜ)).Connected := by
  intro S hS
  by_cases he : S.Nonempty
  · obtain ⟨a, ha⟩ := he
    apply connected_of_code S ⟨a.val, Nat.lt_trans a.isLt (by decide)⟩
    intro v
    constructor
    · intro hv
      exact congrArg Fin.val (Finset.card_le_one.mp (Nat.le_of_lt_succ hS) v hv a ha)
    · intro hv
      have h : v = a := Fin.ext hv
      simpa only [h] using ha
  · apply connected_of_code S 62
    intro v
    constructor
    · exact fun hv => (he ⟨v, hv⟩).elim
    · intro hv
      exact (Nat.ne_of_lt v.isLt hv).elim

end Zhan62
