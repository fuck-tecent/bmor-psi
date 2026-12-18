import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.Graph

namespace Zhan62

open SimpleGraph

def good : ℕ → Fin 62 → List (Fin 62) → Bool
  | 0, u, seen => if u = 36 then decide (seen.length ≤ 36) else true
  | n + 1, u, seen =>
    if u = 36 then decide (seen.length ≤ 36)
    else (neighbors u).all fun v =>
      if v ∈ u :: seen then true else good n v (u :: seen)

theorem good_cons {fuel : ℕ} {u : Fin 62} {seen : List (Fin 62)} (hne : u ≠ 36)
    (h : ∀ v ∈ neighbors u, v ∉ u :: seen → good fuel v (u :: seen) = true) :
    good (fuel + 1) u seen = true := by
  simp only [good, if_neg hne, List.all_eq_true]
  intro v hv
  by_cases hm : v ∈ u :: seen
  · simp [hm]
  · simpa only [if_neg hm] using h v hv hm

theorem good_sound (fuel : ℕ) {u : Fin 62} (p : G.Walk u 36)
    (hp : p.IsPath) (hlen : p.length ≤ fuel) (seen : List (Fin 62))
    (hs : ∀ w ∈ p.support, w ∉ seen) (hg : good fuel u seen = true) :
    seen.length + p.length ≤ 36 := by
  induction fuel generalizing u seen with
  | zero =>
    cases p with
    | nil => simpa [good] using hg
    | cons huv p =>
      simp [Walk.length_cons] at hlen
  | succ n ih =>
    cases p with
    | nil => simpa [good] using hg
    | @cons u v _ huv p =>
      have hne : u ≠ (36 : Fin 62) := by
        intro he
        have hn := (hp.nil_iff_eq).2 he
        simp at hn
      have hp' : p.IsPath := (Walk.cons_isPath_iff huv p).mp hp |>.1
      have hu : u ∉ p.support := (Walk.cons_isPath_iff huv p).mp hp |>.2
      have hv : v ∉ u :: seen := by
        intro hm
        rcases List.mem_cons.mp hm with h | h
        · exact hu (h ▸ p.start_mem_support)
        · exact hs v (by simp [p.start_mem_support]) h
      have ha : ((neighbors u).all fun v =>
          if v ∈ u :: seen then true else good n v (u :: seen)) = true := by
        simpa only [good, if_neg hne] using hg
      have hnext : good n v (u :: seen) = true := by
        have h := List.all_eq_true.mp ha v huv
        simpa only [if_neg hv] using h
      have hseen : ∀ w ∈ p.support, w ∉ u :: seen := by
        intro a ha' ham
        rcases List.mem_cons.mp ham with h | h
        · exact hu (h ▸ ha')
        · exact hs a (by simp [ha']) h
      have hn : p.length ≤ n := by simpa using hlen
      have hr := ih p hp' hn (u :: seen) hseen hnext
      simp only [List.length_cons, Walk.length_cons] at hr ⊢
      omega

theorem longest_of_check (h : good 62 0 [] = true) (p : G.Walk 0 36)
    (hp : p.IsPath) : p.length ≤ 36 := by
  have hc : p.support.length ≤ Fintype.card (Fin 62) :=
    ((p.isPath_def).mp hp).length_le_card
  have hlen : p.length ≤ 62 := by
    rw [p.length_support, Fintype.card_fin] at hc
    omega
  simpa using good_sound 62 p hp hlen [] (by simp) h

end Zhan62
