import Conjectures.Oeis.A402155OppositeLandingCounts.Base

namespace Landing

open OMA.S_oeis_a402155 A402155Work

private def liftSite (p : ℤ × ℕ) : ℤ × ℤ := (p.1, p.2)

private theorem liftSite_injective : Function.Injective liftSite := by
  intro p q h
  simpa [liftSite, Prod.ext_iff] using h

private theorem move_eq (p : ℤ × ℕ) (hy : 0 < p.2) (d : ℕ) :
    liftSite p + dir (d % 4) = liftSite (move p d) := by
  obtain e | e | e | e : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  all_goals simp [liftSite, move, dir, e, Prod.ext_iff]
  all_goals omega

private theorem advance (t : ℕ) (p : ℤ × ℕ) (history : List (ℤ × ℕ))
    (hy : 0 < p.2) (hp : (st t).pos = liftSite p)
    (hr : ∀ v, (st t).rot (liftSite v) = history.count v % 4) :
    (st (t + 1)).pos = liftSite (move p (history.count p)) ∧
    (∀ v, (st (t + 1)).rot (liftSite v) = (p :: history).count v % 4) ∧
    Nat.count atAxis (t + 1) = Nat.count atAxis t := by
  have hz : (st t).pos.2 ≠ 0 := by simp [hp, liftSite, hy.ne']
  rw [evolution, step, ite_eq_right hz, hp]
  refine ⟨?_, ?_, Nat.count_succ_eq_count hz⟩
  · simp only [hr, move_eq p hy]
  · intro v
    by_cases hv : p = v
    · subst v
      simp only [Function.update_self, hr, List.count_cons_self, Nat.mod_add_mod]
    · have hne : liftSite v ≠ liftSite p := fun h => hv (liftSite_injective h.symm)
      simp only [Function.update_of_ne hne, hr, List.count_cons_of_ne hv]

private theorem c_next (k : ℕ) (m : ℤ) :
    c (k + 1) m = c k m + if a (k + 1) = m then 1 else 0 := by
  have hi : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold c
  rw [hi, Finset.filter_insert]
  split <;> simp

/-- At a positive site, the simulated suffix counts exactly the next n landings.
The time index of the state machine also includes its restart steps. -/
private theorem bridge_aux (fuel n t : ℕ) (p : ℤ × ℕ) (history : List (ℤ × ℕ))
    (xs : List ℤ) (hy : 0 < p.2) (hp : (st t).pos = liftSite p)
    (hr : ∀ v, (st t).rot (liftSite v) = history.count v % 4)
    (hs : simulate fuel n p history = some xs) (m : ℤ) :
    xs.count m + c (Nat.count atAxis t) m = c (Nat.count atAxis t + n) m := by
  induction fuel generalizing n t p history xs with
  | zero =>
    change (if n = 0 then some ([] : List ℤ) else none) = some xs at hs
    split at hs
    · subst n
      cases hs
      simp
    · contradiction
  | succ fuel ih =>
    cases n with
    | zero =>
      change some ([] : List ℤ) = some xs at hs
      cases hs
      simp
    | succ n =>
      let q := move p (history.count p)
      change (if q.2 = 0 then (simulate fuel n (0, 1) (p :: history)).map
        (fun ys => q.1 :: ys) else simulate fuel (n + 1) q (p :: history)) = some xs at hs
      obtain ⟨hpos, hrot, hcount⟩ := advance t p history hy hp hr
      change (st (t + 1)).pos = liftSite q at hpos
      by_cases hq : q.2 = 0
      · rw [ite_eq_left hq] at hs
        obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.mp hs
        have ha : atAxis (t + 1) := by simp [atAxis, hpos, liftSite, hq]
        have hx : a (Nat.count atAxis t + 1) = q.1 := by
          rw [← hcount, landingIndex _ ha, hpos]
          rfl
        have hreset : st (t + 1 + 1) = ⟨(st (t + 1)).rot, (0, 1)⟩ := by
          rw [evolution, step, ite_eq_left (show (st (t + 1)).pos.2 = 0 from ha)]
        have hind := ih n (t + 1 + 1) (0, 1) (p :: history) ys (by decide)
          (by rw [hreset]; rfl) (by rw [hreset]; exact hrot) hys
        rw [Nat.count_succ_eq_succ_count ha, hcount, c_next, hx] at hind
        rw [show Nat.count atAxis t + n.succ = Nat.count atAxis t + 1 + n by omega]
        by_cases he : q.1 = m
        · rw [ite_eq_left he] at hind
          rw [he, List.count_cons_self]
          omega
        · rw [ite_eq_right he] at hind
          rw [List.count_cons_of_ne he]
          omega
      · rw [ite_eq_right hq] at hs
        have hind := ih (n + 1) (t + 1) q (p :: history) xs
          (Nat.pos_of_ne_zero hq) hpos hrot hs
        rwa [hcount] at hind

theorem bridge (fuel N : ℕ) (xs : List ℤ) (h : simulate fuel N (0, 1) [] = some xs)
    (m : ℤ) : xs.count m = OMA.S_oeis_a402155.c N m := by
  have hb := bridge_aux fuel N 0 (0, 1) [] xs (by decide) rfl (fun _ => rfl) h m
  simpa [c] using hb

end Landing
