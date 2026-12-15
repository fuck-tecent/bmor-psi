import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhCheckCore

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.Stride4

open BuchstabSwitchingK2.FiniteSlabs

/-- Repeat the checker step on its state. -/
def advance {α : Type} (step : α → α) : Nat → α → α
  | 0, state => state
  | n + 1, state => advance step n (step state)

theorem state_eq {a b : Sci36} (hm : a.mant = b.mant) (he : a.exp10 = b.exp10) :
    a = b := by
  cases a with
  | mk am ae =>
    cases b with
    | mk bm be =>
      change am = bm at hm
      change ae = be at he
      cases hm
      cases he
      rfl

/-- Keep the range proof independent of the numerical test for a box. -/
private def run {α : Type} (step : α → α) (test : Nat → α → Bool) : Nat → Nat → α → Bool
  | 0, _, _ => true
  | n + 1, j, state =>
    if test j state then run step test n (j + 1) (step state) else false

private theorem run_append {α : Type} (step : α → α) (test : Nat → α → Bool)
    {front back j : Nat} {state : α}
    (hFront : run step test front j state = true)
    (hBack : run step test back (j + front) (advance step front state) = true) :
    run step test (front + back) j state = true := by
  induction front generalizing j state with
  | zero =>
    simpa only [Nat.zero_add, Nat.add_zero, advance] using hBack
  | succ n ih =>
    have hidx : j + n.succ = (j + 1) + n := calc
      j + n.succ = j + (n + 1) := rfl
      _ = j + (1 + n) := congrArg (fun t => j + t) (Nat.add_comm n 1)
      _ = (j + 1) + n := (Nat.add_assoc j 1 n).symm
    have hBackNext : run step test back ((j + 1) + n) (advance step n (step state)) = true := by
      simpa only [hidx, advance] using hBack
    by_cases hok : test j state = true
    · simp only [run, Nat.succ_add, if_pos hok] at hFront ⊢
      exact ih (j := j + 1) (state := step state) hFront hBackNext
    · simp only [run, if_neg hok, Bool.false_eq_true] at hFront

private theorem advance_pair {α β : Type} (f : α → α) (g : β → β) (n : Nat) (a : α) (b : β) :
    advance (fun s : α × β => (f s.1, g s.2)) n (a, b) = (advance f n a, advance g n b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => exact ih (f a) (g b)

private theorem checkGrh18Range_run (stepInv jStart eHi omHi em2Hi em2Lo n j : Nat) (ev em : Sci36) :
    checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo n j ev em =
      run (fun s : Sci36 × Sci36 => (stepEv36 eHi s.1, stepEm36 em2Hi s.2))
        (fun k s => if Nat.ble jStart k then
          checkGrh18Box stepInv k omHi em2Hi em2Lo (stepEv36 eHi s.1) s.2 (stepEm36 em2Hi s.2)
            (bins18For stepInv k)
          else true) n j (ev, em) := by
  induction n generalizing j ev em with
  | zero => rfl
  | succ n ih =>
    simp only [checkGrh18Range, run, ih]

/-- Join consecutive checks using the propagated endpoint states. -/
theorem check_append {stepInv jStart eHi omHi em2Hi em2Lo front back j : Nat}
    {evPrev emu : Sci36}
    (hFront : checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo front j evPrev emu = true)
    (hBack : checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo back (j + front)
      (advance (stepEv36 eHi) front evPrev) (advance (stepEm36 em2Hi) front emu) = true) :
    checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo (front + back) j evPrev emu = true := by
  rw [checkGrh18Range_run] at hFront hBack ⊢
  refine run_append (front := front) (back := back) _ _ hFront ?_
  rw [advance_pair]
  exact hBack


/-- Before the first tested bin the checker advances the two states at each step. -/
theorem check_prefix {stepInv jStart eHi omHi em2Hi em2Lo rem j : Nat}
    {evPrev emu : Sci36} (hj : j + rem ≤ jStart) :
    checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo rem j evPrev emu = true := by
  induction rem generalizing j evPrev emu with
  | zero => rfl
  | succ n ih =>
    have hjn : j + n + 1 ≤ jStart := by
      simpa only [Nat.add_succ] using hj
    have hjlt : j < jStart :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right j n)) hjn
    have hskip : Nat.ble jStart j = false := by
      cases h : Nat.ble jStart j with
      | false => rfl
      | true =>
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hjlt (Nat.ble_eq.mp h)))
    have hnext : j + 1 + n ≤ jStart := by
      have heq : j + 1 + n = j + n + 1 := calc
        j + 1 + n = j + (1 + n) := Nat.add_assoc j 1 n
        _ = j + (n + 1) := congrArg (fun t => j + t) (Nat.add_comm 1 n)
        _ = j + n + 1 := (Nat.add_assoc j n 1).symm
      simpa only [heq] using hjn
    simpa only [checkGrh18Range, hskip, Bool.false_eq_true, if_false, if_true] using
      (ih (j := j + 1) (evPrev := stepEv36 eHi evPrev) (emu := stepEm36 em2Hi emu) hnext)


end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.Stride4
