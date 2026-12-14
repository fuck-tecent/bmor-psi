import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.AllocProfile
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.AllocGreedy

/-! Ordinary sieve capacities with the second label in the top band.
Adapted from the Goldbach-Proofs contributors, Apache-2.0,
PortWangSieveSbbSameBandPairLowerPremise/AllocProfile.lean. -/

namespace PM.Extra
open WangS1.Split hiding reserve
open PM.Alloc (reserve Free)

structure Profile {α : Type*} (H : ℝ) (v : α → ℝ) (s t : α) (xs : List α) : Prop where
  low : 0.52 ≤ H
  high : H ≤ 0.59495
  slo : 0.09 ≤ v s
  shi : v s ≤ 0.15501
  tlo : 0.19530 ≤ v t
  thi : v t ≤ 0.23201
  gap : 0.18002 ≤ H - v s - v t
  slope : H ≤ 0.54926 + 0.3 * v s
  head : H + v t ≤ 0.8197
  split : H + 2 * v t ≤ 0.9998 ∨
    (H + 3 * v t ≤ 1.2406 ∧ H + 7 * v t ≤ 1.9996 + v s)
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  cap : ∀ i : ℕ, term v xs i ≤ 0.09001
  mono : Antitone (term v xs)
  cube : ∀ i : ℕ, i < xs.length → Even (i+1) →
    acc v xs i + 3 * term v xs i ≤ H - v s - v t

variable {α : Type*} {v : α → ℝ} {s t : α} {xs : List α} {H : ℝ}

theorem Profile.square (p : Profile H v s t xs) (i : ℕ) (hi : i < xs.length) :
    acc v xs i + 2 * term v xs i ≤ H - v s - v t := by
  cases i with
  | zero =>
    rw [acc_zero]
    linarith [p.cap 0,p.gap]
  | succ i =>
    by_cases he : Even (i + 1)
    · have hc := p.cube i (by omega) he
      rw [acc_succ]
      linarith [p.mono (Nat.le_succ i)]
    · have ho : Even (i + 1 + 1) := by simp [Nat.even_add_one,he]
      linarith [p.cube (i+1) hi ho,p.pos (i+1)]

private lemma room_of_bounds {A : ℝ}
    (h : ∀ i, i < xs.length → acc v xs i + 2 * term v xs i ≤ A) : Room v A xs := by
  induction xs generalizing A with
  | nil => trivial
  | cons x xs ih =>
    rw [Room]
    refine ⟨by simpa [term] using h 0 (by simp), ih ?_⟩
    intro i hi
    have hs := h (i+1) (by simpa)
    have he : term v (x::xs) (i+1) = term v xs i := by simp [term]
    rw [he, acc, List.take_succ_cons, mass_cons] at hs
    unfold acc
    linarith

theorem Profile.room (p : Profile H v s t xs) :
    Room v (H - v s - v t) xs :=
  room_of_bounds p.square

theorem Profile.full_room (p : Profile H v s t xs) : Room v H (t :: s :: xs) := by
  rw [Room, Room]
  exact ⟨by linarith [p.low,p.thi], by linarith [p.gap,p.shi],p.room.mono (by linarith)⟩

theorem Profile.second (p : Profile H v s t xs) :
    term v xs 0 + 3*term v xs 1 ≤ H - v s - v t := by
  by_cases h : 1 < xs.length
  · have hp := p.cube 1 h (by decide)
    rw [acc_succ 0, acc_zero] at hp
    linarith
  · rw [term_nil (show xs.length ≤ 1 by omega)]
    linarith [p.cap 0,p.gap]

theorem Profile.fourth (p : Profile H v s t xs) :
    6*term v xs 3 ≤ H - v s - v t := by
  by_cases h : 3 < xs.length
  · have hp := p.cube 3 h (by decide)
    rw [show 3 = 2 + 1 from rfl, acc_succ, acc_succ 1, acc_succ 0, acc_zero] at hp
    linarith [p.mono (show 0 ≤ 3 by decide),p.mono (show 1 ≤ 3 by decide),
      p.mono (show 2 ≤ 3 by decide)]
  · rw [term_nil (show xs.length ≤ 3 by omega)]
    linarith [p.gap]

theorem Profile.free_right (p : Profile H v s t xs) {A B : ℝ}
    (he : A + B = H - v s - v t) (ha : 0 ≤ A) (hb : max 0 (reserve H - v s) ≤ B) :
    ∃ l w d : List α, xs.Perm (l ++ w ++ d) ∧
      mass v l ≤ A ∧ mass v w + mass v d ≤ B ∧
      2*mass v w + mass v d ≤ 2*B - max 0 (reserve H - v s) ∧
      (d = [] ∨ v s + mass v d + (A - mass v l)/2 ≤ 0.2469) := by
  have h : Free v (v s) (max 0 (reserve H - v s)) (A+B) xs := by
    rw [he]
    refine ⟨p.room,p.pos,p.mono,?_⟩
    intro i _hi hi
    by_cases hi' : i = 0
    · subst i
      rw [acc_zero]
      rcases le_total 0 (reserve H - v s) with h|h
      · rw [max_eq_right h]
        unfold reserve
        linarith [p.cap 0,p.head]
      · rw [max_eq_left h]
        linarith [p.cap 0,p.gap]
    · linarith only [hi,p.second,p.mono (show 0 ≤ 1 by decide),
        p.mono (show 1 ≤ i by omega),p.high,p.tlo,p.shi]
  apply h.pack ha hb (le_max_left _ _)
  rcases le_total 0 (reserve H - v s) with h|h
  · rw [max_eq_right h]
    unfold reserve
    linarith [p.slope]
  · rw [max_eq_left h]
    linarith [p.shi]

end PM.Extra
