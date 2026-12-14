import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Allocation

/-! Adapted from PortWangSieveSbbSameBandPairLowerPremise, by the Goldbach-Proofs contributors.
Available capacity in a cell with two marks, the first in the bottom
band and the second in any of the three bands.  The even initial segment condition
is imposed only on the ordinary sieve factors. -/

namespace PM.Alloc
open WangS1.Split

def reserve (H : ℝ) : ℝ := 2*H-0.9998

structure Profile {α : Type*} (H : ℝ) (v : α → ℝ) (s t : α) (xs : List α) : Prop where
  low : 0.52 ≤ H
  high : H ≤ 0.59495
  slo : 0.09 ≤ v s
  shi : v s ≤ 0.15501
  tlo : 0.09 ≤ v t
  st : v s ≤ v t
  thi : v t + (H - 0.495)/2 ≤ 0.2469
  gap : 0.18002 ≤ H - v s - v t
  slope : v t < reserve H → v s + 5 * (reserve H - v s) / 2 ≤ 0.2469
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  cap : ∀ i : ℕ, term v xs i ≤ 0.09001
  mono : Antitone (term v xs)
  cube : ∀ i : ℕ, i < xs.length → Even (i+1) →
    acc v xs i + 3 * term v xs i ≤ H - v s - v t
  pass : v t < reserve H → 2 ≤ xs.length → 0.2469 < v s + 1.5*term v xs 1 →
    reserve H - v s ≤ H - v s - v t - term v xs 0 - 3 * term v xs 1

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

theorem Profile.room_large (p : Profile H v s t xs) (ht : v t < reserve H)
    (i : ℕ) (hi : i < xs.length) (hx : 0.2469 < v s + 1.5 * term v xs i) :
    acc v xs i + 2 * term v xs i + (reserve H - v s) ≤ H - v s - v t := by
  have h₁ : reserve H - v s ≤ term v xs i := by linarith [p.slope ht,p.pos i]
  have hc : i ≤ 3 := by
    by_contra! he
    have ha : acc v xs 4 ≤ acc v xs i := by
      have hm : Monotone (acc v xs) := monotone_nat_of_le_succ fun j => by
        rw [acc_succ]
        linarith [p.pos j]
      exact hm (by omega)
    rw [show 4 = 3 + 1 from rfl, acc_succ, acc_succ 2, acc_succ 1, acc_succ 0,
      acc_zero] at ha
    linarith only [hx,ha,p.square i hi,p.shi,p.high,p.tlo,p.mono (show 0 ≤ i by omega),
      p.mono (show 1 ≤ i by omega),p.mono (show 2 ≤ i by omega),p.mono (show 3 ≤ i by omega)]
  interval_cases i
  · rw [acc_zero]
    unfold reserve at *
    linarith [p.cap 0,p.high]
  · linarith [p.cube 1 hi (by decide)]
  · have hm := p.mono (show 1 ≤ 2 by decide)
    have hg := p.pass ht (by omega) (by linarith)
    rw [show 2 = 1 + 1 from rfl, acc_succ, acc_succ 0, acc_zero]
    linarith
  · linarith [p.cube 3 hi (by decide)]

end PM.Alloc
