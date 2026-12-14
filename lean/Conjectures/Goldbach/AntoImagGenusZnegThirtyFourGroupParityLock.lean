import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntoImagGenusZnegThirtyFourGroupParityLock : (by
  classical
  exact
    let R30 := Zsqrtd (-30)
    let nm30 : R30 → ℤ := fun z => z.re ^ 2 + 30 * z.im ^ 2
    (∀ z : R30, nm30 z ≠ 2 ∧ nm30 z ≠ 3 ∧ nm30 z ≠ 5) ∧
    ((⟨2, 1⟩ : R30) * ⟨2, -1⟩ = ⟨2, 0⟩ * ⟨17, 0⟩ ∧ Irreducible (⟨2, 1⟩ : R30)) ∧
    (∀ π : R30, Prime π → Odd π.re) ∧
    (∀ z : R30, (∃ p q : R30, Prime p ∧ Prime q ∧ p + q = z) → Even z.re)) := by
  classical
  -- Adapted from quietsmile at 0bd84dd8d, AntoImagGenusZnegThirtythreeDiagonalParityLock.
  -- For norm x²+30y² use the multiplier (2,1) and its integral half-product when x is even.
  dsimp only
  have small (x : Zsqrtd (-30)) :
      x.norm = 0 ∨ x.norm = 1 ∨ x.norm = 4 ∨ 9 ≤ x.norm := by
    rw [Zsqrtd.norm_def]
    by_cases h : x.im = 0
    · rw [h]
      by_cases b : -2 ≤ x.re ∧ x.re ≤ 2
      · obtain ⟨l,u⟩ := b
        interval_cases x.re <;> norm_num
      · right; right; right
        rcases lt_or_ge x.re (-2) with a|a
        · nlinarith
        · have : 3 ≤ x.re := by omega
          nlinarith
    · right; right; right
      have : 1 ≤ x.im ^ 2 := by
        rcases lt_or_gt_of_ne h with t|t <;> nlinarith
      nlinarith [sq_nonneg x.re]
  have unit (x : Zsqrtd (-30)) := Zsqrtd.norm_eq_one_iff' (by decide) x
  have lock (p : Zsqrtd (-30)) (hp : Prime p) : Odd p.re := by
    have pn := mt (unit p).mp hp.not_unit
    have pz := mt (Zsqrtd.norm_eq_zero_iff (by decide) p).mp hp.ne_zero
    have ps := small p
    have no : ¬ p ∣ (⟨2,0⟩ : Zsqrtd (-30)) := by
      intro hd
      have e : p.norm ∣ (4 : ℤ) := by
        obtain ⟨a,ha⟩ := hd
        exact ⟨a.norm, (congrArg Zsqrtd.norm ha).trans (Zsqrtd.norm_mul _ _)⟩
      have pe : p.norm = 4 := by have := Int.le_of_dvd (by decide) e; omega
      have f : p ∣ (⟨2,1⟩ : Zsqrtd (-30)) * ⟨2,-1⟩ :=
        dvd_trans hd ⟨⟨17,0⟩, rfl⟩
      have bad : (4 : ℤ) ∣ 34 := by
        rw [← pe]
        rcases hp.dvd_or_dvd f with ⟨a,ha⟩|⟨a,ha⟩ <;>
          exact ⟨a.norm, (congrArg Zsqrtd.norm ha).trans (Zsqrtd.norm_mul _ _)⟩
      revert bad
      decide
    by_contra h
    obtain ⟨k,hk⟩ := Int.not_odd_iff_even.mp h
    let w : Zsqrtd (-30) := ⟨p.re - 15*p.im,k+p.im⟩
    have eq : (⟨2,0⟩ : Zsqrtd (-30)) * w = p * ⟨2,1⟩ := by
      ext <;> simp [w, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
    obtain ⟨a,ha⟩ := (hp.dvd_or_dvd (show p ∣ (⟨2,0⟩ : Zsqrtd (-30)) * w from
      ⟨⟨2,1⟩,eq⟩)).resolve_left no
    rw [ha] at eq
    have t := congrArg Zsqrtd.norm eq
    simp only [Zsqrtd.norm_mul] at t
    change 4 * (p.norm * a.norm) = p.norm * 34 at t
    have : 4 * a.norm = 34 := mul_left_cancel₀ pz (by linarith)
    omega
  refine ⟨?_, ⟨rfl, ?_⟩, lock, ?_⟩
  · intro x
    have e : x.re ^ 2 + 30 * x.im ^ 2 = x.norm := by rw [Zsqrtd.norm_def]; ring
    rw [e]
    have := small x
    omega
  · constructor
    · rw [← unit]; decide
    · intro a b h
      have t := (congrArg Zsqrtd.norm h).trans (Zsqrtd.norm_mul _ _)
      change 34 = a.norm * b.norm at t
      rw [← unit, ← unit]
      rcases small a with ha|ha|ha|ha <;> rcases small b with hb|hb|hb|hb <;>
        first | exact Or.inl ha | exact Or.inr hb | nlinarith
  · rintro _ ⟨p,q,hp,hq,rfl⟩
    rw [Zsqrtd.re_add]
    exact (lock p hp).add_odd (lock q hq)
