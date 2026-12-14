import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntQneg11TernaryBoundaryLinesModThree : (by
  classical
  exact ∀ a : ℤ,
    ((∃ p q r : QuadraticAlgebra ℤ (-3) 1,
        Prime p ∧ Prime q ∧ Prime r ∧
        0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧ 0 < r.re ∧ 0 < r.im ∧
        p + q + r = ⟨a, 3⟩) → a % 3 = 0) ∧
    ((∃ p q r : QuadraticAlgebra ℤ (-3) 1,
        Prime p ∧ Prime q ∧ Prime r ∧
        0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧ 0 < r.re ∧ 0 < r.im ∧
        p + q + r = ⟨a, 4⟩) → a % 3 = 1)) := by
  have hformula : ∀ z : QuadraticAlgebra ℤ (-3) 1,
      4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + 11 * z.im ^ 2 := by
    intro z; simp [QuadraticAlgebra.norm]; ring
  have hnn : ∀ z : QuadraticAlgebra ℤ (-3) 1, 0 ≤ QuadraticAlgebra.norm z :=
    fun z => by have := hformula z; nlinarith
  have hcontra_fac : ∀ p u v : QuadraticAlgebra ℤ (-3) 1,
      Prime p → p = u * v → 5 ≤ QuadraticAlgebra.norm p → QuadraticAlgebra.norm u = 3 → False := by
    intro p u v hp hfac hnp hnu
    have hdvd : p ∣ u * v := ⟨1, by rw [mul_one, hfac]⟩
    rcases hp.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hmu : QuadraticAlgebra.norm u = QuadraticAlgebra.norm p * QuadraticAlgebra.norm c := by
        rw [hc, map_mul QuadraticAlgebra.norm]
      have hnc := hnn c
      have : QuadraticAlgebra.norm c = 0 ∨ 1 ≤ QuadraticAlgebra.norm c := by omega
      rcases this with hc0 | hc1
      · rw [hc0, mul_zero] at hmu; omega
      · nlinarith
    · have hmv : QuadraticAlgebra.norm v = QuadraticAlgebra.norm p * QuadraticAlgebra.norm c := by
        rw [hc, map_mul QuadraticAlgebra.norm]
      have hmp : QuadraticAlgebra.norm p = QuadraticAlgebra.norm u * QuadraticAlgebra.norm v := by
        rw [hfac, map_mul QuadraticAlgebra.norm]
      rw [hnu, hmv] at hmp
      have hnc := hnn c
      have : QuadraticAlgebra.norm c = 0 ∨ 1 ≤ QuadraticAlgebra.norm c := by omega
      rcases this with hc0 | hc1
      · rw [hc0, mul_zero, mul_zero] at hmp; omega
      · nlinarith
  have hstep : ∀ p : QuadraticAlgebra ℤ (-3) 1,
      Prime p → 0 < p.re → (p.im = 1 ∨ p.im = 2) → p.re % 3 = p.im := by
    intro p hp hpre hpim
    have hnp : 5 ≤ QuadraticAlgebra.norm p := by
      rcases hpim with h | h <;> simp [QuadraticAlgebra.norm, h] <;> nlinarith
    set q0 := p.re / 3
    set r0 := p.re - 3 * q0
    have hr : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 := by omega
    have hzero : r0 ≠ 0 := by
      intro hr0
      apply hcontra_fac p ⟨0, 1⟩ ⟨p.im + q0, -q0⟩ hp
      · ext <;> simp <;> omega
      · exact hnp
      · simp [QuadraticAlgebra.norm]
    have hsum : p.re % 3 + p.im ≠ 3 := by
      intro hsum
      apply hcontra_fac p ⟨1, -1⟩ ⟨-p.im, q0 + 1⟩ hp
      · ext <;> simp <;> omega
      · exact hnp
      · simp [QuadraticAlgebra.norm]
    omega
  intro a
  constructor
  · rintro ⟨p, q, r, hp, hq, hr, hpre, hpim, hqre, hqim, hrre, hrim, hsum⟩
    have hre : p.re + q.re + r.re = a := by
      simpa using congrArg QuadraticAlgebra.re hsum
    have him : p.im + q.im + r.im = 3 := by
      simpa using congrArg QuadraticAlgebra.im hsum
    have hp1 : p.im = 1 := by omega
    have hq1 : q.im = 1 := by omega
    have hr1 : r.im = 1 := by omega
    have hpmod := hstep p hp hpre (Or.inl hp1)
    have hqmod := hstep q hq hqre (Or.inl hq1)
    have hrmod := hstep r hr hrre (Or.inl hr1)
    omega
  · rintro ⟨p, q, r, hp, hq, hr, hpre, hpim, hqre, hqim, hrre, hrim, hsum⟩
    have hre : p.re + q.re + r.re = a := by
      simpa using congrArg QuadraticAlgebra.re hsum
    have him : p.im + q.im + r.im = 4 := by
      simpa using congrArg QuadraticAlgebra.im hsum
    have hp12 : p.im = 1 ∨ p.im = 2 := by omega
    have hq12 : q.im = 1 ∨ q.im = 2 := by omega
    have hr12 : r.im = 1 ∨ r.im = 2 := by omega
    have hpmod := hstep p hp hpre hp12
    have hqmod := hstep q hq hqre hq12
    have hrmod := hstep r hr hrre hr12
    omega
