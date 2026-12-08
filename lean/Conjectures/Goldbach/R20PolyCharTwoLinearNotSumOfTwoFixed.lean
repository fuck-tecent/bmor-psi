import Mathlib

theorem Conjectures.Goldbach.R20PolyCharTwoLinearNotSumOfTwoFixed :
  ∀ (b : ZMod 2), ¬ ∃ g h : Polynomial (ZMod 2), Irreducible g ∧ Irreducible h ∧ Polynomial.X + Polynomial.C b = g + h
:= by
  intro b
  rintro ⟨g, h, hg, hh, heq⟩
  -- elementary facts about ZMod 2
  have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hcancel : ∀ c : ZMod 2, (1 : ZMod 2) + c = 0 → c = 1 := by decide
  have hchar : ∀ c c' : ZMod 2, (1 + c) + (1 + c') = c + c' := by decide
  have hne10 : (1 : ZMod 2) ≠ 0 := by decide
  -- no irreducible constant
  have hdeg0 : ∀ p : Polynomial (ZMod 2), Irreducible p → p.natDegree ≠ 0 := by
    intro p hp hp0
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
    rcases eq_or_ne (p.coeff 0) 0 with hc | hc
    · rw [hpC, hc, Polynomial.C_0] at hp
      exact hp.ne_zero rfl
    · have hc1 : p.coeff 0 = 1 := hone _ hc
      have hu : IsUnit p := by rw [hpC, hc1, Polynomial.C_1]; exact isUnit_one
      exact hp.not_isUnit hu
  -- a degree one polynomial is X + C (coeff 0)
  have hform : ∀ p : Polynomial (ZMod 2), p.natDegree = 1 →
      p = Polynomial.X + Polynomial.C (p.coeff 0) := by
    intro p hp1
    have hc : p.coeff 1 = 1 := by
      have hne : p ≠ 0 := by rintro rfl; simp at hp1
      have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      rw [hp1] at hlead
      exact hone _ hlead
    calc p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
      _ = Polynomial.X + Polynomial.C (p.coeff 0) := by rw [hc, Polynomial.C_1, one_mul]
  -- a degree one factor of an irreducible is itself of degree one
  have hdvd1 : ∀ p q : Polynomial (ZMod 2), Irreducible p → q ∣ p → q.natDegree = 1 →
      p.natDegree = 1 := by
    intro p q hp hdvd hq1
    obtain ⟨r, rfl⟩ := hdvd
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq1
    rcases hp.isUnit_or_isUnit (rfl : q * r = q * r) with hu | hu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have hr0 : r ≠ 0 := hu.ne_zero
      have hrdeg : r.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_mul hq0 hr0, hq1, hrdeg]
  -- classification of irreducible polynomials over ZMod 2
  have hcls : ∀ p : Polynomial (ZMod 2), Irreducible p →
      p = Polynomial.X ∨ p = Polynomial.X + 1 ∨ (p.eval 0 = 1 ∧ p.eval 1 = 1) := by
    intro p hp
    rcases eq_or_ne (p.coeff 0) 0 with h0 | h0
    · left
      have hX : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr h0
      have hp1 : p.natDegree = 1 := hdvd1 p Polynomial.X hp hX Polynomial.natDegree_X
      rw [hform p hp1, h0, Polynomial.C_0, add_zero]
    · have he0 : p.eval 0 = 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero]
        exact hone _ h0
      rcases eq_or_ne (p.eval 1) 0 with h1 | h1
      · right; left
        have hdvd : Polynomial.X - Polynomial.C 1 ∣ p := Polynomial.dvd_iff_isRoot.mpr h1
        have hp1 : p.natDegree = 1 := hdvd1 p _ hp hdvd (Polynomial.natDegree_X_sub_C 1)
        have hpf : p = Polynomial.X + Polynomial.C (p.coeff 0) := hform p hp1
        have hc0 : p.coeff 0 = 1 := by
          rw [hpf, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h1
          exact hcancel _ h1
        rw [hpf, hc0, Polynomial.C_1]
      · right; right
        exact ⟨he0, hone _ h1⟩
  -- irreducible of degree at least two evaluates to one at both points
  have heval : ∀ p : Polynomial (ZMod 2), Irreducible p → 2 ≤ p.natDegree →
      p.eval 0 = 1 ∧ p.eval 1 = 1 := by
    intro p hp hp2
    have hxdeg : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by
      rw [← Polynomial.C_1]
      exact Polynomial.natDegree_X_add_C 1
    rcases hcls p hp with hX | hX1 | hgood
    · rw [hX, Polynomial.natDegree_X] at hp2; omega
    · rw [hX1, hxdeg] at hp2; omega
    · exact hgood
  -- the sum has degree one
  have hsum : (g + h).natDegree = 1 := by
    rw [← heq]
    exact Polynomial.natDegree_X_add_C b
  -- evaluations of the identity
  have e0 : b = g.eval 0 + h.eval 0 := by
    have := congrArg (Polynomial.eval 0) heq
    simpa using this
  have e1 : 1 + b = g.eval 1 + h.eval 1 := by
    have := congrArg (Polynomial.eval 1) heq
    simpa using this
  have hg0 : g.natDegree ≠ 0 := hdeg0 g hg
  have hh0 : h.natDegree ≠ 0 := hdeg0 h hh
  rcases eq_or_ne g.natDegree 1 with hg1 | hg1
  · rcases eq_or_ne h.natDegree 1 with hh1 | hh1
    · -- both linear: 1 + b = b
      have hgf : g = Polynomial.X + Polynomial.C (g.coeff 0) := hform g hg1
      have hhf : h = Polynomial.X + Polynomial.C (h.coeff 0) := hform h hh1
      have f0 : b = g.coeff 0 + h.coeff 0 := by
        rw [hgf, hhf] at e0
        simpa using e0
      have f1 : (1 : ZMod 2) + b = (1 + g.coeff 0) + (1 + h.coeff 0) := by
        rw [hgf, hhf] at e1
        simpa using e1
      have hfin : (1 : ZMod 2) + b = b := by
        rw [f1, hchar (g.coeff 0) (h.coeff 0)]
        exact f0.symm
      have h1z : (1 : ZMod 2) = 0 := by
        have hbb : (1 : ZMod 2) + b = 0 + b := by rw [hfin, zero_add]
        exact add_right_cancel hbb
      exact hne10 h1z
    · -- g linear, h of degree at least two
      have hh2 : 2 ≤ h.natDegree := by omega
      have hlt : g.natDegree < h.natDegree := by omega
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt] at hsum
      omega
  · rcases eq_or_ne h.natDegree 1 with hh1 | hh1
    · -- h linear, g of degree at least two
      have hg2 : 2 ≤ g.natDegree := by omega
      have hlt : h.natDegree < g.natDegree := by omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt] at hsum
      omega
    · -- both of degree at least two: evaluations give 1 = 0
      have hg2 : 2 ≤ g.natDegree := by omega
      have hh2 : 2 ≤ h.natDegree := by omega
      obtain ⟨hge0, hge1⟩ := heval g hg hg2
      obtain ⟨hhe0, hhe1⟩ := heval h hh hh2
      rw [hge0, hhe0] at e0
      rw [hge1, hhe1] at e1
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11] at e0 e1
      rw [e0, add_zero] at e1
      exact hne10 e1
