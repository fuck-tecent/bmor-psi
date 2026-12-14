import Mathlib

/-
Mathematical source: Changlong Du, OurGoldbachProofs/char2-twin-primes-goldbach
at 2e6d1e78af486f51b2bc631ca56333f2388afceb,
lean/SuperPolyChar2/Part63EulerRelative.lean.
Source declaration: SuperPolyChar2.Part63.EulerRelative.hit_at_two.
Destination: Conjectures.Goldbach.C2portBinary.
Independent proof from the frozen statement: factor the cardinality power
and use the finite-field power identity instead of enumerating the field.
Upstream: MIT, copyright 2026 Changlong Du. Mathlib4: Apache-2.0.
Only the public Mathlib lemmas are used here; no upstream code is copied.
-/

open Polynomial

theorem Conjectures.Goldbach.C2portBinary : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let A := fun h : Polynomial K => (Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h)
    ∀ h P : Polynomial K, P.Monic → Irreducible P → A h → Fintype.card K ^ P.natDegree = 2 → P ∣ h) := by
  classical
  intro K _ _ _ _q A h P hmon hP hA hN
  have htwo : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hP.natDegree_pos.ne'
  have hcard_dvd : Fintype.card K ∣ 2 := by
    rw [← hN, hd, pow_succ]
    exact dvd_mul_left _ _
  have hq : Fintype.card K = 2 :=
    le_antisymm (Nat.le_of_dvd (by decide) hcard_dvd) htwo
  have hdegree : P.natDegree = 1 := by
    apply (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective
    change (2 : ℕ)^P.natDegree = 2^1
    simpa only [hq, pow_one] using hN
  let a := P.coeff 0
  have hfinite := FiniteField.pow_card a
  rw [hq] at hfinite
  have hsplit : a * (a - 1) = 0 := by
    rw [show a * (a - 1) = a^2 - a by ring, hfinite, sub_self]
  have hlinear : P = (X : K[X]) + C a := hmon.eq_X_add_C hdegree
  have hdiv : P ∣ (X : K[X]) * (X + 1) := by
    rw [hlinear]
    cases mul_eq_zero.mp hsplit with
    | inl ha => simpa only [ha, C_0, add_zero] using dvd_mul_right (X : K[X]) (X + 1)
    | inr ha =>
      rw [sub_eq_zero.mp ha, C_1]
      exact dvd_mul_left _ _
  exact hdiv.trans (hA hq)
