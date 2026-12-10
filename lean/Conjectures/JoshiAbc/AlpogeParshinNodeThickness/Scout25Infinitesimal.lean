import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.Tactic.Ring

namespace GoldbachNode

open Polynomial

variable (k : Type*) [Field k]

noncomputable abbrev truncIdeal (n : ℕ) : Ideal (Polynomial k) := Ideal.span {(X : Polynomial k) ^ n}
noncomputable abbrev Trunc (n : ℕ) := Polynomial k ⧸ truncIdeal k n

theorem truncIdeal_antitone {n m : ℕ} (h : n ≤ m) : truncIdeal k m ≤ truncIdeal k n := by
  apply Ideal.span_le.mpr
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  exact Ideal.mem_span_singleton.mpr (pow_dvd_pow X h)

noncomputable abbrev truncate {m n : ℕ} (h : n ≤ m) : Trunc k m →+* Trunc k n :=
  Ideal.Quotient.factor (truncIdeal_antitone k h)

noncomputable abbrev eps (n : ℕ) : Trunc k n := Ideal.Quotient.mk _ X

/-- No two lifts of epsilon modulo its square have product zero modulo its cube. -/
theorem lifts_mul_ne_zero {x y : Trunc k 3}
    (hx : truncate k (by decide : 2 ≤ 3) x = eps k 2)
    (hy : truncate k (by decide : 2 ≤ 3) y = eps k 2) : x * y ≠ 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  have congruence (p : Polynomial k)
      (hp : Ideal.Quotient.mk (truncIdeal k 2) p = eps k 2) :
      ∃ a : Polynomial k, p = X * (1 + X * a) := by
    have hm : p - X ∈ truncIdeal k 2 := Ideal.Quotient.eq.mp hp
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hm
    refine ⟨a, ?_⟩
    calc
      p = (p - X) + X := (sub_add_cancel _ _).symm
      _ = X * (1 + X * a) := by rw [ha]; ring
  obtain ⟨a, rfl⟩ := congruence f hx
  obtain ⟨b, rfl⟩ := congruence g hy
  intro h
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp h
  have hcancel : (X : Polynomial k) ^ 2 * ((1 + X * a) * (1 + X * b)) = X ^ 2 * (X * v) :=
    calc
      _ = X * (1 + X * a) * (X * (1 + X * b)) := by ring
      _ = X ^ 3 * v := hv
      _ = _ := by ring
  have hh := mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := k))) hcancel
  have ht := congrArg (Polynomial.eval (0 : k)) hh
  simpa using ht

end GoldbachNode

