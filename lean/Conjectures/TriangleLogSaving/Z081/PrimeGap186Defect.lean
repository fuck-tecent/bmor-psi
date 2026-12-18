import Mathlib

namespace Physical186.DotTail

open Polynomial

variable {R : Type*} [CommRing R]

structure Terms (R : Type*) [CommRing R] where
  base : R[X]
  first : R[X]
  second : R[X]

noncomputable def Terms.push (a h : R[X]) (t : Terms R) : Terms R :=
  ⟨a * t.base, a * t.first + h * t.base, a * t.second + h * t.first⟩

noncomputable def terms : List (R[X] × R[X]) → Terms R :=
  List.foldr (fun row acc => acc.push row.1 row.2) ⟨1, 0, 0⟩

theorem terms_base (rows : List (R[X] × R[X])) :
    (terms rows).base = (rows.map Prod.fst).prod := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    change row.1 * (terms rest).base = row.1 * (rest.map Prod.fst).prod
    rw [ih]

theorem terms_expansion (rows : List (R[X] × R[X])) (z : R[X]) :
    ∃ E : R[X], (rows.map (fun (a, h) => a - z * h)).prod =
      (terms rows).base - z * (terms rows).first +
        z^2 * (terms rows).second + z^3 * E := by
  induction rows with
  | nil => exact ⟨0, by simp [terms]⟩
  | cons row rest ih =>
    obtain ⟨E, he⟩ := ih
    refine ⟨(row.1 - z * row.2) * E - row.2 * (terms rest).second, ?_⟩
    simp only [List.map_cons, List.prod_cons, he, terms, List.foldr_cons, Terms.push]
    ring

theorem coeff_difference (rows : List (R[X] × R[X])) {c r : ℕ} (hr : r < 3*c) :
    ((rows.map Prod.fst).prod).coeff r -
      ((rows.map (fun (row : R[X] × R[X]) => row.1 - X^c * row.2)).prod).coeff r =
    (if c ≤ r then (terms rows).first.coeff (r-c) else 0) -
      (if 2*c ≤ r then (terms rows).second.coeff (r-2*c) else 0) := by
  obtain ⟨E, he⟩ := terms_expansion rows (X^c)
  rw [he, terms_base, coeff_add, coeff_add, coeff_sub,
    ← pow_mul, ← pow_mul, Nat.mul_comm c 2, Nat.mul_comm c 3,
    coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul',
    ite_eq_right hr.not_ge, add_zero]
  ring

end Physical186.DotTail
