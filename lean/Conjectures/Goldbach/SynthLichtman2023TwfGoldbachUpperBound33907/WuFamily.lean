import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0

Three marked prime factors and an ordered list of residual primes.
The first two marks are the two least factors. The third may be any
other factor in the marked interval. This is the positive correction
in the first double sieve inequality of Jie Wu.
-/

namespace WuChen

open Finset
open scoped Classical

noncomputable section

def a : ℝ := 2445/10000
def b : ℝ := 152/1000
def D : ℝ := 58245/100000

abbrev Family (k : ℕ) := ℕ × ℕ × ℕ × (Fin k → ℕ)

def prod {k : ℕ} (t : Family k) : ℕ :=
  t.1 * t.2.1 * t.2.2.1 * (∏ i, t.2.2.2 i)

def Good (N x y z : ℕ) {k : ℕ} (w : Fin k → ℕ) : Prop :=
  x.Prime ∧ y.Prime ∧ z.Prime ∧ (N : ℝ)^b ≤ x ∧ x < y ∧ y < z ∧ (z : ℝ) < (N : ℝ)^a ∧
  (∀ i, (w i).Prime ∧ y < w i) ∧ x*y*z*(∏ i, w i) < N

def pool (k N : ℕ) : Finset (Family k) :=
  ((range N) ×ˢ ((range N) ×ˢ ((range N) ×ˢ
    (Fintype.piFinset fun _ : Fin k => range N)))).filter
      fun t => Good N t.1 t.2.1 t.2.2.1 t.2.2.2

def Belt (N x y z : ℕ) : Prop :=
  (N : ℝ)^(209/1000 : ℝ) ≤ x ∧ (x : ℝ) ≤ (N : ℝ)^(225/1000 : ℝ) ∧
  (N : ℝ)^(216/1000 : ℝ) ≤ y ∧ (y : ℝ) ≤ (N : ℝ)^(225/1000 : ℝ) ∧
  (N : ℝ)^(216/1000 : ℝ) ≤ z ∧ (z : ℝ) ≤ (N : ℝ)^(233/1000 : ℝ) ∧
  ((x*y*z : ℕ) : ℝ) ≤ (N : ℝ)^(676/1000 : ℝ)

def narrow (N : ℕ) : Finset (Family 1) :=
  (pool 1 N).filter fun t => Belt N t.1 t.2.1 t.2.2.1

def switched (k N : ℕ) : Finset (Family k) :=
  (pool k N).filter fun t => (N - prod t).Prime

end
end WuChen
