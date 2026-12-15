import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Finite weighted congruence and the balance identity in Bala’s supercongruence argument.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_p3r3_supercongruences.md
-/

namespace BalancedSum

variable {ι : Type*}

/-! ### Auxiliary lemmas -/

/-- Multiplication of the dividend by a fixed integer preserves divisibility. -/
private theorem dvd_mul_left' {a b c : ℤ} (h : a ∣ b) : a ∣ c * b := by
  obtain ⟨k, hk⟩ := h
  refine ⟨c * k, ?_⟩
  rw [hk]
  ring

/-- `Finset.sum` distributes over pointwise subtraction. -/
private theorem sum_sub (s : Finset ι) (f g : ι → ℤ) :
    (∑ i ∈ s, (f i - g i)) = (∑ i ∈ s, f i) - (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih]
      ring

/-- A finite sum of pointwise congruences is again a congruence.  The proof
goes through the divisibility characterisation `Int.modEq_iff_dvd`, so that
no rewriting inside `Int.ModEq` is needed. -/
private theorem sum_modEq (s : Finset ι) (f g : ι → ℤ) (n : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD n] := by
  classical
  have h' : n ∣ (∑ i ∈ s, g i) - (∑ i ∈ s, f i) := by
    have h1 : ∀ i ∈ s, n ∣ g i - f i := by
      intro i hi
      exact (h i hi).dvd
    have h2 : n ∣ ∑ i ∈ s, (g i - f i) := Finset.dvd_sum h1
    rw [← sum_sub s g f]
    exact h2
  exact Int.modEq_iff_dvd.2 h'

/-! ### The elimination step -/

/-- **Elimination step (algebraic part of Bala's Theorem 1).**

Let `s` be a finite index set and let `m, n, t` be arbitrary integers (no
positivity is required).  Suppose that

* `m ∣ t`;
* `∑ i ∈ s, e i * w i * x₀ i = 0` (the balance condition);
* `x₁ i ≡ x₀ i [ZMOD n]` for every `i ∈ s`;
* `x₂ i - x₁ i ≡ t * w i * x₁ i [ZMOD m * n]` for every `i ∈ s`.

Then

`∑ i ∈ s, e i * x₂ i ≡ ∑ i ∈ s, e i * x₁ i [ZMOD m * n]`.

All analytic hypotheses of the original proof are parameters here. -/
theorem balanced_sum_congr (s : Finset ι) (m n t : ℤ) (e w x₀ x₁ x₂ : ι → ℤ)
    (ht : m ∣ t)
    (hbal : (∑ i ∈ s, e i * w i * x₀ i) = 0)
    (hx₁ : ∀ i ∈ s, x₁ i ≡ x₀ i [ZMOD n])
    (hx₂ : ∀ i ∈ s, x₂ i - x₁ i ≡ t * w i * x₁ i [ZMOD m * n]) :
    (∑ i ∈ s, e i * x₂ i) ≡ (∑ i ∈ s, e i * x₁ i) [ZMOD m * n] := by
  classical
  -- **Step 1.** The balance condition transfers from `x₀` to `x₁` modulo `n`.
  have hS : (∑ i ∈ s, (e i * w i) * x₁ i) ≡ 0 [ZMOD n] := by
    have hstep : ∀ i ∈ s, (e i * w i) * x₁ i ≡ (e i * w i) * x₀ i [ZMOD n] := by
      intro i hi
      exact (hx₁ i hi).mul_left (e i * w i)
    have h1 : (∑ i ∈ s, (e i * w i) * x₁ i) ≡ (∑ i ∈ s, (e i * w i) * x₀ i) [ZMOD n] :=
      sum_modEq s _ _ n hstep
    have h0 : (∑ i ∈ s, (e i * w i) * x₀ i) ≡ 0 [ZMOD n] := by
      rw [Int.modEq_iff_dvd, hbal]
      exact ⟨0, by ring⟩
    exact h1.trans h0
  -- **Step 2.** `n` divides the transferred balance sum.
  have hdivS : n ∣ (∑ i ∈ s, (e i * w i) * x₁ i) := Int.modEq_zero_iff_dvd.mp hS
  -- **Step 3.** `m * n` divides `t` times that sum.
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb⟩ := hdivS
  have hdivTS : m * n ∣ t * (∑ i ∈ s, (e i * w i) * x₁ i) := by
    refine ⟨a * b, ?_⟩
    rw [ha, hb]
    ring
  -- **Step 4.** The transfer identity at level `x₂`, summed over `s`.
  have hdiv2 : ∀ i ∈ s, m * n ∣ (t * w i) * x₁ i - (x₂ i - x₁ i) := by
    intro i hi
    exact (hx₂ i hi).dvd
  have hdivU : m * n ∣ (∑ i ∈ s, e i * ((t * w i) * x₁ i - (x₂ i - x₁ i))) := by
    refine Finset.dvd_sum ?_
    intro i hi
    exact dvd_mul_left' (hdiv2 i hi)
  -- **Step 5.** Rewriting of the transfer sum.
  have hS' : (∑ i ∈ s, e i * ((t * w i) * x₁ i))
      = t * (∑ i ∈ s, (e i * w i) * x₁ i) := by
    calc
      (∑ i ∈ s, e i * ((t * w i) * x₁ i)) = ∑ i ∈ s, t * ((e i * w i) * x₁ i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = t * (∑ i ∈ s, (e i * w i) * x₁ i) := (Finset.mul_sum _ _ _).symm
  have hPQ : (∑ i ∈ s, e i * (x₂ i - x₁ i))
      = (∑ i ∈ s, e i * x₂ i) - (∑ i ∈ s, e i * x₁ i) := by
    calc
      (∑ i ∈ s, e i * (x₂ i - x₁ i)) = ∑ i ∈ s, (e i * x₂ i - e i * x₁ i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i ∈ s, e i * x₂ i) - (∑ i ∈ s, e i * x₁ i) := sum_sub s _ _
  have hU : (∑ i ∈ s, e i * ((t * w i) * x₁ i - (x₂ i - x₁ i)))
      = t * (∑ i ∈ s, (e i * w i) * x₁ i)
        - ((∑ i ∈ s, e i * x₂ i) - (∑ i ∈ s, e i * x₁ i)) := by
    calc
      (∑ i ∈ s, e i * ((t * w i) * x₁ i - (x₂ i - x₁ i)))
          = ∑ i ∈ s, (e i * ((t * w i) * x₁ i) - e i * (x₂ i - x₁ i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i ∈ s, e i * ((t * w i) * x₁ i)) - (∑ i ∈ s, e i * (x₂ i - x₁ i)) :=
            sum_sub s _ _
      _ = t * (∑ i ∈ s, (e i * w i) * x₁ i)
          - ((∑ i ∈ s, e i * x₂ i) - (∑ i ∈ s, e i * x₁ i)) := by
        rw [hS', hPQ]
  -- **Step 6.** The transfer sum minus `t * S` is the difference of the two
  -- levels, and `m * n` divides it.
  have hcomb : m * n ∣ (∑ i ∈ s, e i * ((t * w i) * x₁ i - (x₂ i - x₁ i)))
      - t * (∑ i ∈ s, (e i * w i) * x₁ i) := Int.dvd_sub hdivU hdivTS
  have hdiff : (∑ i ∈ s, e i * ((t * w i) * x₁ i - (x₂ i - x₁ i)))
      - t * (∑ i ∈ s, (e i * w i) * x₁ i)
      = (∑ i ∈ s, e i * x₁ i) - (∑ i ∈ s, e i * x₂ i) := by
    rw [hU]
    ring
  obtain ⟨c, hc⟩ := hcomb
  have hfinal : m * n ∣ (∑ i ∈ s, e i * x₁ i) - (∑ i ∈ s, e i * x₂ i) := by
    refine ⟨c, ?_⟩
    rw [← hdiff]
    exact hc
  exact Int.modEq_iff_dvd.2 hfinal

/-- **The elimination step for Bala's weight `w i = a i * b i * (a i - b i)`.**

This is the shape used upstream: the family consists of the binomial
coefficients `C(a i n, b i n)`, the weight `w i` is the cubic weight
`a i * b i * (a i - b i)`, `m = p^(3r)`, `n = p^3` and `t` is an integer
representative of the first cubic coefficient `d₃ p^(3(r-1))`. -/
theorem balanced_sum_congr_bala (s : Finset ι) (m n t : ℤ) (e a b x₀ x₁ x₂ : ι → ℤ)
    (ht : m ∣ t)
    (hbal : (∑ i ∈ s, e i * (a i * b i * (a i - b i)) * x₀ i) = 0)
    (hx₁ : ∀ i ∈ s, x₁ i ≡ x₀ i [ZMOD n])
    (hx₂ : ∀ i ∈ s, x₂ i - x₁ i ≡ t * (a i * b i * (a i - b i)) * x₁ i [ZMOD m * n]) :
    (∑ i ∈ s, e i * x₂ i) ≡ (∑ i ∈ s, e i * x₁ i) [ZMOD m * n] :=
  balanced_sum_congr s m n t e (fun i => a i * b i * (a i - b i)) x₀ x₁ x₂ ht hbal hx₁ hx₂

/-! ### The balance identity of Bala's family -/

/-- **The natural-number balance identity.**

For `k ≤ m`,

`C(m+2,k+1)·(k+1)·(m-k+1) = (m+2)(m+1)·C(m,k)`.

This is the balance condition of the Bala family `u_{m,k}`: the two terms of
`u_{m,k}(n) = C((m+2)n,(k+1)n) - C(m,k)·C((m+2)n,n)` carry the cubic weight
`(m+2)(k+1)(m-k+1)` and `(m+2)·1·(m+1)` respectively, and this identity says
that the two weighted binomial coefficients coincide. -/
theorem choose_balance (m k : ℕ) (hk : k ≤ m) :
    (m + 2).choose (k + 1) * (k + 1) * (m - k + 1) = (m + 2) * (m + 1) * m.choose k := by
  have h1 : (m + 2) * (m + 1).choose k = (m + 2).choose (k + 1) * (k + 1) := by
    have h := Nat.add_one_mul_choose_eq (m + 1) k
    rw [show m + 1 + 1 = m + 2 by omega] at h
    exact h
  have h2 : m.choose k * (m + 1) = (m + 1).choose k * (m + 1 - k) :=
    Nat.choose_mul_succ_eq m k
  have h3 : m + 1 - k = m - k + 1 := by omega
  calc
    (m + 2).choose (k + 1) * (k + 1) * (m - k + 1)
        = ((m + 2) * (m + 1).choose k) * (m - k + 1) := by rw [h1]
    _ = (m + 2) * ((m + 1).choose k * (m - k + 1)) := by ring
    _ = (m + 2) * (m.choose k * (m + 1)) := by rw [← h3, h2.symm]
    _ = (m + 2) * (m + 1) * m.choose k := by ring

/-- **The two balance terms of Bala's family coincide.**

For `k ≤ m`,

`C(m+2,k+1)·(m+2)(k+1)(m-k+1) = C(m,k)·(m+2)·(m+2)·1·(m+1)`,

which is the balance condition `∑ e i φ₃(a i,b i) C(a i,b i) = 0` for the
two-term family `u_{m,k}` (here `e = 1` and `e = -C(m,k)`). -/
theorem choose_balance_terms (m k : ℕ) (hk : k ≤ m) :
    (m + 2).choose (k + 1) * (m + 2) * (k + 1) * (m - k + 1)
      = m.choose k * (m + 2) * (m + 2) * 1 * (m + 1) := by
  have h := choose_balance m k hk
  calc
    (m + 2).choose (k + 1) * (m + 2) * (k + 1) * (m - k + 1)
        = (m + 2) * ((m + 2).choose (k + 1) * (k + 1) * (m - k + 1)) := by ring
    _ = (m + 2) * ((m + 2) * (m + 1) * m.choose k) := by rw [h]
    _ = m.choose k * (m + 2) * (m + 2) * 1 * (m + 1) := by ring

end BalancedSum
