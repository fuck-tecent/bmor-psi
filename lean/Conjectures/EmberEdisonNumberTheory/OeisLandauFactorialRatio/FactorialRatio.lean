import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Landau's sufficient criterion for factorial ratios, in exact integer form

Fix finite index types `ι` and `κ` and families `a : ι → ℕ` (numerator parameters) and
`b : κ → ℕ` (denominator parameters).  All divisions below are natural-number divisions, so
`c * n / q` is `⌊c·n/q⌋`.

The file provides two kinds of results.

* **Valuation formulas** (Legendre's formula for a finite family of factorials):
  `factorization_prod_factorial` and `factorization_prod_factorial_sup` compute the exponent of a
  prime `p` in `∏ j, (a j * n)!` as a finite double sum of floors, and
  `factorization_list_prod_factorial` is the same formula for a `List ℕ` of parameters.

* **Integrality (divisibility) theorems** (Landau's criterion):
  `dvd_prod_factorial_of_floor_sum_le` shows that if for every `n : ℕ` and every `q : ℕ` with
  `0 < q` the floor difference `∑ i, (b i * n) / q ≤ ∑ j, (a j * n) / q` is nonnegative, then
  `∏ i, (b i * n)! ∣ ∏ j, (a j * n)!` for every `n : ℕ`.  The variant
  `dvd_prod_factorial_of_balanced` assumes the balance `∑ j, a j = ∑ i, b i` and only requires
  the floor inequality for the residues `m < q`.

Quantifiers and boundaries:

* `n` ranges over all natural numbers, including `n = 0` (where both sides are `1`).
* `q` ranges over all positive natural numbers; `q = 0` is excluded by the hypothesis `0 < q`.
* The parameters `a j`, `b i` may be arbitrary natural numbers; positivity is not needed for the
  proofs, and empty index types are allowed.
* A parameter may occur several times: use `Fin m` with a non-injective family, or the `List ℕ`
  versions, when multiplicities matter.
-/

namespace FactorialRatio

/-! ### Valuation formulas -/

/-- **Legendre's formula for a finite family of factorials.**

For every finite index type `ι`, every family `a : ι → ℕ`, every prime `p` and all natural
numbers `n`, `B` such that `Nat.log p (a j * n) < B` for every `j : ι`, the exponent of `p` in
`∏ j, (a j * n)!` is

`∑ i ∈ Finset.Ico 1 B, ∑ j, (a j * n) / p ^ i`.

The bound `B` is any natural number strictly larger than all base-`p` logarithms of the
arguments `a j * n`; `factorization_prod_factorial_sup` removes this side condition. -/
theorem factorization_prod_factorial {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime)
    (a : ι → ℕ) (n B : ℕ) (hB : ∀ j, Nat.log p (a j * n) < B) :
    (∏ j, (a j * n).factorial).factorization p =
      ∑ i ∈ Finset.Ico 1 B, ∑ j, a j * n / p ^ i := by
  rw [Nat.factorization_prod_apply (fun j _ => Nat.factorial_ne_zero (a j * n))]
  have hfac : ∀ j, ((a j * n).factorial).factorization p =
      ∑ i ∈ Finset.Ico 1 B, a j * n / p ^ i := fun j => Nat.factorization_factorial hp (hB j)
  simp_rw [hfac]
  rw [Finset.sum_comm]

/-- **Legendre's formula for a finite family of factorials, with an explicit bound.**

For every finite index type `ι`, every family `a : ι → ℕ`, every prime `p` and every `n : ℕ`,
the exponent of `p` in `∏ j, (a j * n)!` is

`∑ i ∈ Finset.Ico 1 (Finset.univ.sup (fun j => Nat.log p (a j * n)) + 1), ∑ j, (a j * n) / p ^ i`.

There is no side condition. -/
theorem factorization_prod_factorial_sup {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime)
    (a : ι → ℕ) (n : ℕ) :
    (∏ j, (a j * n).factorial).factorization p =
      ∑ i ∈ Finset.Ico 1 (Finset.univ.sup (fun j => Nat.log p (a j * n)) + 1),
        ∑ j, a j * n / p ^ i :=
  factorization_prod_factorial hp a n _ fun j =>
    Nat.lt_succ_of_le
      (Finset.le_sup (s := Finset.univ) (f := fun k => Nat.log p (a k * n)) (Finset.mem_univ j))

/-! ### Landau's sufficient criterion -/

/-- **Landau's criterion in prime-power form.**

Let `ι` and `κ` be finite index types and let `a : ι → ℕ`, `b : κ → ℕ` be families of natural
numbers.  Suppose that for every prime `p`, every `i : ℕ` with `0 < i` and every `m : ℕ`,

`∑ k, (b k * m) / p ^ i ≤ ∑ j, (a j * m) / p ^ i`.

Then for every `n : ℕ`,

`∏ i, (b i * n)! ∣ ∏ j, (a j * n)!`. -/
theorem dvd_prod_factorial_of_prime_pow_floor_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (b : κ → ℕ)
    (h : ∀ (p i m : ℕ), p.Prime → 0 < i →
      (∑ k, b k * m / p ^ i) ≤ ∑ j, a j * m / p ^ i) (n : ℕ) :
    (∏ i, (b i * n).factorial) ∣ ∏ j, (a j * n).factorial := by
  refine (Nat.factorization_le_iff_dvd ?_ ?_).mp ?_
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero _
  · rw [Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    · let B := max (Finset.univ.sup (fun j => Nat.log p (a j * n)))
        (Finset.univ.sup (fun i => Nat.log p (b i * n))) + 1
      have hBa : ∀ j, Nat.log p (a j * n) < B := fun j =>
        Nat.lt_succ_of_le (le_trans
          (Finset.le_sup (s := Finset.univ) (f := fun k => Nat.log p (a k * n)) (Finset.mem_univ j))
          (Nat.le_max_left _ _))
      have hBb : ∀ i, Nat.log p (b i * n) < B := fun i =>
        Nat.lt_succ_of_le (le_trans
          (le_trans
            (Finset.le_sup (s := Finset.univ) (f := fun k => Nat.log p (b k * n)) (Finset.mem_univ i))
            (Nat.le_max_right _ _))
          (Nat.le_refl _))
      rw [factorization_prod_factorial hp b n B hBb, factorization_prod_factorial hp a n B hBa]
      exact Finset.sum_le_sum fun i hi =>
        h p i n hp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Finset.mem_Ico.mp hi).1)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Landau's sufficient criterion for factorial ratios.**

Let `ι` and `κ` be finite index types and let `a : ι → ℕ`, `b : κ → ℕ` be families of natural
numbers.  Suppose that for every `m : ℕ` and every `q : ℕ` with `0 < q`,

`∑ i, (b i * m) / q ≤ ∑ j, (a j * m) / q`.

Then for every `n : ℕ`,

`∏ i, (b i * n)! ∣ ∏ j, (a j * n)!`.

The parameters need not be positive and the index types may be empty. -/
theorem dvd_prod_factorial_of_floor_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (b : κ → ℕ)
    (h : ∀ (m q : ℕ), 0 < q → (∑ i, b i * m / q) ≤ ∑ j, a j * m / q) (n : ℕ) :
    (∏ i, (b i * n).factorial) ∣ ∏ j, (a j * n).factorial :=
  dvd_prod_factorial_of_prime_pow_floor_sum_le a b
    (fun p i m hp _ => h m (p ^ i) (Nat.pow_pos (a := p) (n := i) (Nat.Prime.pos hp))) n

/-- `dvd_prod_factorial_of_floor_sum_le` for explicitly indexed families: for all `m, k : ℕ`,
all `a : Fin m → ℕ`, all `b : Fin k → ℕ`, if for every `n : ℕ` and every `q : ℕ` with `0 < q`,
`∑ i, (b i * n) / q ≤ ∑ j, (a j * n) / q`, then for every `n : ℕ`,
`∏ i, (b i * n)! ∣ ∏ j, (a j * n)!`. -/
theorem dvd_prod_factorial_of_floor_sum_le_fin {m k : ℕ} (a : Fin m → ℕ) (b : Fin k → ℕ)
    (h : ∀ (n q : ℕ), 0 < q → (∑ i, b i * n / q) ≤ ∑ j, a j * n / q) (n : ℕ) :
    (∏ i, (b i * n).factorial) ∣ ∏ j, (a j * n).factorial :=
  dvd_prod_factorial_of_floor_sum_le a b h n

/-! ### Balanced form: the floor sums on residue classes -/

/-- For every `c`, `m : ℕ` and every `q : ℕ` with `0 < q`,
`c * m / q = c * (m / q) + c * (m % q) / q`. -/
theorem mul_div_eq_mul_div_add_mod (c m q : ℕ) (hq : 0 < q) :
    c * m / q = c * (m / q) + c * (m % q) / q := by
  have hm : c * m = q * (c * (m / q)) + c * (m % q) := by
    calc
      c * m = c * (q * (m / q) + m % q) := congrArg (c * ·) (Nat.div_add_mod m q).symm
      _ = q * (c * (m / q)) + c * (m % q) := by
        rw [mul_add, Nat.mul_left_comm c q (m / q)]
  rw [hm, Nat.mul_add_div (m := q) (x := c * (m / q)) (y := c * (m % q)) hq]

/-- For every finite index type `ι`, every `a : ι → ℕ`, every `m : ℕ` and every `q : ℕ` with
`0 < q`, the floor sum at `m` splits into a multiple of the total weight and the floor sum at
the residue `m % q`:

`∑ j, (a j * m) / q = (∑ j, a j) * (m / q) + ∑ j, (a j * (m % q)) / q`. -/
theorem sum_mul_div_eq {ι : Type*} [Fintype ι] (a : ι → ℕ) (m q : ℕ) (hq : 0 < q) :
    (∑ j, a j * m / q) = (∑ j, a j) * (m / q) + ∑ j, a j * (m % q) / q := by
  have h1 : (∑ j, a j * m / q) = ∑ j, (a j * (m / q) + a j * (m % q) / q) :=
    Finset.sum_congr rfl fun j _ => mul_div_eq_mul_div_add_mod (a j) m q hq
  rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]

/-- Under the balance `∑ j, a j = ∑ i, b i`, the all-`n` form and the residue form of the floor
inequality are equivalent:

`(∀ m q : ℕ, 0 < q → ∑ i, (b i * m) / q ≤ ∑ j, (a j * m) / q) ↔`
`  (∀ q m : ℕ, 0 < q → m < q → ∑ i, (b i * m) / q ≤ ∑ j, (a j * m) / q)`. -/
theorem floor_sum_le_iff_of_balanced {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (b : κ → ℕ) (hbal : (∑ j, a j) = ∑ i, b i) :
    (∀ (m q : ℕ), 0 < q → (∑ i, b i * m / q) ≤ ∑ j, a j * m / q) ↔
      ∀ (q m : ℕ), 0 < q → m < q → (∑ i, b i * m / q) ≤ ∑ j, a j * m / q := by
  constructor
  · intro h q m hq hm
    exact h m q hq
  · intro h m q hq
    have hres : (∑ i, b i * (m % q) / q) ≤ ∑ j, a j * (m % q) / q :=
      h q (m % q) hq (Nat.mod_lt m hq)
    have hb : (∑ i, b i * m / q) = (∑ i, b i) * (m / q) + ∑ i, b i * (m % q) / q :=
      sum_mul_div_eq b m q hq
    have ha : (∑ j, a j * m / q) = (∑ j, a j) * (m / q) + ∑ j, a j * (m % q) / q :=
      sum_mul_div_eq a m q hq
    calc
      (∑ i, b i * m / q) = (∑ i, b i) * (m / q) + ∑ i, b i * (m % q) / q := hb
      _ ≤ (∑ i, b i) * (m / q) + ∑ j, a j * (m % q) / q :=
        Nat.add_le_add_left hres _
      _ = (∑ j, a j) * (m / q) + ∑ j, a j * (m % q) / q := by rw [← hbal]
      _ = ∑ j, a j * m / q := ha.symm

/-- **Landau's criterion in balanced form.**

Let `ι` and `κ` be finite index types and let `a : ι → ℕ`, `b : κ → ℕ` be families of natural
numbers with `∑ j, a j = ∑ i, b i`.  Suppose that for every `q : ℕ` with `0 < q` and every
residue `m : ℕ` with `m < q`,

`∑ i, (b i * m) / q ≤ ∑ j, (a j * m) / q`.

Then for every `n : ℕ`,

`∏ i, (b i * n)! ∣ ∏ j, (a j * n)!`. -/
theorem dvd_prod_factorial_of_balanced {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (b : κ → ℕ) (hbal : (∑ j, a j) = ∑ i, b i)
    (h : ∀ (q m : ℕ), 0 < q → m < q → (∑ i, b i * m / q) ≤ ∑ j, a j * m / q) (n : ℕ) :
    (∏ i, (b i * n).factorial) ∣ ∏ j, (a j * n).factorial :=
  dvd_prod_factorial_of_floor_sum_le a b ((floor_sum_le_iff_of_balanced a b hbal).mpr h) n

/-- `dvd_prod_factorial_of_balanced` for explicitly indexed families: for all `m, k : ℕ`, all
`a : Fin m → ℕ` and all `b : Fin k → ℕ` with `∑ j, a j = ∑ i, b i`, if for every `q : ℕ` with
`0 < q` and every `n : ℕ` with `n < q`, `∑ i, (b i * n) / q ≤ ∑ j, (a j * n) / q`, then for
every `n : ℕ`, `∏ i, (b i * n)! ∣ ∏ j, (a j * n)!`. -/
theorem dvd_prod_factorial_of_balanced_fin {m k : ℕ} (a : Fin m → ℕ) (b : Fin k → ℕ)
    (hbal : (∑ j, a j) = ∑ i, b i)
    (h : ∀ (q n : ℕ), 0 < q → n < q → (∑ i, b i * n / q) ≤ ∑ j, a j * n / q) (n : ℕ) :
    (∏ i, (b i * n).factorial) ∣ ∏ j, (a j * n).factorial :=
  dvd_prod_factorial_of_balanced a b hbal h n

/-! ### Families given by lists (parameters may repeat) -/

private theorem list_map_prod {α β : Type*} [CommMonoid β] (l : List α) (f : α → β) :
    (l.map f).prod = ∏ j : Fin l.length, f (l.get j) :=
  (congrArg List.prod (List.ofFn_getElem_eq_map l f).symm).trans List.prod_ofFn

private theorem list_map_sum {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ j : Fin l.length, f (l.get j) :=
  (congrArg List.sum (List.ofFn_getElem_eq_map l f).symm).trans List.sum_ofFn

/-- **Legendre's formula for a list of factorial parameters.**

For every prime `p`, every list `l : List ℕ` of parameters and all `n`, `B : ℕ` such that
`Nat.log p (c * n) < B` for every `c ∈ l`, the exponent of `p` in `∏ c ∈ l, (c * n)!` is

`∑ i ∈ Finset.Ico 1 B, ∑ c ∈ l, (c * n) / p ^ i`. -/
theorem factorization_list_prod_factorial {p : ℕ} (hp : p.Prime) (l : List ℕ) (n B : ℕ)
    (hB : ∀ c ∈ l, Nat.log p (c * n) < B) :
    (l.map (fun c => (c * n).factorial)).prod.factorization p =
      ∑ i ∈ Finset.Ico 1 B, (l.map (fun c => c * n / p ^ i)).sum := by
  have hl : (l.map (fun c => (c * n).factorial)).prod =
      ∏ j : Fin l.length, (l.get j * n).factorial :=
    list_map_prod l (fun c => (c * n).factorial)
  rw [hl, factorization_prod_factorial hp l.get n B (fun j => hB (l.get j) (List.get_mem l j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (list_map_sum l (fun c => c * n / p ^ i)).symm

/-- **Landau's sufficient criterion for lists of factorial parameters.**

Let `A` and `B` be lists of natural numbers (parameters may repeat).  Suppose that for every
`m : ℕ` and every `q : ℕ` with `0 < q`,

`∑ c ∈ B, (c * m) / q ≤ ∑ c ∈ A, (c * m) / q`.

Then for every `n : ℕ`,

`∏ c ∈ B, (c * n)! ∣ ∏ c ∈ A, (c * n)!`. -/
theorem dvd_list_prod_factorial_of_floor_sum_le (A B : List ℕ)
    (h : ∀ (m q : ℕ), 0 < q →
      (B.map (fun c => c * m / q)).sum ≤ (A.map (fun c => c * m / q)).sum) (n : ℕ) :
    (B.map (fun c => (c * n).factorial)).prod ∣ (A.map (fun c => (c * n).factorial)).prod := by
  have h' : ∀ (m q : ℕ), 0 < q →
      (∑ i : Fin B.length, B.get i * m / q) ≤ ∑ j : Fin A.length, A.get j * m / q := by
    intro m q hq
    have eB : (∑ i : Fin B.length, B.get i * m / q) = (B.map (fun c => c * m / q)).sum :=
      (list_map_sum B (fun c => c * m / q)).symm
    have eA : (∑ j : Fin A.length, A.get j * m / q) = (A.map (fun c => c * m / q)).sum :=
      (list_map_sum A (fun c => c * m / q)).symm
    rw [eB, eA]
    exact h m q hq
  have hd : (∏ i : Fin B.length, (B.get i * n).factorial) ∣
      ∏ j : Fin A.length, (A.get j * n).factorial :=
    dvd_prod_factorial_of_floor_sum_le A.get B.get h' n
  have pB : (B.map (fun c => (c * n).factorial)).prod =
      ∏ i : Fin B.length, (B.get i * n).factorial :=
    list_map_prod B (fun c => (c * n).factorial)
  have pA : (A.map (fun c => (c * n).factorial)).prod =
      ∏ j : Fin A.length, (A.get j * n).factorial :=
    list_map_prod A (fun c => (c * n).factorial)
  rwa [← pB, ← pA] at hd

/-- **Landau's criterion in balanced form for lists of factorial parameters.**

Let `A` and `B` be lists of natural numbers with `A.sum = B.sum`.  Suppose that for every
`q : ℕ` with `0 < q` and every residue `m : ℕ` with `m < q`,

`∑ c ∈ B, (c * m) / q ≤ ∑ c ∈ A, (c * m) / q`.

Then for every `n : ℕ`,

`∏ c ∈ B, (c * n)! ∣ ∏ c ∈ A, (c * n)!`. -/
theorem dvd_list_prod_factorial_of_balanced (A B : List ℕ) (hbal : A.sum = B.sum)
    (h : ∀ (q m : ℕ), 0 < q → m < q →
      (B.map (fun c => c * m / q)).sum ≤ (A.map (fun c => c * m / q)).sum) (n : ℕ) :
    (B.map (fun c => (c * n).factorial)).prod ∣ (A.map (fun c => (c * n).factorial)).prod := by
  have hres : ∀ (q m : ℕ), 0 < q → m < q →
      (∑ i : Fin B.length, B.get i * m / q) ≤ ∑ j : Fin A.length, A.get j * m / q := by
    intro q m hq hm
    have eB : (∑ i : Fin B.length, B.get i * m / q) = (B.map (fun c => c * m / q)).sum :=
      (list_map_sum B (fun c => c * m / q)).symm
    have eA : (∑ j : Fin A.length, A.get j * m / q) = (A.map (fun c => c * m / q)).sum :=
      (list_map_sum A (fun c => c * m / q)).symm
    rw [eB, eA]
    exact h q m hq hm
  have hbal' : (∑ j : Fin A.length, A.get j) = ∑ i : Fin B.length, B.get i := by
    have eA : (∑ j : Fin A.length, A.get j) = (A.map (fun c => c)).sum :=
      (list_map_sum A (fun c => c)).symm
    have eB : (∑ i : Fin B.length, B.get i) = (B.map (fun c => c)).sum :=
      (list_map_sum B (fun c => c)).symm
    rw [eA, eB]
    simpa using hbal
  have hd : (∏ i : Fin B.length, (B.get i * n).factorial) ∣
      ∏ j : Fin A.length, (A.get j * n).factorial :=
    dvd_prod_factorial_of_balanced A.get B.get hbal' hres n
  have pB : (B.map (fun c => (c * n).factorial)).prod =
      ∏ i : Fin B.length, (B.get i * n).factorial :=
    list_map_prod B (fun c => (c * n).factorial)
  have pA : (A.map (fun c => (c * n).factorial)).prod =
      ∏ j : Fin A.length, (A.get j * n).factorial :=
    list_map_prod A (fun c => (c * n).factorial)
  rwa [← pB, ← pA] at hd

end FactorialRatio
