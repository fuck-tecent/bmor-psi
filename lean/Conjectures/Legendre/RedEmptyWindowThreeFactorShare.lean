import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

private theorem pow_le_prod' (a : ℕ) (l : List ℕ)
    (h : ∀ x ∈ l, a ≤ x) : a ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simpa [pow_succ', List.length_cons, List.prod_cons] using
      Nat.mul_le_mul (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem parityPoint (n m : ℕ) (hn : 1 ≤ n)
    (hm : m ∈ Finset.Ioc (n^2) (n^2+2*n)) (hp : ¬ m.Prime)
    (hrough : ∀ p ∈ m.primeFactors, (n+1)^2 ≤ p^5) :
      (-1 : ℤ) ^ m.primeFactorsList.length =
      1 - 2 * (if m.primeFactorsList.length = 3 ∧
        (n+1)^2 ≤ m.minFac^5 ∧ m.minFac^3 < (n+1)^2 then 1 else 0) := by
  have hml := (Finset.mem_Ioc.mp hm).1
  have hmu := (Finset.mem_Ioc.mp hm).2
  have hn2 : 1 ≤ n^2 := by simpa using (Nat.pow_le_pow_left hn 2)
  have hm1 : 1 < m := hn2.trans_lt hml
  have hm0 : m ≠ 0 := by omega
  have hms : m < (n+1)^2 := by nlinarith
  have hf : m.minFac ∈ m.primeFactors := by
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
      Nat.minFac_dvd _, hm0⟩
  have hmin := hrough _ hf
  have hprod : m.minFac ^ m.primeFactorsList.length ≤ m := by
    calc
      _ ≤ m.primeFactorsList.prod := pow_le_prod' _ _ (fun p h =>
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le
          (Nat.dvd_of_mem_primeFactorsList h))
      _ = m := Nat.prod_primeFactorsList hm0
  have hAtMost : m.primeFactorsList.length ≤ 4 := by
    by_contra! h
    have hp2 := Nat.pow_le_pow_right
      (Nat.minFac_pos m) (show 5 ≤ m.primeFactorsList.length by omega)
    omega
  have hAtLeast : 2 ≤ m.primeFactorsList.length := by
    have hcore := Nat.prod_primeFactorsList hm0
    cases h : m.primeFactorsList with
    | nil => simp [h] at hcore; omega
    | cons p ps =>
      cases ps with
      | nil =>
        have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList (n := m) (by simp only [h, List.mem_singleton])
        simp [h] at hcore
        exact (hp (hcore ▸ hpp)).elim
      | cons q qs => simp
  interval_cases m.primeFactorsList.length <;> simp [hmin]
  have hb := lt_of_le_of_lt (show m.minFac ^ 3 ≤ m from hprod) hms
  simp [hb]

theorem Conjectures.Legendre.RedEmptyWindowThreeFactorShare : (by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n →
    let I := Finset.Ioc (n^2) (n^2+2*n)
    let R := I.filter fun m => ∀ p ∈ m.primeFactors, (n+1)^2 ≤ p^5
    R.Nonempty → (∀ m ∈ I, ¬ Nat.Prime m) →
    (3 * ∑ m ∈ R, (-1:ℤ)^m.primeFactorsList.length) ≤ (R.card:ℤ) →
    R.card ≤ 3*((R.filter fun m => m.primeFactorsList.length = 3 ∧
      (n+1)^2 ≤ m.minFac^5 ∧ m.minFac^3 < (n+1)^2).card)) := by
  classical
  intro n hn I R _hR hp hsum
  let P : ℕ → Prop := fun m => m.primeFactorsList.length = 3 ∧
    (n+1)^2 ≤ m.minFac^5 ∧ m.minFac^3 < (n+1)^2
  change R.card ≤ 3 * (R.filter P).card
  have heq : (∑ m ∈ R, (-1 : ℤ)^m.primeFactorsList.length) =
      (R.card : ℤ) - 2 * ((R.filter P).card : ℤ) := by
    calc
      _ = ∑ m ∈ R, (1 - 2 * (if P m then (1 : ℤ) else 0)) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hm' : m ∈ I ∧ ∀ p ∈ m.primeFactors, (n+1)^2 ≤ p^5 :=
          Finset.mem_filter.mp hm
        exact parityPoint n m hn hm'.1 (hp m hm'.1) hm'.2
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_boole]
  rw [heq] at hsum
  exact_mod_cast (show (R.card : ℤ) ≤ 3 * ((R.filter P).card : ℤ) by omega)

