import Mathlib

open Finset

namespace SquareSumAxes

private theorem sum_abs (n : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ Icc (-(n:ℤ)) (n:ℤ), f x.natAbs) =
    f 0 + 2*∑ a ∈ Icc 1 n, f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hZ : Icc (-((n:ℤ)+1)) ((n:ℤ)+1) =
        insert (-((n:ℤ)+1)) (insert ((n:ℤ)+1) (Icc (-(n:ℤ)) (n:ℤ))) := by
      ext z; simp only [mem_Icc,mem_insert]; omega
    have hP : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext a; simp only [mem_Icc,mem_insert]; omega
    rw [Nat.cast_succ, hZ, hP, sum_insert (by simp only [mem_insert,mem_Icc]; omega),
        sum_insert (by simp only [mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega), ih]
    have hpos : ((n:ℤ)+1).natAbs = n+1 := by rfl
    rw [Int.natAbs_neg, hpos]
    omega

private theorem sum_pairs (n : ℕ) (f : ℕ → ℕ → ℕ) (haxis : ∀ a, f a 0 = f 0 a) :
    (∑ x ∈ Icc (-(n:ℤ)) (n:ℤ), ∑ y ∈ Icc (-(n:ℤ)) (n:ℤ), f x.natAbs y.natAbs) =
      4*(∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, f a b) +
      4*(∑ a ∈ Icc 1 n, f 0 a) + f 0 0 := by
  calc
    _ = (∑ y ∈ Icc (-(n:ℤ)) (n:ℤ), f 0 y.natAbs) +
        2*(∑ a ∈ Icc 1 n, ∑ y ∈ Icc (-(n:ℤ)) (n:ℤ), f a y.natAbs) :=
      sum_abs n (fun a => ∑ y ∈ Icc (-(n:ℤ)) (n:ℤ), f a y.natAbs)
    _ = _ := by
      simp_rw [sum_abs, haxis]
      rw [sum_add_distrib, ←mul_sum]
      ring

private def indicator (n p a b : ℕ) : ℕ := if p+a^2+b^2=n then 1 else 0

private theorem one_prime (n p : ℕ) :
    (((Icc (-(n:ℤ)) (n:ℤ)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).filter
      (fun v => (p:ℤ)+v.1^2+v.2^2=(n:ℤ))).card =
    4*(((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun v => p+v.1^2+v.2^2=n)).card +
      4*((Icc 1 n).filter (fun a => p+a^2=n)).card + (if p=n then 1 else 0) := by
  classical
  simp only [Finset.card_filter,Finset.sum_product]
  have hi (x y : ℤ) : (if (p:ℤ)+x^2+y^2=n then 1 else 0 : ℕ) = indicator n p x.natAbs y.natAbs := by
    unfold indicator
    congr 1
    apply propext
    exact_mod_cast (show (p:ℤ)+x^2+y^2=(n:ℤ) ↔
      (p:ℤ)+(x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2=(n:ℤ) by simp [sq_abs])
  simp_rw [hi]
  simpa [indicator] using sum_pairs n (indicator n p) (by intro a; simp [indicator])

end SquareSumAxes

theorem Conjectures.Goldbach.SquareSumAxesPrimeRepresentation : (by
  classical
  exact
    ∀ n : ℕ, 2 ≤ n →
        let P := (Finset.Icc 2 n).filter Nat.Prime
        let Z := Finset.Icc (-(n : ℤ)) (n : ℤ)
        let U := Finset.Icc 1 n
        (∑ p ∈ P, ((Z.product Z).filter (fun v => (p : ℤ)+v.1^2+v.2^2=(n : ℤ))).card) =
          4*(∑ p ∈ P, ((U.product U).filter (fun v => p+v.1^2+v.2^2=n)).card) +
          4*(∑ p ∈ P, (U.filter (fun u => p+u^2=n)).card) + (if n.Prime then 1 else 0)) := by
  classical
  intro n hn
  dsimp only
  let P := (Finset.Icc 2 n).filter Nat.Prime
  calc
    _ = ∑ p ∈ P, (4*(((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun v => p+v.1^2+v.2^2=n)).card +
      4*((Icc 1 n).filter (fun a => p+a^2=n)).card + (if p=n then 1 else 0)) :=
        sum_congr rfl (fun p _ => SquareSumAxes.one_prime n p)
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq']
      simp [P,hn]
