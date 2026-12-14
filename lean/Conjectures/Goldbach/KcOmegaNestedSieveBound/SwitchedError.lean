import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchedSieve
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchingResidue
import Conjectures.Goldbach.KcOmegaNestedSieveBound.RectangleDistribution

namespace KcNestedSieve

open Finset Filter GoldbachRoughFifth MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open scoped BigOperators Classical

noncomputable section

theorem rectangleSequence_nonneg {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (M L U n : ℕ) :
    0 ≤ rectangleSequence α M L U n := by
  unfold rectangleSequence Taske724d7d203de1af512de02c5_convSeq
  refine sum_nonneg fun e _ => sum_nonneg fun p _ => ?_
  unfold Taske724d7d203de1af512de02c5_primeInd
  split_ifs <;> simp [hα]

lemma rectangle_sum (α : ℕ → ℝ) (M L U : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ Icc 1 (M * U), rectangleSequence α M L U n * F n) =
      ∑ e ∈ Icc 1 M, ∑ p ∈ Icc 1 U,
        α e * Taske724d7d203de1af512de02c5_primeInd L U p * F (e * p) := by
  unfold rectangleSequence Taske724d7d203de1af512de02c5_convSeq
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p hp => ?_
  simp_rw [ite_mul, zero_mul]
  have hmem : e * p ∈ Icc 1 (M * U) := by
    obtain ⟨he₀, he₁⟩ := mem_Icc.mp he
    obtain ⟨hp₀, hp₁⟩ := mem_Icc.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos he₀ hp₀, Nat.mul_le_mul he₁ hp₁⟩
  simp [eq_comm, hmem]

def nonunitMass (I : Finset ℕ) (w : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ I, if ¬ n.Coprime q then w n else 0

lemma nonunitMass_nonneg (I : Finset ℕ) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (q : ℕ) :
    0 ≤ nonunitMass I w q := by
  unfold nonunitMass
  exact sum_nonneg fun n _ => by split_ifs <;> simp [hw]

lemma switched_rectangle_rem (b : ℤ) (d z M L U : ℕ) (hd : 0 < d)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) {q a : ℕ}
    (hq : q ∣ pan_oddProd (b.natAbs * d) z)
    (ha : ∀ k : ℕ, ((q : ℤ) ∣ b + (d : ℤ) * (k : ℤ)) ↔ k ≡ a [MOD q]) :
    let I := Icc 1 (M * U)
    let w := rectangleSequence α M L U
    (switchedSieve b d z hd I w (rectangleSequence_nonneg hα M L U)).rem q =
      rectangleDiscrepancy α M L U q a - (1 / (q.totient : ℝ)) * nonunitMass I w q := by
  intro I w
  unfold BoundingSieve.rem
  rw [switchedSieve_multSum b d z hd I w (rectangleSequence_nonneg hα M L U) hq]
  have hs : I.filter (fun n : ℕ => (q : ℤ) ∣ b + (d : ℤ) * (n : ℤ)) =
      I.filter (fun n : ℕ => Nat.mod n q = Nat.mod a q) := by
    ext n
    simp only [mem_filter]
    exact and_congr_right_iff.mpr fun _ => ha n
  rw [hs]
  change (∑ n ∈ I.filter (fun n : ℕ => Nat.mod n q = Nat.mod a q), w n) -
        progressionDensity q * (∑ n ∈ I, w n) = _
  rw [show progressionDensity q = 1 / (q.totient : ℝ) by
    unfold progressionDensity
    simp [one_div]]
  have hsplit : (∑ n ∈ I, w n) =
      (∑ n ∈ I.filter (fun n => n.Coprime q), w n) + nonunitMass I w q := by
    unfold nonunitMass
    rw [sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by by_cases hn : n.Coprime q <;> simp [hn]
  rw [hsplit]
  unfold rectangleDiscrepancy Taske724d7d203de1af512de02c5_convDelta
  change _ = ((∑ n ∈ I.filter (fun n : ℕ => Nat.mod n q = Nat.mod a q), w n) -
        (1 / (q.totient : ℝ)) * (∑ n ∈ I.filter (fun n => n.Coprime q), w n)) -
      (1 / (q.totient : ℝ)) * nonunitMass I w q
  ring

lemma switched_oddProd_residue (b : ℤ) {d z q : ℕ}
    (hq : q ∈ (pan_oddProd (b.natAbs * d) z).divisors) :
    ∃ a : ℕ, a < q ∧ a.Coprime q ∧ ∀ k : ℕ,
      ((q : ℤ) ∣ b + (d : ℤ) * (k : ℤ)) ↔ k ≡ a [MOD q] := by
  have hP : (b.natAbs * d).Coprime q :=
    (pan_oddProd_coprime_N (b.natAbs * d) z).coprime_dvd_right (Nat.mem_divisors.mp hq).1
  have hc : b.natAbs.Coprime q := (Nat.coprime_mul_iff_left.mp hP).1
  have hd : d.Coprime q := (Nat.coprime_mul_iff_left.mp hP).2
  exact switched_residue (Nat.pos_of_mem_divisors hq) hd (Int.isCoprime_iff_nat_coprime.mpr (by simpa))

private lemma upper_error_le_components (S : BoundingSieve) (P D : ℕ)
    (hP : S.prodPrimes = P) (a v : ℕ → ℝ)
    (hn : ∀ q ∈ P.divisors, 0 ≤ v q)
    (hr : ∀ q ∈ P.divisors, S.rem q = a q - v q) :
    upperErrSum S D (upperRosserWeight P D) ≤
      (∑ q ∈ P.divisors with q < D, |a q|) + ∑ q ∈ P.divisors, v q := by
  unfold upperErrSum
  rw [hP]
  have hs : (∑ q ∈ P.divisors with q < D, v q) ≤ ∑ q ∈ P.divisors, v q :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => hn q hq
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hqP := (mem_filter.mp hq).1
  rw [hr q hqP]
  calc
    |upperRosserWeight P D q| * |a q - v q| ≤ 1 * |a q - v q| :=
      mul_le_mul_of_nonneg_right (abs_upperRosserWeight_le_one P D q) (abs_nonneg _)
    _ ≤ _ := by simpa only [one_mul, abs_of_nonneg (hn q hqP)] using abs_sub (a q) (v q)

lemma upperErrSum_switched_le (b : ℤ) (d z M L U D : ℕ) (hd : 0 < d)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) {a : ℕ → ℕ}
    (ha : ∀ q ∈ (pan_oddProd (b.natAbs * d) z).divisors, ∀ k : ℕ,
      ((q : ℤ) ∣ b + (d : ℤ) * (k : ℤ)) ↔ k ≡ a q [MOD q]) :
    let P := pan_oddProd (b.natAbs * d) z
    let I := Icc 1 (M * U)
    let w := rectangleSequence α M L U
    let S := switchedSieve b d z hd I w (rectangleSequence_nonneg hα M L U)
    upperErrSum S D (upperRosserWeight S.prodPrimes D) ≤
      (∑ q ∈ P.divisors with q < D, |rectangleDiscrepancy α M L U q (a q)|) +
        ∑ q ∈ P.divisors, (1 / (q.totient : ℝ)) * nonunitMass I w q := by
  intro P I w S
  let a' (q : ℕ) := rectangleDiscrepancy α M L U q (a q)
  let v (q : ℕ) := (1 / (q.totient : ℝ)) * nonunitMass I w q
  change upperErrSum S D (upperRosserWeight P D) ≤
    (∑ q ∈ P.divisors with q < D, |a' q|) + ∑ q ∈ P.divisors, v q
  refine upper_error_le_components S P D rfl a' v ?_ ?_
  · intro q _
    change 0 ≤ (1 / (q.totient : ℝ)) * nonunitMass I w q
    exact mul_nonneg (by positivity) (nonunitMass_nonneg I (rectangleSequence_nonneg hα M L U) q)
  · intro q hq
    exact switched_rectangle_rem b d z M L U hd hα (Nat.mem_divisors.mp hq).1 (ha q hq)

end
end KcNestedSieve

