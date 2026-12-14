import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftEuler
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftTerms
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftTheta

/-!
# The Frobenius operator at the origin

At the origin, each term with nonzero scalar saturates the first two
exponents. For the constant coefficient, the bounds on the other
exponents and independence of the dummy coordinate force all three
indices to be maximal.
-/

noncomputable section
namespace Dwork.FKM.Shift
open DworkSpace Finset

variable (p : ℕ) [Fact p.Prime] (hp : 101 < p) (large : Bool) (l : ℂ_[p])

def T0 : EndW p := T p hp large false false false 0 (if large then 0 else 1)
  (if large then l else 0)

private def atZero (v : Triple) : ℂ_[p] :=
  scalar p false false false 0 (if large then 0 else 1) (if large then l else 0) v

private theorem T0_sum (f : W p) :
    T0 p hp large l f =
      ∑ v ∈ cube p false false false, atZero p large l v • atom p hp large false v f :=
  T_sum _ _ _ _ _ _ _ _ _ _

private theorem top_indices {v : Triple} (hv : v ∈ cube p false false false)
    (hs : atZero p large l v ≠ 0) :
    v.1 = p - 1 ∧ (if large then v.2.1 else v.2.2) = p - 1 := by
  simp only [cube, axis, Bool.false_eq_true, ↓reduceIte, mem_product, mem_range] at hv
  constructor
  · by_contra h
    have hpos : p - 1 - v.1 ≠ 0 := by omega
    exact hs (by simp [atZero, scalar, gap, zero_pow hpos])
  · cases large
    · change v.2.2 = p - 1
      by_contra h
      have hpos : p - 1 - v.2.2 ≠ 0 := by omega
      exact hs (by simp [atZero, scalar, gap, zero_pow hpos])
    · change v.2.1 = p - 1
      by_contra h
      have hpos : p - 1 - v.2.1 ≠ 0 := by omega
      exact hs (by simp [atZero, scalar, gap, zero_pow hpos])

private theorem dummy_zero (v : Idx) (hv : 0 < v 4) :
    (theta6 p hp false).coeff v = 0 := by
  have he := congrArg (fun f : DworkSpace p 6 (rho p) => f.coeff v)
    (euler_theta6_dummy p hp)
  rw [coeff_eulerOp, coeff_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hv.ne')

private theorem atom_one_coeff (v : Triple) (w : Idx) :
    (atom p hp large false v 1).coeff w =
      let e := exponent p large false v
      let u : Idx := fun i => p * w i + (p - 1)
      if e ≤ u then (theta6 p hp large).coeff (u-e) else 0 := by
  let e := exponent p large false v
  let u : Idx := fun i => p * w i + (p - 1)
  change ((theta6 p hp large * monomial e 1) * restrict (rho_lt p hp).le 1).coeff u = _
  rw [map_one, mul_one, mul_comm, coeff_mul]
  dsimp only
  split
  · next h =>
    rw [sum_eq_single e]
    · rw [coeff_monomial_same, one_mul]
    · intro d _ hd
      rw [coeff_monomial_ne hd, zero_mul]
    · exact fun hnot => absurd (mem_multiIic.mpr h) hnot
  · next h =>
    refine sum_eq_zero fun d hd => ?_
    have hne : d ≠ e := fun he => h (he.ge.trans (mem_multiIic.mp hd))
    rw [coeff_monomial_ne hne, zero_mul]

theorem T0_coeff_v (v : Idx) (hv : 0 < v 4) : (T0 p hp false l 1).coeff v = 0 := by
  rw [T0_sum, coeff_sum]
  refine sum_eq_zero fun t ht => ?_
  rw [coeff_smul, atom_one_coeff]
  dsimp only
  split
  · have h : t.2.1 < p := by simpa [cube, axis] using (mem_product.mp (mem_product.mp ht).2).1
    have he : 0 < p * v 4 := Nat.mul_pos (Fact.out : p.Prime).pos hv
    rw [dummy_zero, mul_zero]
    change 0 < p * v 4 + (p - 1) - t.2.1
    omega
  · exact mul_zero _

theorem T0_coeff_zero : (T0 p hp large l 1).coeff 0 = 1 := by
  let top : Triple := (p - 1, p - 1, p - 1)
  have ht : top ∈ cube p false false false := by
    have h₀ : p - 1 < p := by omega
    simp [top, cube, axis, h₀]
  rw [T0_sum, coeff_sum, sum_eq_single_of_mem top ht]
  · have he : exponent p large false top = fun _ => p - 1 := by
      ext i
      fin_cases i <;> simp [top, exponent, exponents, gap]
    have hs : atZero p large l top = 1 := by simp [atZero, scalar, top, gap]
    rw [coeff_smul, hs, one_mul, atom_one_coeff]
    simp only [Pi.zero_apply, mul_zero, zero_add, he, le_refl, ↓reduceIte]
    have hsub : ((fun _ => p - 1) : Idx) - (fun _ => p - 1) = 0 := by ext; simp
    rw [hsub, theta6_zero]
  · intro v hv hvt
    rw [coeff_smul]
    by_cases hs : atZero p large l v = 0
    · rw [hs, zero_mul]
    obtain ⟨h1, h2⟩ := top_indices p large l hv hs
    simp only [cube, axis, Bool.false_eq_true, ↓reduceIte, mem_product, mem_range] at hv
    rw [atom_one_coeff]
    simp only [Pi.zero_apply, mul_zero, zero_add]
    split
    · next he =>
      have h3 : v.1 + (p - 1 - v.2.2) ≤ p - 1 := he 3
      have hk : v.2.2 = p - 1 := by omega
      have hj : v.2.1 ≠ p - 1 := fun h => hvt (Prod.ext h1 (Prod.ext h hk))
      cases large
      · rw [dummy_zero, mul_zero]
        change 0 < p - 1 - v.2.1
        omega
      · exact (hj h2).elim
    · exact mul_zero _

theorem T0_X (i : Fin 6) (hi : i = 0 ∨ i = 1) (f : W p) :
    T0 p hp large l (X i f) = (p:ℂ_[p]) • X i (T0 p hp large l f) := by
  rw [T0_sum, T0_sum, map_sum, smul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [map_smul]
  by_cases hs : atZero p large l v = 0
  · rw [hs, zero_smul, zero_smul, smul_zero]
  have h₀ := top_indices p large l hv hs
  have hn : ¬ (i = 4 ∧ large = false) := by rcases hi with rfl | rfl <;> simp
  have he : exponent p large false v i = p - 1 := by
    rcases hi with rfl | rfl
    · exact h₀.1
    · exact h₀.2
  rw [atom_X p hp large false v i hn, he, Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one, sub_self, zero_smul, add_zero, smul_comm]

end Dwork.FKM.Shift
