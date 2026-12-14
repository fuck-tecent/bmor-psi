import Conjectures.Goldbach.Ogp14SecondUnion14.Descent

open Polynomial WeierstrassCurve Affine
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def abscissa : Fin 7 → ℤ := ![-49,-47,-44,-16,13,21,43]

lemma first_coord (idx : Fin 7) : (coords idx).1 = abscissa idx := by
  fin_cases idx <;> norm_num [coords, abscissa]

section Local

variable {prime : ℕ} [Fact prime.Prime]

lemma lift_root (base : ℤ) (vanish : (prime : ℤ) ∣ cubic base)
    (simple : ¬ (prime : ℤ) ∣ 12 * base^2 - 5548) :
    ∃ root : ℤ_[prime], cubic (root : ℚ_[prime]) = 0 ∧ PadicInt.toZMod root = base := by
  let poly : ℤ[X] := C 4 * X^3 - C 5548 * X + C 272185
  have eval (arg : ℤ_[prime]) : aeval arg poly = cubic arg := by
    norm_num [poly, cubic, map_ofNat]
  have small : ‖aeval (base : ℤ_[prime]) poly‖ < 1 := by
    have eq : aeval (base : ℤ_[prime]) poly = (cubic base : ℤ) := by
      rw [eval]; simp [cubic]
    rwa [eq, PadicInt.norm_intCast_lt_one_iff]
  have unit : ‖aeval (base : ℤ_[prime]) poly.derivative‖ = 1 := by
    have eq : aeval (base : ℤ_[prime]) poly.derivative = ((12 * base^2 - 5548 : ℤ) : ℤ_[prime]) := by
      norm_num [poly, derivative_sub, derivative_mul, derivative_pow, map_ofNat]
      ring
    apply le_antisymm (PadicInt.norm_le_one _) (not_lt.mp _)
    rwa [eq, PadicInt.norm_intCast_lt_one_iff]
  obtain ⟨root, hz, near, _⟩ := hensels_lemma (F := poly) (a := (base : ℤ_[prime]))
    (by rw [unit, one_pow]; exact small)
  refine ⟨root, ?_, ?_⟩
  · rw [eval] at hz
    have hval := congrArg (PadicInt.Coe.ringHom (p := prime)) hz
    simp only [cubic, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at hval
    exact hval
  · rw [unit, PadicInt.norm_lt_one_iff_dvd] at near
    rw [← map_intCast (PadicInt.toZMod : ℤ_[prime] →+* ZMod prime), ← sub_eq_zero, ← map_sub,
      ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    exact near

lemma square_residue (arg : ℤ_[prime]) (hs : IsSquare (arg : ℚ_[prime])) :
    IsSquare (PadicInt.toZMod arg) := by
  obtain ⟨val, hval⟩ := hs
  have bound : ‖val‖ ≤ 1 := by
    have hh := arg.property
    change ‖(arg : ℚ_[prime])‖ ≤ 1 at hh
    rw [hval, norm_mul] at hh
    nlinarith
  let intVal : ℤ_[prime] := ⟨val,bound⟩
  have eq : arg = intVal * intVal := PadicInt.coe_inj.mp hval
  exact ⟨PadicInt.toZMod intVal, by rw [eq, map_mul]⟩

lemma row_test {pts : Fin 7 → curve.Point} (hp : GivenPoints pts)
    (bits : Fin 7 → ℕ) (hb : ∀ idx, bits idx ≤ 1)
    (pt : curve.Point) (he : ∑ idx, (bits idx : ℤ) • pts idx = (2 : ℤ) • pt)
    (base : ℤ) (row : Fin 7 → ℕ) (vanish : (prime : ℤ) ∣ cubic base)
    (simple : ¬ (prime : ℤ) ∣ 12 * base^2 - 5548) (odd : (-1 : ZMod prime) ≠ 1)
    (signs : ∀ idx, ((abscissa idx : ZMod prime) - base) ^ (prime / 2) = (-1) ^ row idx) :
    2 ∣ ∑ idx, row idx * bits idx := by
  obtain ⟨root, hr, hmod⟩ := lift_root base vanish simple
  let vals := fun idx => (abscissa idx : ℤ_[prime]) - root
  have cf (idx) : factor (root : ℚ_[prime]) (pts idx) = (vals idx : ℚ_[prime]) := by
    obtain ⟨proof, eq⟩ := hp idx
    simp [eq, factor, first_coord, vals]
  have hs := selected_square hr pts bits hb pt he
  have hs' : IsSquare (PadicInt.toZMod (∏ idx, vals idx ^ bits idx)) := by
    apply square_residue
    simp_rw [cf] at hs
    change IsSquare (PadicInt.Coe.ringHom (∏ idx, vals idx ^ bits idx))
    simpa only [map_prod, map_pow, PadicInt.Coe.ringHom_apply] using hs
  let prod := ∏ idx, ((abscissa idx : ZMod prime) - base) ^ bits idx
  have sqProd : IsSquare prod := by
    simpa only [prod, map_prod, map_pow, vals, map_sub, map_intCast, hmod] using hs'
  have ee : prod ^ (prime / 2) = (-1 : ZMod prime) ^ ∑ idx, row idx * bits idx := by
    unfold prod
    rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun idx _ => by rw [← pow_mul, Nat.mul_comm, pow_mul, signs, pow_mul]
  have ne : prod ≠ 0 := by
    intro zero
    have large := (Fact.out : prime.Prime).two_le
    rw [zero, zero_pow (by omega)] at ee
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ee.symm
  apply even_iff_two_dvd.mp
  exact (neg_one_pow_eq_one_iff_even odd).mp (ee.symm.trans ((ZMod.euler_criterion prime ne).mp sqProd))

end Local

set_option maxHeartbeats 2000000 in
theorem bits_zero {pts : Fin 7 → curve.Point} (hp : GivenPoints pts)
    (bits : Fin 7 → ℕ) (hb : ∀ idx, bits idx ≤ 1)
    (pt : curve.Point) (he : ∑ idx, (bits idx : ℤ) • pts idx = (2 : ℤ) • pt) :
    ∀ idx, bits idx = 0 := by
  have row (prime : ℕ) (hp' : prime.Prime) (base : ℤ) (vec : Fin 7 → ℕ) :=
    @row_test prime ⟨hp'⟩ pts hp bits hb pt he base vec
  have rowA := row 5 (by decide) 0 ![0,1,0,0,1,0,1] (by decide) (by decide) (by decide) (by decide)
  have rowB := row 17 (by decide) 16 ![1,1,0,0,1,1,1] (by decide) (by decide) (by decide) (by decide)
  have rowC := row 19 (by decide) 4 ![0,0,0,1,0,0,0] (by decide) (by decide) (by decide) (by decide)
  have rowD := row 19 (by decide) 6 ![1,0,0,0,0,1,1] (by decide) (by decide) (by decide) (by decide)
  have rowE := row 23 (by decide) 16 ![0,0,0,1,1,1,0] (by decide) (by decide) (by decide) (by decide)
  have rowF := row 29 (by decide) 24 ![1,0,1,1,1,1,1] (by decide) (by decide) (by decide) (by decide)
  have rowG := row 31 (by decide) 30 ![0,0,0,0,0,1,1] (by decide) (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ] at rowA rowB rowC rowD rowE rowF rowG
  have bound : bits 0 ≤ 1 ∧ bits 1 ≤ 1 ∧ bits 2 ≤ 1 ∧ bits 3 ≤ 1 ∧
      bits 4 ≤ 1 ∧ bits 5 ≤ 1 ∧ bits 6 ≤ 1 := ⟨hb 0,hb 1,hb 2,hb 3,hb 4,hb 5,hb 6⟩
  intro idx
  fin_cases idx <;> simp <;> omega

theorem independent {pts : Fin 7 → curve.Point} (hp : GivenPoints pts)
    (coeff : Fin 7 → ℤ) (rel : ∑ idx, coeff idx • pts idx = 0) : ∀ idx, coeff idx = 0 := by
  let bits := fun idx => (HMod.hMod (coeff idx) (2 : ℤ)).toNat
  let half := fun idx => coeff idx / 2
  have split (idx) : coeff idx = (bits idx : ℤ) + 2 * half idx := by
    unfold bits half
    rw [Int.toNat_of_nonneg (Int.emod_nonneg (coeff idx) (show (2 : ℤ) ≠ 0 by decide))]
    exact (Int.emod_add_mul_ediv _ _).symm
  have decomposed : (∑ idx, (bits idx : ℤ) • pts idx) +
      (2 : ℤ) • (∑ idx, half idx • pts idx) = 0 := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← rel]
    exact Finset.sum_congr rfl fun idx _ => by rw [← mul_smul, ← add_zsmul, ← split]
  have hb (idx) : bits idx ≤ 1 := by
    have hlt := Int.emod_lt_of_pos (coeff idx) (show (0 : ℤ) < 2 by decide)
    unfold bits
    omega
  have vanish := bits_zero hp bits hb (-(∑ idx, half idx • pts idx))
    (by rw [zsmul_neg]; exact eq_neg_of_add_eq_zero_left decomposed)
  simp only [vanish, Nat.cast_zero, zero_zsmul, Finset.sum_const_zero, zero_add] at decomposed
  have lower := double_injective_zero _ decomposed
  intro idx
  by_contra ne
  have hz := independent hp half lower idx
  have := split idx
  rw [vanish, hz] at this
  omega
termination_by ∑ idx, (coeff idx).natAbs
decreasing_by
  apply Finset.sum_lt_sum
  · intro idx _
    have := split idx
    rw [vanish] at this
    omega
  · refine ⟨idx, Finset.mem_univ _, ?_⟩
    have := split idx
    rw [vanish] at this
    omega

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
