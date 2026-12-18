import Mathlib.LinearAlgebra.Vandermonde
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.BernoulliRegular.Operator

/-
Adapted from https://github.com/CBirkbeck/AINTLIB/blob/160e446617a2168c34c95bbe7a76c4105b392434/projects/FltRegularBernoulli/BernoulliRegular/GaussSum/SignInvariant/Vandermonde.lean
Apache License 2.0.
-/

section

noncomputable section

namespace BernoulliRegular

open scoped BigOperators ComplexConjugate

section SignInvariant

variable (p : ℕ) [hp : Fact p.Prime]




noncomputable def fourierBaseRoot : ℂ :=
  ZMod.stdAddChar (N := p) (-(1 : ZMod p))


noncomputable def fourierVandermondeNodes : Fin p → ℂ :=
  fun i => ZMod.stdAddChar (N := p) (-((zmodEquivFin (p := p)).symm i))


noncomputable def fourierVandermonde : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.vandermonde (fourierVandermondeNodes (p := p))


noncomputable def fourierVandermondeProduct : ℂ :=
  ∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
    (fourierVandermondeNodes (p := p) j - fourierVandermondeNodes (p := p) i)



noncomputable def fourierCyclotomicDifferenceProduct : ℂ :=
  ∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
    ((fourierBaseRoot (p := p)) ^ ((j : ℕ) - (i : ℕ)) - 1)



noncomputable def fourierCyclotomicSingleDifferenceProduct : ℂ :=
  ∏ d ∈ Finset.range (p - 1),
    ((fourierBaseRoot (p := p)) ^ (d + 1) - 1) ^ (p - 1 - d)


def fourierMatrixFin_eq_vandermondeGoal : Prop :=
  fourierMatrixFin p = fourierVandermonde p

theorem fourierMatrixFin_apply (i j : Fin p) :
    fourierMatrixFin p i j =
      ZMod.stdAddChar (N := p) (-((i : ZMod p) * (j : ZMod p))) := by
  rw [fourierMatrixFin, Matrix.reindex_apply]
  simp [fourierMatrix, zmodEquivFin_symm_apply]



theorem fourierMatrixFin_eq_fourierVandermonde :
    fourierMatrixFin p = fourierVandermonde p := by
  ext i j
  rw [fourierMatrixFin_apply (p := p), fourierVandermonde, Matrix.vandermonde_apply]
  simp only [fourierVandermondeNodes, zmodEquivFin_symm_apply]
  calc
    ZMod.stdAddChar (N := p) (-((i : ZMod p) * (j : ZMod p))) =
        ZMod.stdAddChar (N := p) ((j : ℕ) • (-(i : ZMod p))) := by
          rw [nsmul_eq_mul]; ring_nf
    _ = ZMod.stdAddChar (N := p) (-(i : ZMod p)) ^ (j : ℕ) :=
          AddChar.map_nsmul_eq_pow _ _ _


theorem fourierVandermondeNodes_eq_pow_fourierBaseRoot (i : Fin p) :
    fourierVandermondeNodes (p := p) i = fourierBaseRoot (p := p) ^ (i : ℕ) := by
  rw [fourierVandermondeNodes, fourierBaseRoot]
  simp only [zmodEquivFin_symm_apply]
  calc
    ZMod.stdAddChar (N := p) (-(i : ZMod p)) =
        ZMod.stdAddChar (N := p) ((i : ℕ) • (-(1 : ZMod p))) := by
          rw [nsmul_eq_mul]; ring_nf
    _ = ZMod.stdAddChar (N := p) (-(1 : ZMod p)) ^ (i : ℕ) :=
          AddChar.map_nsmul_eq_pow _ _ _



theorem fourierVandermondeProduct_eq_rootPowerProduct :
    fourierVandermondeProduct p =
      ∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
        ((fourierBaseRoot (p := p)) ^ (j : ℕ) - (fourierBaseRoot (p := p)) ^ (i : ℕ)) := by
  simp only [fourierVandermondeProduct]
  refine Finset.prod_congr rfl ?_
  intro i _
  refine Finset.prod_congr rfl ?_
  intro j _
  rw [fourierVandermondeNodes_eq_pow_fourierBaseRoot (p := p),
    fourierVandermondeNodes_eq_pow_fourierBaseRoot (p := p)]


theorem fourierRootPowerDiff_eq_factor (i j : Fin p) (hij : i < j) :
    (fourierBaseRoot (p := p)) ^ (j : ℕ) - (fourierBaseRoot (p := p)) ^ (i : ℕ) =
      (fourierBaseRoot (p := p)) ^ (i : ℕ) *
        ((fourierBaseRoot (p := p)) ^ ((j : ℕ) - (i : ℕ)) - 1) := by
  set ζ : ℂ := fourierBaseRoot (p := p)
  have hij' : (i : ℕ) ≤ (j : ℕ) :=
    Nat.le_of_lt (show (i : ℕ) < (j : ℕ) by simpa using hij)
  have hnat : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) :=
    (Nat.add_sub_of_le hij').symm
  conv_lhs => rw [hnat, pow_add]
  ring



theorem fourierRootPowerProduct_eq_weightedRootProduct_mul_fourierCyclotomicDifferenceProduct :
    (∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
      ((fourierBaseRoot (p := p)) ^ (j : ℕ) - (fourierBaseRoot (p := p)) ^ (i : ℕ))) =
      (∏ i : Fin p, ((fourierBaseRoot (p := p)) ^ (i : ℕ)) ^ (Finset.Ioi i).card) *
        fourierCyclotomicDifferenceProduct p := by
  simp only [fourierCyclotomicDifferenceProduct]
  have hsplit :
      (∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
          ((fourierBaseRoot (p := p)) ^ (j : ℕ) - (fourierBaseRoot (p := p)) ^ (i : ℕ))) =
        ∏ i : Fin p,
          (((fourierBaseRoot (p := p)) ^ (i : ℕ)) ^ (Finset.Ioi i).card *
            ∏ j ∈ Finset.Ioi i,
              ((fourierBaseRoot (p := p)) ^ ((j : ℕ) - (i : ℕ)) - 1)) := by
    refine Finset.prod_congr rfl ?_
    intro i _
    calc
      (∏ j ∈ Finset.Ioi i,
          ((fourierBaseRoot (p := p)) ^ (j : ℕ) -
            (fourierBaseRoot (p := p)) ^ (i : ℕ))) =
          ∏ j ∈ Finset.Ioi i,
            ((fourierBaseRoot (p := p)) ^ (i : ℕ) *
              ((fourierBaseRoot (p := p)) ^ ((j : ℕ) - (i : ℕ)) - 1)) := by
              refine Finset.prod_congr rfl ?_
              intro j hj
              exact fourierRootPowerDiff_eq_factor (p := p) i j (by simpa using hj)
      _ = (∏ _j ∈ Finset.Ioi i, (fourierBaseRoot (p := p)) ^ (i : ℕ)) *
          ∏ j ∈ Finset.Ioi i,
            ((fourierBaseRoot (p := p)) ^ ((j : ℕ) - (i : ℕ)) - 1) := by
              rw [Finset.prod_mul_distrib]
      _ = (((fourierBaseRoot (p := p)) ^ (i : ℕ)) ^ (Finset.Ioi i).card) *
          ∏ j ∈ Finset.Ioi i,
            ((fourierBaseRoot (p := p)) ^ ((j : ℕ) - (i : ℕ)) - 1) := by
              rw [Finset.prod_const]
  rw [hsplit, Finset.prod_mul_distrib]



theorem fourierVandermondeProduct_eq_weightedCyclotomicForm :
    fourierVandermondeProduct p =
      (∏ i : Fin p, (fourierBaseRoot (p := p)) ^ ((i : ℕ) * (p - 1 - (i : ℕ)))) *
        fourierCyclotomicDifferenceProduct p := by
  calc
    fourierVandermondeProduct p =
        (∏ i : Fin p, ((fourierBaseRoot (p := p)) ^ (i : ℕ)) ^ (Finset.Ioi i).card) *
          fourierCyclotomicDifferenceProduct p := by
            rw [fourierVandermondeProduct_eq_rootPowerProduct (p := p),
              fourierRootPowerProduct_eq_weightedRootProduct_mul_fourierCyclotomicDifferenceProduct
                (p := p)]
    _ = (∏ i : Fin p, (fourierBaseRoot (p := p)) ^ ((i : ℕ) * (p - 1 - (i : ℕ)))) *
          fourierCyclotomicDifferenceProduct p := by
            congr 1
            refine Finset.prod_congr rfl ?_
            intro i _
            rw [show (Finset.Ioi i).card = p - 1 - (i : ℕ) by simp,
              ← pow_mul]

omit hp in


theorem sum_range_weightedRootExponent_eq_choose_three (n : ℕ) :
    ∑ i ∈ Finset.range n, i * (n - 1 - i) = n.choose 3 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_sub_one, tsub_self, mul_zero, add_zero]
      calc
        ∑ i ∈ Finset.range n, i * (n - i) =
            ∑ i ∈ Finset.range n, (i * (n - 1 - i) + i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              have hi' : i < n := Finset.mem_range.mp hi
              have hsub : n - i = (n - 1 - i) + 1 := by
                omega
              rw [hsub, mul_add, mul_one]
        _ = (∑ i ∈ Finset.range n, i * (n - 1 - i)) + ∑ i ∈ Finset.range n, i := by
              rw [Finset.sum_add_distrib]
        _ = n.choose 3 + n.choose 2 := by
              rw [ih, Finset.sum_range_id, Nat.choose_two_right]
        _ = (n + 1).choose 3 := by
              rw [Nat.choose_succ_succ' n 2, add_comm]


theorem weightedFourierRootProduct_eq_baseRoot_pow_choose_three :
    (∏ i : Fin p, (fourierBaseRoot (p := p)) ^ ((i : ℕ) * (p - 1 - (i : ℕ)))) =
      (fourierBaseRoot (p := p)) ^ (p.choose 3) := by
  have hprod :
      (∏ i : Fin p, (fourierBaseRoot (p := p)) ^ ((i : ℕ) * (p - 1 - (i : ℕ)))) =
        ∏ i ∈ Finset.range p, (fourierBaseRoot (p := p)) ^ (i * (p - 1 - i)) := by
          simpa using
            (Fin.prod_univ_eq_prod_range
              (f := fun i => (fourierBaseRoot (p := p)) ^ (i * (p - 1 - i))) (n := p))
  rw [hprod, Finset.prod_pow_eq_pow_sum, sum_range_weightedRootExponent_eq_choose_three]



theorem fourierVandermondeProduct_eq_chooseThreeCyclotomicForm :
    fourierVandermondeProduct p =
      (fourierBaseRoot (p := p)) ^ (p.choose 3) * fourierCyclotomicDifferenceProduct p := by
  rw [fourierVandermondeProduct_eq_weightedCyclotomicForm (p := p),
    weightedFourierRootProduct_eq_baseRoot_pow_choose_three (p := p)]



theorem prod_range_singleDifference_mul_shiftedPowers (n : ℕ) (ζ : ℂ) :
    (∏ d ∈ Finset.range n, (ζ ^ (d + 1) - 1)) *
        (∏ d ∈ Finset.range n, (ζ ^ (d + 1) - 1) ^ (n - d)) =
      ∏ d ∈ Finset.range n, (ζ ^ (d + 1) - 1) ^ (n + 1 - d) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro d hd
  have hd' : d < n := Finset.mem_range.mp hd
  have hshift : n + 1 - d = (n - d) + 1 := by
    omega
  simpa [hshift] using (pow_succ' (ζ ^ (d + 1) - 1) (n - d)).symm



theorem finCyclotomicDifferenceProduct_eq_singleDifferenceProduct (n : ℕ) (ζ : ℂ) :
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (ζ ^ ((j : ℕ) - (i : ℕ)) - 1)) =
      ∏ d ∈ Finset.range n, (ζ ^ (d + 1) - 1) ^ (n - d) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
      have hsucc :
          (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i.succ, (ζ ^ ((j : ℕ) - (i.succ : ℕ)) - 1)) =
            ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (ζ ^ ((j : ℕ) - (i : ℕ)) - 1) := by
        refine Finset.prod_congr rfl ?_
        intro i hi
        rw [Fin.prod_Ioi_succ]
        refine Finset.prod_congr rfl ?_
        intro j hj
        simp [Fin.val_succ]
      rw [hsucc]
      have hfirst :
          (∏ j : Fin (n + 1), (ζ ^ ((j : ℕ) + 1) - 1)) =
            ∏ d ∈ Finset.range (n + 1), (ζ ^ (d + 1) - 1) := by
        simpa using
          (Fin.prod_univ_eq_prod_range (f := fun d => (ζ ^ (d + 1) - 1)) (n := n + 1))
      have hfirst' :
          (∏ j : Fin (n + 1),
              (ζ ^ (((j.succ : Fin (n + 2)) : ℕ) - (((0 : Fin (n + 2)) : Fin (n + 2)) : ℕ)) - 1)) =
            ∏ d ∈ Finset.range (n + 1), (ζ ^ (d + 1) - 1) := by
        simpa [Fin.val_succ] using hfirst
      rw [ih, hfirst', Finset.prod_range_succ]
      let a : ℕ → ℂ := fun d => ζ ^ (d + 1) - 1
      calc
        ((∏ d ∈ Finset.range n, a d) * a n) * (∏ d ∈ Finset.range n, a d ^ (n - d)) =
            ((∏ d ∈ Finset.range n, a d) * (∏ d ∈ Finset.range n, a d ^ (n - d))) * a n := by
              ac_rfl
        _ = (∏ d ∈ Finset.range n, a d ^ (n + 1 - d)) * a n := by
              rw [prod_range_singleDifference_mul_shiftedPowers (n := n) (ζ := ζ)]
        _ = (∏ d ∈ Finset.range n, a d ^ (n + 1 - d)) * a n ^ ((n + 1) - n) := by
              simp
        _ = ∏ d ∈ Finset.range (n + 1), a d ^ (n + 1 - d) := by
              rw [Finset.prod_range_succ]


theorem fourierCyclotomicDifferenceProduct_eq_singleDifferenceProduct :
    fourierCyclotomicDifferenceProduct p = fourierCyclotomicSingleDifferenceProduct p := by
  have hbase :
      (∏ i : Fin ((p - 1) + 1), ∏ j ∈ Finset.Ioi i,
          (fourierBaseRoot (p := p) ^ ((j : ℕ) - (i : ℕ)) - 1)) =
        ∏ d ∈ Finset.range (p - 1),
          (fourierBaseRoot (p := p) ^ (d + 1) - 1) ^ (p - 1 - d) :=
    finCyclotomicDifferenceProduct_eq_singleDifferenceProduct
      (n := p - 1) (ζ := fourierBaseRoot (p := p))
  have hp_pred : (p - 1) + 1 = p := Nat.succ_pred_eq_of_pos hp.out.pos
  have hcast :
      (∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
          (fourierBaseRoot (p := p) ^ ((j : ℕ) - (i : ℕ)) - 1)) =
        ∏ d ∈ Finset.range (p - 1),
          (fourierBaseRoot (p := p) ^ (d + 1) - 1) ^ (p - 1 - d) := by
    let P : ℕ → Prop := fun m =>
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
          (fourierBaseRoot (p := p) ^ ((j : ℕ) - (i : ℕ)) - 1)) =
        ∏ d ∈ Finset.range (p - 1),
          (fourierBaseRoot (p := p) ^ (d + 1) - 1) ^ (p - 1 - d)
    have hP : P ((p - 1) + 1) := by
      simpa [P] using hbase
    change P p
    exact hp_pred ▸ hP
  simpa [fourierCyclotomicDifferenceProduct, fourierCyclotomicSingleDifferenceProduct] using hcast



theorem fourierVandermondeProduct_eq_chooseThreeSingleDifferenceForm :
    fourierVandermondeProduct p =
      (fourierBaseRoot (p := p)) ^ (p.choose 3) * fourierCyclotomicSingleDifferenceProduct p := by
  rw [fourierVandermondeProduct_eq_chooseThreeCyclotomicForm (p := p),
    fourierCyclotomicDifferenceProduct_eq_singleDifferenceProduct (p := p)]



theorem det_fourierVandermonde_eq_fourierVandermondeProduct :
    Matrix.det (fourierVandermonde p) = fourierVandermondeProduct p := by
  simp [fourierVandermonde, fourierVandermondeProduct, Matrix.det_vandermonde]



theorem det_normalizedFourierMatrixFin_eq_scale_mul_fourierVandermondeProduct :
    Matrix.det (normalizedFourierMatrixFin p) =
      ((Real.sqrt p : ℂ)⁻¹) ^ p * fourierVandermondeProduct p := by
  rw [normalizedFourierMatrixFin_eq_smul_fourierMatrixFin (p := p), Matrix.det_smul,
    fourierMatrixFin_eq_fourierVandermonde (p := p),
    det_fourierVandermonde_eq_fourierVandermondeProduct]
  simp



theorem det_normalizedDft_eq_scale_mul_fourierVandermondeProduct :
    LinearMap.det (normalizedDft p) =
      ((Real.sqrt p : ℂ)⁻¹) ^ p * fourierVandermondeProduct p := by
  rw [det_normalizedDft_eq_det_normalizedFourierMatrix (p := p),
    det_normalizedFourierMatrix_eq_det_normalizedFourierMatrixFin (p := p)]
  exact det_normalizedFourierMatrixFin_eq_scale_mul_fourierVandermondeProduct (p := p)



theorem det_normalizedDft_eq_weightedCyclotomicForm :
    LinearMap.det (normalizedDft p) =
      ((Real.sqrt p : ℂ)⁻¹) ^ p *
        ((∏ i : Fin p, (fourierBaseRoot (p := p)) ^ ((i : ℕ) * (p - 1 - (i : ℕ)))) *
          fourierCyclotomicDifferenceProduct p) := by
  rw [det_normalizedDft_eq_scale_mul_fourierVandermondeProduct (p := p),
    fourierVandermondeProduct_eq_weightedCyclotomicForm (p := p)]



theorem det_normalizedDft_eq_chooseThreeCyclotomicForm :
    LinearMap.det (normalizedDft p) =
      ((Real.sqrt p : ℂ)⁻¹) ^ p *
        ((fourierBaseRoot (p := p)) ^ (p.choose 3) * fourierCyclotomicDifferenceProduct p) := by
  rw [det_normalizedDft_eq_scale_mul_fourierVandermondeProduct (p := p),
    fourierVandermondeProduct_eq_chooseThreeCyclotomicForm (p := p)]



theorem det_normalizedDft_eq_chooseThreeSingleDifferenceForm :
    LinearMap.det (normalizedDft p) =
      ((Real.sqrt p : ℂ)⁻¹) ^ p *
        ((fourierBaseRoot (p := p)) ^ (p.choose 3) *
          fourierCyclotomicSingleDifferenceProduct p) := by
  rw [det_normalizedDft_eq_chooseThreeCyclotomicForm (p := p),
    fourierCyclotomicDifferenceProduct_eq_singleDifferenceProduct (p := p)]

end SignInvariant

end BernoulliRegular
