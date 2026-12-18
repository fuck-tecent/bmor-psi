import Mathlib

namespace ATB

open Finset
noncomputable section

private def swapEval : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then -MvPolynomial.X 1 else MvPolynomial.X 0)

private lemma swapLinear (u v : ℂ) :
    swapEval ((Polynomial.C u + Polynomial.C v * Polynomial.X).homogenize 1) =
      MvPolynomial.C u * MvPolynomial.X 0 - MvPolynomial.C v * MvPolynomial.X 1 := by
  simp [swapEval, Polynomial.homogenize_X, MvPolynomial.algebraMap_eq, sub_eq_add_neg]

theorem lift_indep {n : ℕ} (ψ : Fin n → Fin n → Fin 2 → ℂ)
    (Z : Fin n → Fin n → MvPolynomial (Fin 2) ℂ)
    (hZ : ∀ i j, i ≠ j → ∃ c : ℂ, c ≠ 0 ∧ Z i j = MvPolynomial.C c *
      (MvPolynomial.C (ψ i j 0) * MvPolynomial.X 0 -
      MvPolynomial.C (ψ i j 1) * MvPolynomial.X 1))
    (hli : LinearIndependent ℂ (fun i => ∏ j ∈ Finset.univ.erase i, Z i j)) :
    LinearIndependent ℂ (fun i => ∏ j ∈ Finset.univ.erase i,
      (Polynomial.C (ψ i j 0) + Polynomial.C (ψ i j 1) * Polynomial.X)) := by
  classical
  let P := fun i j => Polynomial.C (ψ i j 0) + Polynomial.C (ψ i j 1) * Polynomial.X
  let H := swapEval.toLinearMap.comp (Polynomial.homogenizeLM (R := ℂ) (n - 1))
  let V := fun i => ∏ j ∈ univ.erase i, P i j
  have he (i : Fin n) : ∃ w : ℂˣ, (∏ j ∈ univ.erase i, Z i j) = w • H (V i) := by
    have hd (j : Fin n) (_ : j ∈ univ.erase i) : (P i j).natDegree ≤ 1 := by
      apply Polynomial.natDegree_add_le_of_degree_le
      · simp
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hprod := Polynomial.homogenize_finsetProd (s := univ.erase i)
      (p := P i) (n := fun _ => 1) hd
    simp only [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),card_univ,
      Fintype.card_fin, Nat.cast_id] at hprod
    have hw : ∀ j : Fin n, ∃ c : ℂˣ, i ≠ j → Z i j =
        MvPolynomial.C (c:ℂ) * swapEval ((P i j).homogenize 1) := by
      intro j
      by_cases h : i = j
      · exact ⟨1, fun e => (e h).elim⟩
      obtain ⟨c,hc,hc'⟩ := hZ i j h
      exact ⟨Units.mk0 c hc,fun _ => by rw [hc']; unfold P; rw [swapLinear]; rfl⟩
    choose c hc using hw
    refine ⟨∏ j ∈ univ.erase i, c j, ?_⟩
    change _ = (↑(∏ j ∈ univ.erase i, c j) : ℂ) • swapEval ((V i).homogenize (n-1))
    unfold V
    rw [hprod,map_prod,← MvPolynomial.C_mul',Units.coe_prod,map_prod,← prod_mul_distrib]
    exact prod_congr rfl fun j hj => hc j (mem_erase.mp hj).1.symm
  choose w hw using he
  change LinearIndependent ℂ V
  apply LinearIndependent.of_comp H
  apply (LinearIndependent.units_smul_iff (H ∘ V) w).mp
  rw [show w • (H ∘ V) = (fun i => ∏ j ∈ univ.erase i, Z i j) from funext fun i => (hw i).symm]
  exact hli

end
end ATB
