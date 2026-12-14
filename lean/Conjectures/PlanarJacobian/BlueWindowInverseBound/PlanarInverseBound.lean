import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

noncomputable section
namespace BlueWindowClass

open MvPolynomial Finsupp
open scoped Matrix

section InverseDegreeBound

variable {k : Type*} [Field k]

private abbrev Plane2 (k : Type*) [Field k] := MvPolynomial (Fin 2) k

private theorem quotient_bound (g s : Polynomial k) (hs : s ≠ 0)
    (x : AdjoinRoot g) (ann : Polynomial.aeval x s = 0)
    (p : Polynomial k) (gen : Polynomial.aeval x p = AdjoinRoot.root g) :
    g.natDegree ≤ s.natDegree := by
  classical
  let f := AdjoinRoot.liftAlgHom s (Algebra.ofId k (AdjoinRoot g)) x ann
  have hr : AdjoinRoot.root g ∈ f.range := ⟨AdjoinRoot.mk s p, gen⟩
  have ht : f.range = ⊤ := top_unique (by
    rw [← AdjoinRoot.adjoinRoot_eq_top]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hr))
  letI : Module.Finite k (AdjoinRoot s) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hs)
  have h := LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap)
    (show Function.Surjective f from fun y => show y ∈ f.range from
      ht.symm ▸ (show y ∈ (⊤ : Subalgebra k (AdjoinRoot g)) from trivial))
  rw [← finrank_quotient_span_eq_natDegree (f := g), ← finrank_quotient_span_eq_natDegree (f := s)]
  exact h

private def ray (v : Fin 2 → k) : Plane2 k →ₐ[k] Polynomial k :=
  aeval (fun i => Polynomial.C (v i) * Polynomial.X)

private theorem ray_monomial (v : Fin 2 → k) (e : Fin 2 →₀ ℕ) (a : k) :
    ray v (monomial e a) =
      Polynomial.C (a * v 0 ^ e 0 * v 1 ^ e 1) * Polynomial.X ^ (e 0 + e 1) := by
  classical
  simp [ray, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_pow, pow_add]
  ring

private theorem ray_coeff (v : Fin 2 → k) (F : Plane2 k) (n : ℕ) :
    (ray v F).coeff n = eval v (homogeneousComponent n F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add P Q hp hq => simp [hp, hq]
  | monomial e a =>
    rw [ray_monomial]
    have hh := isHomogeneous_monomial (σ := Fin 2) a (show e.degree = e.degree from rfl)
    rw [homogeneousComponent_of_mem hh]
    simp only [Finsupp.degree_eq_sum, Fin.sum_univ_two, Polynomial.coeff_C_mul_X_pow]
    by_cases h : n = e 0 + e 1
    · simp [h, eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]
    · simp [h, Ne.symm h]

private theorem ray_bound (v : Fin 2 → k) (F : Plane2 k) : (ray v F).natDegree ≤ F.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [ray_coeff, homogeneousComponent_eq_zero _ _ hn, map_zero]

private theorem ray_select [Infinite k] (F : Plane2 k) (hF : F ≠ 0) (i : Fin 2) :
    ∃ v : Fin 2 → k, v i ≠ 0 ∧ (ray v F).natDegree = F.totalDegree := by
  classical
  let T := homogeneousComponent F.totalDegree F
  have ht : T ≠ 0 := by
    obtain ⟨e, he, hm⟩ := F.support.exists_mem_eq_sup (by simpa) (fun e => e.degree)
    change F.totalDegree = e.degree at hm
    intro hz
    have hh := congrArg (fun P : Plane2 k => P.coeff e) hz
    exact (MvPolynomial.mem_support_iff.mp he) (by simpa [T, coeff_homogeneousComponent, hm] using hh)
  have ne : X i * T ≠ 0 := mul_ne_zero (X_ne_zero i) ht
  have ex : ∃ v : Fin 2 → k, eval v (X i * T) ≠ 0 := by
    by_contra! h
    apply ne
    apply MvPolynomial.funext
    simpa using h
  obtain ⟨v, hv⟩ := ex
  rw [map_mul, eval_X] at hv
  refine ⟨v, left_ne_zero_of_mul hv, le_antisymm (ray_bound ..) ?_⟩
  apply Polynomial.le_natDegree_of_ne_zero
  rw [ray_coeff]
  exact right_ne_zero_of_mul hv

private theorem ray_one (v : Fin 2 → k) (P : Plane2 k) :
    (ray v P).coeff 1 = v 0 * constantCoeff (pderiv 0 P) + v 1 * constantCoeff (pderiv 1 P) := by
  let H := homogeneousComponent 1 P
  have hh : H.IsHomogeneous 1 := homogeneousComponent_isHomogeneous ..
  have der (j) : pderiv j H = C (constantCoeff (pderiv j P)) := by
    have h0 : (pderiv j H).IsHomogeneous 0 := hh.pderiv
    rw [totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr h0)]
    congr 1
    change (pderiv j H).coeff 0 = (pderiv j P).coeff 0
    simp [H, coeff_pderiv, coeff_homogeneousComponent, Finsupp.degree_single]
  have eu := hh.sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, one_smul] at eu
  rw [ray_coeff]
  change eval v H = _
  rw [← eu, der, der]
  simp

private theorem inverse_bound_normal [Infinite k] (F G : Fin 2 → Plane2 k) (D : ℕ)
    (hf : ∀ i, (F i).totalDegree ≤ D)
    (normal : ∀ i j, constantCoeff (pderiv j (F i)) = if i = j then 1 else 0)
    (inv : ∀ i, bind₁ G (F i) = X i) (i : Fin 2) : (G i).totalDegree ≤ D := by
  classical
  by_cases hG : G i = 0
  · simp [hG]
  obtain ⟨v, hv, top⟩ := ray_select (G i) hG i
  let j : Fin 2 := 1 - i
  have neq : i ≠ j := by fin_cases i <;> decide
  have cases2 (a : Fin 2) : a = i ∨ a = j := by fin_cases i <;> fin_cases a <;> decide
  let u : Fin 2 → k := fun a => if a = i then 0 else 1
  let g := ray v (G i)
  let h := ray v (G j)
  let x := AdjoinRoot.mk g h
  let f := fun a => ray u (F a)
  let s := Polynomial.C (v i) * f j - Polynomial.C (v j) * f i
  have hlin (a) : (f a).coeff 1 = u a := by
    rw [show f a = ray u (F a) from rfl, ray_one]
    simp only [normal]
    fin_cases a <;> simp
  have hs : s ≠ 0 := by
    intro hz
    have h1 := congrArg (fun p : Polynomial k => p.coeff 1) hz
    simp [s, Polynomial.coeff_C_mul, hlin, u, neq.symm, hv] at h1
  have eqhom : (Polynomial.aeval x).comp (ray u) =
      ((AdjoinRoot.mkₐ g).comp (ray v)).comp (bind₁ G) := by
    apply MvPolynomial.algHom_ext
    intro a
    change Polynomial.aeval x (ray u (X a)) = AdjoinRoot.mk g (ray v (bind₁ G (X a)))
    rw [bind₁_X_right, show ray u (X a) = Polynomial.C (u a) * Polynomial.X from aeval_X ..]
    rcases cases2 a with hi | hj
    · subst a
      change _ = AdjoinRoot.mk g g
      simp [u, AdjoinRoot.mk_self]
    · subst a
      change _ = x
      simp [u, neq.symm]
  have img (a) : Polynomial.aeval x (f a) = AdjoinRoot.of g (v a) * AdjoinRoot.root g := by
    have eq := DFunLike.congr_fun eqhom (F a)
    simpa [f, AlgHom.comp_apply, inv, ray] using eq
  have ann : Polynomial.aeval x s = 0 := by
    simp only [s, map_sub, map_mul, Polynomial.aeval_C, img, AdjoinRoot.algebraMap_eq]
    ring
  have gen : Polynomial.aeval x (Polynomial.C (v i)⁻¹ * f i) = AdjoinRoot.root g := by
    rw [map_mul, Polynomial.aeval_C, img, AdjoinRoot.algebraMap_eq, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hv, map_one, one_mul]
  have deg := quotient_bound g s hs x ann _ gen
  rw [← top]
  apply deg.trans
  apply (Polynomial.natDegree_sub_le ..).trans
  apply max_le
  · exact (Polynomial.natDegree_C_mul_le ..).trans ((ray_bound ..).trans (hf j))
  · exact (Polynomial.natDegree_C_mul_le ..).trans ((ray_bound ..).trans (hf i))

private theorem bind_deg_le_one (L : Fin 2 → Plane2 k) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (P : Plane2 k) : (bind₁ L P).totalDegree ≤ P.totalDegree := by
  classical
  rw [P.as_sum, map_sum, ← P.as_sum]
  apply totalDegree_finsetSum_le
  intro v hv
  have deg := le_totalDegree hv
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at deg
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, bind₁_X_right, bind₁_C_right]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact (totalDegree_mul _ _).trans
    ((Nat.add_le_add ((totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (v 0) (hL 0)))
      ((totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (v 1) (hL 1)))).trans deg)

theorem planar_inverse_degree_bound [CharZero k] (F G : Fin 2 → Plane2 k)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)))
    (hGF : (fun i => bind₁ G (F i)) = X) :
    ∀ i, (G i).totalDegree ≤ max (F 0).totalDegree (F 1).totalDegree := by
  classical
  set d := max (F 0).totalDegree (F 1).totalDegree
  have hF_le : ∀ i : Fin 2, (F i).totalDegree ≤ d := by
    intro i; fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  let M : Matrix (Fin 2) (Fin 2) k := fun i j => constantCoeff (pderiv j (F i))
  let N : Fin 2 → Plane2 k := fun i =>
    Finset.univ.sum (fun j : Fin 2 => C ((M⁻¹) i j) * (F j - C (constantCoeff (F j))))
  have hMu : IsUnit M.det := by
    let D : Matrix (Fin 2) (Fin 2) (Plane2 k) := fun i j => pderiv j (F i)
    have hDetD : D.det = pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1) := by
      rw [Matrix.det_fin_two]
    have hDetM : M.det = constantCoeff D.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp [M, D]
    rw [hDetM]; exact (hDetD ▸ hJ).map constantCoeff
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMu
  have hM'M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMu
  have hN_normal : ∀ i j, constantCoeff (pderiv j (N i)) = if i = j then 1 else 0 := by
    intro i j
    have h1 : constantCoeff (pderiv j (N i)) = (M⁻¹ * M) i j := by
      rw [Matrix.mul_apply]
      simp [N, M, map_sum, pderiv_mul, pderiv_C]
    rw [h1, hM'M, Matrix.one_apply]
  let L : Fin 2 → Plane2 k := fun i =>
    Finset.univ.sum (fun j : Fin 2 => C (M i j) * X j) + C (constantCoeff (F i))
  let Linv : Fin 2 → Plane2 k := fun i =>
    Finset.univ.sum (fun j : Fin 2 => C ((M⁻¹) i j) * (X j - C (constantCoeff (F j))))
  have hLinv_deg : ∀ i, (Linv i).totalDegree ≤ 1 := by
    intro i
    apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add, sub_eq_add_neg, ← map_neg]
    exact (totalDegree_add _ _).trans (max_le (by simp) (by rw [totalDegree_C]; exact Nat.zero_le _))
  have hN_deg : ∀ i, (N i).totalDegree ≤ d := by
    intro i
    apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add, sub_eq_add_neg, ← map_neg]
    exact (totalDegree_add _ _).trans (max_le (hF_le j) (by rw [totalDegree_C]; exact Nat.zero_le _))
  have hLinv_F : ∀ i, bind₁ F (Linv i) = N i := by
    intro i
    simp only [Linv, N, map_sum, map_mul, map_sub, bind₁_C_right, bind₁_X_right]
  have hL_Linv : ∀ i, bind₁ Linv (L i) = X i := by
    intro i
    simp only [L, Linv, map_add, map_sum, map_mul, bind₁_C_right, bind₁_X_right]
    have h1 : (∑ j : Fin 2, C (M i j) * ∑ l : Fin 2, C ((M⁻¹) j l) * (X l - C (constantCoeff (F l)))) =
        ∑ l : Fin 2, C ((M * M⁻¹) i l) * (X l - C (constantCoeff (F l))) := by
      simp only [Finset.mul_sum, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [h1, hMM]
    simp only [Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [sub_add_cancel]
  let H : Fin 2 → Plane2 k := fun i => bind₁ L (G i)
  have hHN : ∀ i, bind₁ H (N i) = X i := by
    intro i
    have hHL : bind₁ H (N i) = bind₁ L (bind₁ G (N i)) := by
      rw [← bind₁_bind₁]
    rw [hHL]
    have hGN : bind₁ G (N i) = Linv i := by
      rw [← hLinv_F i, bind₁_bind₁, hGF, bind₁_X_left, AlgHom.id_apply]
    rw [hGN]
    simp only [Linv, L, map_sum, map_mul, map_sub, bind₁_C_right, bind₁_X_right]
    have h2 : (∑ j : Fin 2, C ((M⁻¹) i j) * ((∑ l : Fin 2, C (M j l) * X l + C (constantCoeff (F j))) -
        C (constantCoeff (F j)))) = ∑ l : Fin 2, C ((M⁻¹ * M) i l) * X l := by
      simp only [add_sub_cancel_right, Finset.mul_sum, Matrix.mul_apply, map_sum, map_mul,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [h2, hM'M]
    simp only [Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> simp
  have hH_le : ∀ i, (H i).totalDegree ≤ d :=
    inverse_bound_normal N H d hN_deg hN_normal hHN
  intro i
  have hG_eq : G i = bind₁ Linv (H i) := by
    dsimp only [H]
    rw [bind₁_bind₁]
    have : (fun j => bind₁ Linv (L j)) = X := funext hL_Linv
    rw [this, bind₁_X_left, AlgHom.id_apply]
  rw [hG_eq]
  exact (bind_deg_le_one Linv hLinv_deg (H i)).trans (hH_le i)

end InverseDegreeBound

end BlueWindowClass
