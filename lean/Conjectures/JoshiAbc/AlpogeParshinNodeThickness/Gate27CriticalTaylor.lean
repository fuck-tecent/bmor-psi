import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27CriticalSystem
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27CriticalSection

open MvPolynomial Matrix
namespace ParshinThickness

variable {A W σ : Type*} [CommRing A] [CommRing W] [Algebra A W] [Fintype σ]

theorem first_order_difference (x y : MvPolynomial σ A →ₐ[A] W) (I : Ideal W)
    (hc : ∀ l : σ, x (X l) - y (X l) ∈ I) (p : MvPolynomial σ A) :
    let π := Ideal.Quotient.mkₐ A (I^2)
    π (x p) - π (y p) = direction (π.comp y) (fun l => π (x (X l)) - π (y (X l))) p := by
  classical
  intro π
  have allp (z : MvPolynomial σ A) : x z - y z ∈ I := by
    have he : (Ideal.Quotient.mkₐ A I).comp x = (Ideal.Quotient.mkₐ A I).comp y := by
      ext l
      exact Ideal.Quotient.eq.mpr (hc l)
    exact Ideal.Quotient.eq.mp (AlgHom.congr_fun he z)
  induction p using MvPolynomial.induction_on with
  | C r =>
    change π (x (algebraMap A _ r)) - π (y (algebraMap A _ r)) = _
    rw [x.commutes, y.commutes, sub_self]
    simp [direction_apply]
  | add p q hp hq =>
    simp only [map_add]
    rw [← hp, ← hq]
    abel
  | mul_X p l hp =>
    have hprod : (π (x p) - π (y p)) * (π (x (X l)) - π (y (X l))) = 0 := by
      rw [← map_sub, ← map_sub, ← map_mul]
      change Ideal.Quotient.mk _ _ = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [pow_two]
      exact Ideal.mul_mem_mul (allp p) (hc l)
    have he : direction (π.comp y) (fun j => π (x (X j)) - π (y (X j))) (X l) =
        π (x (X l)) - π (y (X l)) := by simp [direction_apply, pderiv_X, Pi.single_apply]
    rw [direction_mul, he, ← hp, map_mul, map_mul, map_mul, map_mul]
    simp only [AlgHom.comp_apply]
    linear_combination hprod

namespace Square
variable {A B C : Type} [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
  {n : ℕ} (P : Algebra.Presentation A B (Fin (n+1+1)) (Fin (n+1)))
  (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))

noncomputable abbrev jacPolys := Matrix.of fun k l => pderiv l (P.relation k)
noncomputable abbrev pivotPoly := ((jacPolys P).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det

theorem quotient_pivotPoly : Ideal.Quotient.mk _ (pivotPoly P i a j) = Surface.minor P i a j := by
  let F := Surface.ambientPresentation P i a j
  change _ = F.jacobian
  rw [F.jacobian_eq_jacobiMatrix_det]
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  apply congrArg (Ideal.Quotient.mk _)
  rw [← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext l r
  simp [jacPolys, Algebra.PreSubmersivePresentation.jacobiMatrix_apply, F,
    Surface.ambientPresentation, Algebra.Presentation.naive, Surface.retained]

theorem pivot_at_critical_section : IsUnit (aeval (criticalCoordinate27 P i a j) (pivotPoly P i a j)) := by
  rw [← criticalCoordinate27_ambient, quotient_pivotPoly]
  exact ((IsLocalization.Away.algebraMap_isUnit (Surface.minor P i a j)).map (criticalSurface27 P i a j))

theorem difference_mem_sq (x y : P.Ring →ₐ[A] C) (I : Ideal C)
    (hc : ∀ l, x (X l) - y (X l) ∈ I)
    (hx : ∀ l, x (P.relation (i.succAbove l)) = 0)
    (hy : ∀ l, y (P.relation (i.succAbove l)) = 0)
    (hma : y (minorPolynomial27 P a) = 0) (hmc : y (minorPolynomial27 P (a.succAbove j)) = 0)
    (hunit : IsUnit (y (pivotPoly P i a j))) :
    x (P.relation i) - y (P.relation i) ∈ I^2 := by
  let π := Ideal.Quotient.mkₐ A (I^2)
  let g := π.comp y
  let J := (jacPolys P).map g.toRingHom
  let v := fun k : Fin (n+1+1) => π (x (X k)) - π (y (X k))
  have hd (l) : (J *ᵥ v) l = π (x (P.relation l)) - π (y (P.relation l)) := by
    rw [first_order_difference x y I hc (P.relation l)]
    change (∑ k, g (pderiv k (P.relation l)) * v k) = direction g v (P.relation l)
    simp only [direction_apply, mul_comm]
  have hdel (l) (h : y (minorPolynomial27 P l) = 0) : deletingMinor J l = 0 := by
    rw [← show g (minorPolynomial27 P l) = deletingMinor J l from
      RingHom.map_det_submatrix g.toRingHom (jacPolys P) id l.succAbove]
    change π (y (minorPolynomial27 P l)) = 0
    rw [h, map_zero]
  have hu : IsUnit (J.submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det := by
    rw [← RingHom.map_det_submatrix g.toRingHom (jacPolys P)]
    exact hunit.map π.toRingHom
  have hretain (l) : (J *ᵥ v) (i.succAbove l) = 0 := by rw [hd, hx, hy, sub_self]
  have hz := missing_row_kills_vector J i a j hu (hdel a hma) (hdel _ hmc) v hretain
  rw [hd, ← map_sub] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp hz

/-- After any base change carrying the critical section, subtracting the
critical value kills the entire linear term along the section. -/
theorem equation_minus_section_value_mem_sq
    (x : Surface.LocalSurface P i a j →ₐ[A] C) (b : CriticalBase27 P i a j →ₐ[A] C)
    (σ : C →ₐ[A] CriticalBase27 P i a j)
    (hx : σ.comp x = criticalSurface27 P i a j)
    (hb : σ.comp b = AlgHom.id A (CriticalBase27 P i a j)) :
    x (Surface.localEquation P i a j) - b (criticalSurface27 P i a j (Surface.localEquation P i a j))
      ∈ (RingHom.ker σ.toRingHom)^2 := by
  let E := CriticalBase27 P i a j
  let l := IsScalarTower.toAlgHom A (Surface.Ambient P i) (Surface.LocalSurface P i a j)
  let π := Ideal.Quotient.mkₐ A (Surface.ideal P i)
  let X' := (x.comp l).comp π
  let y := b.comp (aeval (criticalCoordinate27 P i a j))
  have he (p : P.Ring) : y p = b (criticalSurface27 P i a j (l (π p))) :=
    congrArg b (criticalCoordinate27_ambient P i a j p).symm
  have hc (k) : X' (X k) - y (X k) ∈ RingHom.ker σ.toRingHom := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, he]
    exact (AlgHom.congr_fun hx _).trans (AlgHom.congr_fun hb _).symm
  have hr (r) : π (P.relation (i.succAbove r)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self r))
  have hxr (r) : X' (P.relation (i.succAbove r)) = 0 := by
    change x (l (π _)) = 0
    rw [hr, map_zero, map_zero]
  have hs (r : Fin (n+1+1)) : y (criticalSystem27 P i a j r) = 0 := by
    change b (aeval _ _) = 0
    rw [criticalCoordinate27_zero, map_zero]
  have hz := difference_mem_sq P i a j X' y (RingHom.ker σ.toRingHom) hc hxr
    (fun r => hs r.succ.succ) (hs 0) (hs (Fin.succ 0))
    ((pivot_at_critical_section P i a j).map b.toRingHom)
  rw [he] at hz
  exact hz

open scoped TensorProduct in
noncomputable def tensorSectionMap :
    (CriticalBase27 P i a j ⊗[A] Surface.LocalSurface P i a j) →ₐ[A] CriticalBase27 P i a j :=
  Algebra.TensorProduct.lift (AlgHom.id A _) (criticalSurface27 P i a j) (fun _ _ => Commute.all _ _)

open scoped TensorProduct in
def TensorDifferenceInSquare {S E : Type} [CommRing S] [CommRing E] [Algebra A S] [Algebra A E]
    (f : S →ₐ[A] E) (F : S) : Prop :=
  let σ := Algebra.TensorProduct.lift (AlgHom.id A E) f (fun _ _ => Commute.all _ _)
  (1 : E) ⊗ₜ[A] F - (f F) ⊗ₜ[A] (1 : S) ∈ (RingHom.ker σ.toRingHom)^2

open scoped TensorProduct in
private theorem tensor_from_comparison {S E : Type} [CommRing S] [CommRing E] [Algebra A S] [Algebra A E]
    (f : S →ₐ[A] E) (F : S)
    (h : ∀ (x : S →ₐ[A] E ⊗[A] S) (b : E →ₐ[A] E ⊗[A] S) (r : (E ⊗[A] S) →ₐ[A] E),
      r.comp x = f → r.comp b = AlgHom.id A E → x F - b (f F) ∈ (RingHom.ker r.toRingHom)^2) :
    TensorDifferenceInSquare f F :=
  h Algebra.TensorProduct.includeRight Algebra.TensorProduct.includeLeft _
    (Algebra.TensorProduct.lift_comp_includeRight' (AlgHom.id A E) f (fun _ _ => Commute.all _ _))
    (Algebra.TensorProduct.lift_comp_includeLeft (AlgHom.id A E) f (fun _ _ => Commute.all _ _))

theorem tensor_equation_minus_value_mem_sq :
    TensorDifferenceInSquare (criticalSurface27 P i a j) (Surface.localEquation P i a j) :=
  tensor_from_comparison _ _ (equation_minus_section_value_mem_sq P i a j)

end Square
end ParshinThickness
