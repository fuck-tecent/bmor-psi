import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartShell

/-!
# Algebraic charts along a surjective change of base ring (PG3)

If `R → R'` is surjective and `S` is an `R'`-algebra, an `R`-chart of `S` is an `R'`-chart.
Used to pass from `A` to `Γ(Spec A, ⊤)`.
-/

open MvPolynomial

namespace ParshinFibre.NodeChartBase

variable {R R' S : Type*} [CommRing R] [CommRing R'] [CommRing S] [Algebra R R'] [Algebra R' S]
  [Algebra R S] [IsScalarTower R R' S]

/-- A presentation over `R` gives one over `R'` when `R → R'` is surjective. -/
noncomputable def extendPres {ι σ : Type*} (P : Algebra.Presentation R S ι σ)
    (h : Function.Surjective (algebraMap R R')) : Algebra.Presentation R' S ι σ where
  toGenerators := P.toGenerators.extendScalars (S := R')
  relation i := map (algebraMap R R') (P.relation i)
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val]
    have hval : (P.toGenerators.extendScalars (S := R')).val = P.val := rfl
    rw [hval]
    have hcomp : (aeval (R := R') P.val : MvPolynomial ι R' →+* S).comp
        (map (algebraMap R R')) = (aeval (R := R) P.val : MvPolynomial ι R →+* S) :=
      RingHom.ext fun p => aeval_map_algebraMap R' P.val p
    have hsurj : Function.Surjective (map (σ := ι) (algebraMap R R')) := map_surjective _ h
    have hrange : Set.range (fun i => map (algebraMap R R') (P.relation i)) =
        (map (algebraMap R R')) '' Set.range P.relation := by
      rw [← Set.range_comp]; rfl
    rw [hrange, ← Ideal.map_span, P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    change Ideal.map _ (RingHom.ker (aeval (R := R) P.val : MvPolynomial ι R →+* S)) =
      RingHom.ker (aeval (R := R') P.val : MvPolynomial ι R' →+* S)
    rw [← hcomp, ← RingHom.comap_ker, Ideal.map_comap_of_surjective _ hsurj]

theorem determinant_map {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) R)
    (q : MvPolynomial (Fin (n + 1)) R) :
    ParshinJacobian.determinant (fun i => map (algebraMap R R') (f i))
        (map (algebraMap R R') q) =
      map (algebraMap R R') (ParshinJacobian.determinant f q) := by
  rw [ParshinJacobian.determinant, ParshinJacobian.determinant, RingHom.map_det]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [pderiv_map]

theorem descended_extendPres {n : ℕ} (P : Algebra.Presentation R S (Fin (n + 1)) (Fin n))
    (h : Function.Surjective (algebraMap R R')) (s : S) :
    ParshinJacobian.descended (extendPres P h) s = ParshinJacobian.descended P s := by
  obtain ⟨q, rfl⟩ := P.aeval_val_surjective s
  have hval : (extendPres P h).val = P.val := rfl
  have e1 : aeval (R := R) P.val q = aeval (R := R') (extendPres P h).val
      (map (algebraMap R R') q) := by
    rw [hval, aeval_map_algebraMap]
  conv_lhs => rw [e1, ParshinJacobian.descended_aeval]
  change aeval (extendPres P h).val (ParshinJacobian.determinant
    (fun i => map (algebraMap R R') (P.relation i)) (map (algebraMap R R') q)) = _
  rw [determinant_map, hval, aeval_map_algebraMap, ParshinJacobian.descended_aeval]

theorem algChart_of_surjective (h : Function.Surjective (algebraMap R R'))
    (hc : NodeChartShell.AlgChart R S) : NodeChartShell.AlgChart R' S := by
  obtain ⟨n, P, hP⟩ := hc
  refine ⟨n, extendPres P h, ?_⟩
  have hJ : Ideal.span (Set.range (ParshinJacobian.descended (extendPres P h))) =
      Ideal.span (Set.range (ParshinJacobian.descended P)) := by
    congr 1
    ext x
    simp only [Set.mem_range, descended_extendPres]
  rw [hJ]
  exact Algebra.FormallyUnramified.of_restrictScalars R _ _

end ParshinFibre.NodeChartBase
