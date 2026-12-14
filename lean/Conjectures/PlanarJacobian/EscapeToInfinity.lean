import Mathlib

namespace PlanarEscapeToInfinity

namespace EscapeCover
open Set

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X}

theorem covering_of_proper_local [T2Space E]
    (hp : IsProperMap f) (hl : IsLocalHomeomorph f) : IsCoveringMap f := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn _ hl.isLocalHomeomorphOn
  intro x _
  apply (hp.isCompact_preimage (isCompact_singleton (x := x))).finite
  apply hl.isLocalHomeomorphOn.isDiscrete_of_image
  exact ((Set.subsingleton_singleton (a := x)).anti (Set.image_preimage_subset _ _)).isDiscrete

theorem injective_of_covering [PreconnectedSpace E] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hc : IsCoveringMap f) : Function.Injective f := by
  intro x y hxy
  obtain ⟨s, ⟨hsx, hs⟩, _⟩ :=
    hc.existsUnique_continuousMap_lifts (ContinuousMap.id X) (f x) x rfl
  have eq : s ∘ f = id := by
    apply hc.eq_of_comp_eq (s.continuous.comp hc.continuous) continuous_id _ x hsx
    exact funext fun z => congrFun hs (f z)
  exact (congrFun eq x).symm.trans ((congrArg s hxy).trans (congrFun eq y))

theorem injective_of_proper_local [T2Space E] [PreconnectedSpace E]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : IsProperMap f) (hl : IsLocalHomeomorph f) : Function.Injective f :=
  injective_of_covering (covering_of_proper_local hp hl)

end EscapeCover

namespace EscapeProof
open Set Filter Topology

theorem escape_of_not_proper {E Y : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MetricSpace Y] (f : E → Y) (hf : Continuous f) (hn : ¬IsProperMap f) :
    ∃ (w : Y) (z : ℕ → E), Tendsto (fun n => ‖z n‖) atTop atTop ∧
      Tendsto (f ∘ z) atTop (𝓝 w) := by
  classical
  have bad : ∃ K : Set Y, IsCompact K ∧ ¬IsCompact (f ⁻¹' K) := by
    by_contra! h
    exact hn (isProperMap_iff_isCompact_preimage.mpr ⟨hf, fun {K} hK => h K hK⟩)
  obtain ⟨K,hK,hpre⟩ := bad
  have hu : ¬ Bornology.IsBounded (f ⁻¹' K) := fun hb =>
    hpre (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK.isClosed.preimage hf,hb⟩)
  rw [isBounded_iff_forall_norm_le] at hu
  push Not at hu
  choose x hxK hx using fun n : ℕ => hu (n:ℝ)
  obtain ⟨w,_,σ,hσ,hw⟩ := hK.tendsto_subseq (x:=f ∘ x) hxK
  have hlarge : Tendsto (fun n => ‖x n‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hx n).le) tendsto_natCast_atTop_atTop
  exact ⟨w,x ∘ σ,hlarge.comp hσ.tendsto_atTop,hw⟩

end EscapeProof

namespace EscapeIFT

abbrev Plane := Fin 2 → ℂ

/-- A nonsingular matrix for the strict derivative gives an inverse in a
neighborhood of each point. -/
theorem local_of_matrix_strict {f : Plane → Plane} (J : Plane → Matrix (Fin 2) (Fin 2) ℂ)
    (D : ∀ z, HasStrictFDerivAt f ((Matrix.toLin' (J z)).toContinuousLinearMap) z)
    (det : ∀ z, (J z).det ≠ 0) : IsLocalHomeomorph f := by
  intro z
  have hJ : IsUnit (J z) := (J z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (det z))
  let : Invertible (J z) := hJ.invertible
  let e := ((J z).toLinearEquiv' inferInstance).toContinuousLinearEquiv
  have hf : HasStrictFDerivAt f e.toContinuousLinearMap z := D z
  exact ⟨hf.toOpenPartialHomeomorph f,hf.mem_toOpenPartialHomeomorph_source,
    hf.toOpenPartialHomeomorph_coe.symm⟩

end EscapeIFT

open MvPolynomial

private noncomputable def escape_row_derivative (p : MvPolynomial (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    (Fin 2 → ℂ) →L[ℂ] ℂ :=
  eval z (pderiv 0 p) • ContinuousLinearMap.proj (R := ℂ) 0 +
  eval z (pderiv 1 p) • ContinuousLinearMap.proj (R := ℂ) 1

private theorem escape_poly_hasStrictFDerivAt (p : MvPolynomial (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    HasStrictFDerivAt (fun t => eval t p) (escape_row_derivative p z) z := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have dz : escape_row_derivative (C a) z = 0 := by
      apply ContinuousLinearMap.ext
      intro h
      simp [escape_row_derivative]
    rw [dz]
    simpa only [eval_C] using
      (hasStrictFDerivAt_const (𝕜 := ℂ) a z)
  | add p q hp hq =>
    have f : (fun t : Fin 2 → ℂ => eval t (p+q)) = (fun t => eval t p) + (fun t => eval t q) := by
      funext t
      simp
    have d : escape_row_derivative (p+q) z = escape_row_derivative p z + escape_row_derivative q z := by
      apply ContinuousLinearMap.ext
      intro h
      simp [escape_row_derivative,add_mul]
      ring
    rw [f, d]
    exact hp.add hq
  | mul_X p j hp =>
    have f : (fun t : Fin 2 → ℂ => eval t (p * X j)) = (fun t => eval t p) * (fun t => t j) := by
      funext t
      simp
    have d : escape_row_derivative (p * X j) z =
        eval z p • ContinuousLinearMap.proj (R := ℂ) j + z j • escape_row_derivative p z := by
      apply ContinuousLinearMap.ext
      intro h
      fin_cases j <;> simp [escape_row_derivative, add_mul] <;> ring
    rw [f,d]
    exact hp.mul (hasStrictFDerivAt_apply (𝕜 := ℂ) j z)

private noncomputable def escape_jacobian_matrix (F : Fin 2 → MvPolynomial (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j => eval z (pderiv j (F i))

private theorem escape_map_hasStrictFDerivAt (F : Fin 2 → MvPolynomial (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    HasStrictFDerivAt (fun t i => eval t (F i))
      ((Matrix.toLin' (escape_jacobian_matrix F z)).toContinuousLinearMap) z := by
  apply hasStrictFDerivAt_pi''
  intro i
  have row : (ContinuousLinearMap.proj (R := ℂ) i).comp
      ((Matrix.toLin' (escape_jacobian_matrix F z)).toContinuousLinearMap) = escape_row_derivative (F i) z := by
    apply ContinuousLinearMap.ext
    intro h
    change ((Matrix.toLin' (escape_jacobian_matrix F z)) h) i = _
    rw [Matrix.toLin'_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,escape_jacobian_matrix,escape_row_derivative]
  rw [row]
  exact escape_poly_hasStrictFDerivAt (F i) z

private theorem escape_jacobian_det_ne_zero (F : Fin 2 → MvPolynomial (Fin 2) ℂ)
    (unit : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)))
    (z : Fin 2 → ℂ) : (escape_jacobian_matrix F z).det ≠ 0 := by
  simpa [Matrix.det_fin_two,escape_jacobian_matrix] using (unit.map (eval z)).ne_zero

namespace EscapeEnd
open MvPolynomial
abbrev Plane := Fin 2 → ℂ
abbrev Poly := MvPolynomial (Fin 2) ℂ

theorem axis {f : Plane → Plane} (hf : Function.Injective f) :
    Function.Injective (fun t : ℂ => f (fun j => (0 : Plane) j + t * (![1,0] : Plane) j)) := by
  intro s t h
  have e := congrFun (hf h) (0 : Fin 2)
  simpa using e

end EscapeEnd

end PlanarEscapeToInfinity

open PlanarEscapeToInfinity

theorem Conjectures.PlanarJacobian.EscapeToInfinity : (by
  classical
  exact
    let k := ℂ
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let Eval : (Fin 2 → A) → (Fin 2 → k) → (Fin 2 → k) :=
      fun F a i => MvPolynomial.eval a (F i)
    let Along : (Fin 2 → A) → (Fin 2 → k) → (Fin 2 → k) → k → Fin 2 → k :=
      fun F a v t i => MvPolynomial.eval (fun j => a j + t * v j) (F i)
    let LineCriterion : Prop := ∀ (F : Fin 2 → A) (a v : Fin 2 → k),
      v ≠ 0 → IsUnit (J (F 0) (F 1)) → Function.Injective (Along F a v) → Inv F
    LineCriterion → ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) → ¬ Inv F →
    ∃ (w : Fin 2 → k) (z : ℕ → Fin 2 → k),
      Filter.Tendsto (fun n => ‖z n‖) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => Eval F (z n)) Filter.atTop (nhds w)) := by
  classical
  intro k A X J Inv Eval Along LineCriterion crit F hJ bad
  have loc : IsLocalHomeomorph (Eval F) := EscapeIFT.local_of_matrix_strict
    (escape_jacobian_matrix F) (escape_map_hasStrictFDerivAt F) (escape_jacobian_det_ne_zero F hJ)
  apply EscapeProof.escape_of_not_proper (Eval F) loc.continuous
  intro proper
  apply bad
  apply crit F (0 : Fin 2 → ℂ) (![1,0] : Fin 2 → ℂ) _ hJ
  · exact EscapeEnd.axis (EscapeCover.injective_of_proper_local proper loc)
  · exact fun eq => one_ne_zero (congrFun eq 0)
