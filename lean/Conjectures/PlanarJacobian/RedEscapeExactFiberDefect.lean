import Mathlib
import Conjectures.PlanarJacobian.EscapeToInfinity
import Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheets

/-
Statement from L-planar-jacobian-red-escape-exact-fiber-defect.
We combine the generic fiber count of @384615666's
RedLinearProjectionSeparatesSheets (de931260a) with the local inverse
argument of @irosphis's EscapeToInfinity (87125f10e). The argument on
bounded neighborhoods and compact complements works for arbitrary
local homeomorphisms of the plane with a dense set of fibers of a
fixed finite size. License: Apache-2.0.
-/

noncomputable section
namespace FiberDefect
open Set Filter Topology MvPolynomial

abbrev Plane := Fin 2 → ℂ
abbrev Poly := MvPolynomial (Fin 2) ℂ
def ev (F : Fin 2 → Poly) (x : Plane) : Plane := fun i => eval x (F i)
def fiber (f : Plane → Plane) (w : Plane) := {x | f x = w}
def escape (f : Plane → Plane) (w : Plane) := ∃ z : ℕ → Plane,
  Tendsto (fun n => ‖z n‖) atTop atTop ∧ Tendsto (fun n => f (z n)) atTop (𝓝 w)
def J (P Q : Poly) := pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q
def Inv (F : Fin 2 → Poly) := ∃ G : Fin 2 → Poly,
  (fun i => bind₁ F (G i)) = X ∧ (fun i => bind₁ G (F i)) = X
abbrev L := FractionRing Poly
abbrev fieldOf (F : Fin 2 → Poly) := IntermediateField.adjoin ℂ
  (Set.range fun i => algebraMap Poly L (F i))
abbrev degree (F : Fin 2 → Poly) := Module.finrank (fieldOf F) L
def general (f : Plane → Plane) (d : ℕ) :=
  Dense {w | (fiber f w).Finite ∧ (fiber f w).ncard = d}

-- Polynomial differentiation and the local inverse theorem are adapted
-- under Apache-2.0 from @irosphis, EscapeToInfinity
-- (87125f10ee79296e7732233ece3a84bf9ac33fbd).
section EscapeLocal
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

theorem local_ev (F : Fin 2 → Poly) (hJ : IsUnit (J (F 0) (F 1))) :
    IsLocalHomeomorph (ev F) :=
  PlanarEscapeToInfinity.EscapeIFT.local_of_matrix_strict
    (escape_jacobian_matrix F) (escape_map_hasStrictFDerivAt F) (escape_jacobian_det_ne_zero F hJ)

theorem disjoint_open (f : Plane → Plane) (hl : IsLocalHomeomorph f) (s : Finset Plane) :
    ∃ (U : s → Set Plane) (R : ℝ), (∀ i, i.val ∈ U i) ∧ (∀ i, IsOpen (U i)) ∧
      (∀ i, Set.InjOn f (U i)) ∧ (∀ i, ∀ x ∈ U i, ‖x‖ ≤ R) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  obtain ⟨V, hV, hd⟩ := s.finite_toSet.t2_separation
  obtain ⟨R, hR⟩ := s.finite_toSet.isBounded.exists_norm_le
  let U (i : s) := V i.val ∩ (hl.localInverseAt i.val).target ∩ {x : Plane | ‖x‖ < R + 1}
  refine ⟨U, R + 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨⟨(hV _).1, hl.self_mem_localInverseAt_target⟩,
      (hR _ i.property).trans_lt (lt_add_one R)⟩
  · intro i
    exact ((hV _).2.inter (hl.localInverseAt i.val).open_target).inter
      (isOpen_lt continuous_norm continuous_const)
  · intro i
    exact hl.injOn_localInverseAt_target.mono (fun _ h => h.1.2)
  · intro i x hx
    exact le_of_lt hx.2
  · intro i l hil
    have h : Disjoint (V i.val) (V l.val) :=
      hd i.property l.property (fun e => hil (Subtype.ext e))
    exact h.mono (fun _ h => h.1.1) (fun _ h => h.1.1)

end EscapeLocal

private lemma analytic_eval (g : Poly) (z : Plane) :
    AnalyticAt ℂ (fun x : Plane => eval x g) z := by
  induction g using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (analyticAt_const (𝕜 := ℂ) (v := a) (x := z))
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul ((ContinuousLinearMap.proj i : Plane →L[ℂ] ℂ).analyticAt z)

private lemma dense_compl_poly (g : Poly) (hg : g ≠ 0) :
    Dense {w : Plane | eval w g ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x,hx⟩
  by_contra hh
  apply hg
  have he : (fun y : Plane => eval y g) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact of_not_not fun hn => hh ⟨y,hy,hn⟩
  have ha : AnalyticOnNhd ℂ (fun y : Plane => eval y g) univ := fun z _ => analytic_eval g z
  have hb : AnalyticOnNhd ℂ (fun _ : Plane => (0 : ℂ)) univ := fun _ _ => analyticAt_const
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  exact congrFun (ha.eq_of_eventuallyEq hb he) y

-- Use the generic sheet count in RedLinearProjectionSeparatesSheets,
-- by @384615666 (de931260a784a3206abea7b1b528497ce47e58d9).
theorem general_ev (F : Fin 2 → Poly) (hJ : IsUnit (J (F 0) (F 1))) (hbad : ¬ Inv F) :
    general (ev F) (FiberDefect.degree F) := by
  obtain ⟨g, _, hg, _, hgen⟩ :=
    (Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheets F hJ hbad).2 1 0
      (Or.inl one_ne_zero)
  apply (dense_compl_poly g hg).mono
  intro w hw
  obtain ⟨S, hcard, hS, _⟩ := hgen w hw
  have h : fiber (ev F) w = (S : Set Plane) := by
    ext z
    exact (hS z).symm
  change (fiber (ev F) w).Finite ∧ (fiber (ev F) w).ncard = _
  rw [h, Set.ncard_coe_finset]
  exact ⟨S.finite_toSet,hcard⟩

-- A prescribed finite set in the fiber persists in a fixed bounded
-- region over a whole neighborhood of the target point.
private theorem persist_near (f : Plane → Plane) (hl : IsLocalHomeomorph f)
    (w : Plane) (s : Finset Plane) (hs : (s : Set Plane) ⊆ fiber f w) :
    ∃ (V : Set Plane) (R : ℝ), IsOpen V ∧ w ∈ V ∧
      ∀ y ∈ V, ∃ T : Set Plane, T ⊆ fiber f y ∧ T.ncard = s.card ∧ ∀ x ∈ T, ‖x‖ ≤ R := by
  classical
  obtain ⟨U,R,hu,ho,_,hb,hd⟩ := disjoint_open f hl s
  refine ⟨⋂ i, f '' (U i), R, isOpen_iInter_of_finite (fun i => hl.isOpenMap _ (ho i)),
    mem_iInter.mpr (fun i => ⟨i.val, hu i, hs i.property⟩), ?_⟩
  intro y hy
  have h (i : s) : ∃ x ∈ U i, f x = y := mem_iInter.mp hy i
  choose x hx hxy using h
  have hi : Function.Injective x := by
    intro i j he
    by_contra hn
    exact disjoint_left.mp (hd hn) (hx i) (he.symm ▸ hx j)
  refine ⟨Set.range x, ?_, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hxy i
  · rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_coe]
  · rintro _ ⟨i,rfl⟩
    exact hb i _ (hx i)

private theorem bound_fibers (f : Plane → Plane) (d : ℕ) (hl : IsLocalHomeomorph f)
    (hg : general f d) (w : Plane) : (fiber f w).Finite ∧ (fiber f w).ncard ≤ d := by
  classical
  have small (s : Finset Plane) (hs : (s : Set Plane) ⊆ fiber f w) : s.card ≤ d := by
    obtain ⟨V,_,ho,hw,hV⟩ := persist_near f hl w s hs
    obtain ⟨y,⟨hyf,hyc⟩,hy⟩ := Dense.exists_mem_open hg ho ⟨w,hw⟩
    obtain ⟨T,hT,hc,_⟩ := hV y hy
    exact hc.symm.le.trans ((Set.ncard_le_ncard hT hyf).trans hyc.le)
  have hfin : (fiber f w).Finite := by
    by_contra hinf
    obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hinf (d+1)
    exact Nat.not_succ_le_self d (hc.symm.le.trans (small s hs))
  refine ⟨hfin, ?_⟩
  have h := small hfin.toFinset (by rw [hfin.coe_toFinset])
  rwa [← Set.ncard_coe_finset, hfin.coe_toFinset] at h

-- If all d points survive over w, their bounded continuations exhaust
-- every nearby fiber, including exceptional fibers.
private theorem lt_of_escape (f : Plane → Plane) (d : ℕ) (hl : IsLocalHomeomorph f)
    (hg : general f d) (w : Plane) (he : escape f w) : (fiber f w).ncard < d := by
  classical
  obtain ⟨z,hz,hfz⟩ := he
  have hfin := (bound_fibers f d hl hg w).1
  obtain ⟨V,R,ho,hw,hV⟩ := persist_near f hl w hfin.toFinset (by rw [hfin.coe_toFinset])
  obtain ⟨n,hn,hn'⟩ := ((hz.eventually (eventually_gt_atTop R)).and
    (hfz.eventually (ho.eventually_mem hw))).exists
  obtain ⟨T,hT,hc,hb⟩ := hV (f (z n)) hn'
  rw [← Set.ncard_coe_finset, hfin.coe_toFinset] at hc
  obtain ⟨hyf,hyc⟩ := bound_fibers f d hl hg (f (z n))
  by_contra! h
  have heq := Set.eq_of_subset_of_ncard_le hT (hyc.trans (h.trans hc.symm.le)) hyf
  exact hn.not_ge (hb (z n) (by rw [heq]; exact rfl))

-- For every compact ball, the part outside the injectivity neighborhoods
-- has closed image missing w. A nearby general fiber has too many points
-- to fit inside these neighborhoods, so at least one point leaves the ball.
theorem escape_of_lt (f : Plane → Plane) (d : ℕ) (hl : IsLocalHomeomorph f)
    (hg : general f d) (w : Plane) (hfin : (fiber f w).Finite)
    (hlt : (fiber f w).ncard < d) : escape f w := by
  classical
  choose U ho hm hi using fun i : fiber f w => hl.isLocallyInjective i.val
  let V := ⋃ i, U i
  have hV : IsOpen V := isOpen_iUnion ho
  have cover : fiber f w ⊆ V := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _⟩
  have out (y : Plane) (hy : (fiber f y).ncard = d) :
      ∃ z ∈ fiber f y, z ∉ V := by
    by_contra! ht
    choose idx hidx using fun z : fiber f y => mem_iUnion.mp (ht z.val z.property)
    have hinj : Function.Injective idx := by
      intro z t hz
      apply Subtype.ext
      apply hi (idx z) (hidx z) (by rw [hz]; exact hidx t)
      exact (show f z.val = y from z.property).trans (show f t.val = y from t.property).symm
    let : Fintype (fiber f w) := hfin.fintype
    have hc := Nat.card_le_card_of_injective idx hinj
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,hy] at hc
    exact (not_lt_of_ge hc) hlt
  have one (n : ℕ) : ∃ z, (n:ℝ) ≤ ‖z‖ ∧ dist (f z) w < 1 / ((n:ℝ)+1) := by
    let K := Metric.closedBall (0 : Plane) (n:ℝ) \ V
    have hK : IsCompact K := (isCompact_closedBall (0 : Plane) (n:ℝ)).diff hV
    have hw : w ∉ f '' K := by
      rintro ⟨x,hx,h⟩
      exact hx.2 (cover h)
    have hu : IsOpen (Metric.ball w (1 / ((n:ℝ)+1)) ∩ (f '' K)ᶜ) :=
      Metric.isOpen_ball.inter (hK.image hl.continuous).isClosed.isOpen_compl
    obtain ⟨y,hy,hball,hout⟩ := Dense.exists_mem_open hg hu
      ⟨w, Metric.mem_ball_self (by positivity), hw⟩
    obtain ⟨z,hz,hv⟩ := out y hy.2
    have he : f z = y := hz
    refine ⟨z, ?_, by rw [he]; exact Metric.mem_ball.mp hball⟩
    by_contra! hb
    exact hout ⟨z, ⟨Metric.mem_closedBall.mpr (by simpa using hb.le),hv⟩,he⟩
  choose z hn hz using one
  refine ⟨z, tendsto_atTop_mono hn tendsto_natCast_atTop_atTop, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact (ht.eventually (gt_mem_nhds hε)).mono fun n he => (hz n).trans he

theorem exact_defect (F : Fin 2 → Poly) (hJ : IsUnit (J (F 0) (F 1))) (hbad : ¬ Inv F)
    (w : Plane) : (fiber (ev F) w).Finite ∧ (fiber (ev F) w).ncard ≤ degree F ∧
      ((fiber (ev F) w).ncard < degree F ↔ escape (ev F) w) := by
  have hl := local_ev F hJ
  have hg := general_ev F hJ hbad
  obtain ⟨hf,hc⟩ := bound_fibers _ _ hl hg w
  exact ⟨hf,hc,escape_of_lt _ _ hl hg w hf,lt_of_escape _ _ hl hg w⟩

end FiberDefect
end

theorem Conjectures.PlanarJacobian.RedEscapeExactFiberDefect : (by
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
    let Ev := fun (F : Fin 2 → A) (a : Fin 2 → k) (i : Fin 2) => MvPolynomial.eval a (F i)
    let L := FractionRing A
    let fieldOf := fun F : Fin 2 → A => IntermediateField.adjoin k
      (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) → ¬ Inv F →
    let d := Module.finrank (fieldOf F) L
    ∀ w : Fin 2 → k,
    let S := {z : Fin 2 → k | Ev F z = w}
    S.Finite ∧ S.ncard ≤ d ∧
      (S.ncard < d ↔ ∃ z : ℕ → Fin 2 → k,
        Filter.Tendsto (fun n => ‖z n‖) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n => Ev F (z n)) Filter.atTop (nhds w))) := by
  classical
  intro k A X J Inv Ev L fieldOf F hJ hbad d w
  exact FiberDefect.exact_defect F hJ hbad w
