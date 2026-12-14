import Mathlib
import Conjectures.PlanarJacobian.EscapeToInfinity
import Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheets

-- We reuse the local inverse and generic-fiber arguments of our submission
-- RedEscapeExactFiberDefect (24000a2177c88ea1aec3b32408c9641b4fba06c1).
-- Only the upper bound for arbitrary fibers is needed here.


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

end FiberDefect
end


noncomputable section
namespace Slopes
open Set MvPolynomial Topology
abbrev Plane := Fin 2 → ℂ
abbrev Poly := MvPolynomial (Fin 2) ℂ
def point {σ : Type} (w : σ → ℂ) : PrimeSpectrum (MvPolynomial σ ℂ) :=
  ⟨RingHom.ker (eval w), RingHom.ker_isPrime (eval w)⟩
def ev (F : Fin 2 → Poly) (a : Plane) : Plane := fun i => eval a (F i)
def hit (F : Fin 2 → Poly) (s t : ℂ) (w : Plane) :=
  ∃ a b : Plane, a ≠ b ∧ ev F a = w ∧ ev F b = w ∧
    a 1 - s * a 0 = t ∧ b 1 - s * b 0 = t
def imageAt {σ τ : Type} (f : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (I : Ideal (MvPolynomial τ ℂ)) (w : σ → ℂ) : Prop :=
  ∃ x : τ → ℂ, (∀ p ∈ I, eval x p = 0) ∧ ∀ i, eval x (f (X i)) = w i


-- Chevalley's theorem on spectra gives the constructible image. Over a
-- complex point, extend a prime above it to a maximal ideal and apply the
-- Nullstellensatz to recover a complex point with those same coordinates.
open Topology in
theorem image_spec {σ τ : Type} [Fintype σ] [Fintype τ]
    (f : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (I : Ideal (MvPolynomial τ ℂ)) :
    ∃ U : Set (PrimeSpectrum (MvPolynomial σ ℂ)), IsConstructible U ∧
      ∀ w, imageAt f I w ↔ point w ∈ U := by
  classical
  have hf : f.toRingHom.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial σ ℂ))
    have hcomp : f.toRingHom.comp (algebraMap ℂ (MvPolynomial σ ℂ)) =
        algebraMap ℂ (MvPolynomial τ ℂ) := f.comp_algebraMap
    rw [hcomp, RingHom.finiteType_algebraMap]
    infer_instance
  let V := PrimeSpectrum.zeroLocus (I : Set (MvPolynomial τ ℂ))
  have hV : IsConstructible V :=
    ((PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg I.fg_of_isNoetherianRing).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl).of_compl
  refine ⟨PrimeSpectrum.comap f.toRingHom '' V, PrimeSpectrum.isConstructible_comap_image hf hV, ?_⟩
  intro w
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨point x, ?_, ?_⟩
    · exact (PrimeSpectrum.mem_zeroLocus _ _).mpr (fun p hp => hx p hp)
    · have eq : (aeval (R := ℂ) x).comp f = aeval w := by
        ext i
        simpa only [AlgHom.comp_apply, aeval_X, aeval_eq_eval] using he i
      apply PrimeSpectrum.ext
      ext p
      change eval x (f p) = 0 ↔ eval w p = 0
      exact iff_of_eq (congrArg (fun z => z = 0) (DFunLike.congr_fun eq p))
  · rintro ⟨P, hP, hp⟩
    obtain ⟨M, hM, hle⟩ := P.asIdeal.exists_le_maximal P.isPrime.ne_top
    obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
    have hv (p : MvPolynomial τ ℂ) (h : p ∈ P.asIdeal) : eval x p = 0 := by
      have hm := hle h
      rw [hx, mem_vanishingIdeal_singleton_iff] at hm
      exact hm
    refine ⟨x, fun p h => hv p ((PrimeSpectrum.mem_zeroLocus _ _).mp hP h), ?_⟩
    intro i
    have h : X i - C (w i) ∈ (PrimeSpectrum.comap f.toRingHom P).asIdeal := by
      rw [hp]
      change eval w (X i - C (w i)) = 0
      simp
    have he := hv (f (X i - C (w i))) h
    have hc : f (C (w i)) = C (w i) := f.commutes _
    simpa only [map_sub, hc, eval_C, sub_eq_zero] using he



-- For a closed set, either every defining equation vanishes everywhere
-- on D, or a single equation already cuts out a finite subset of D.
-- Finite and cofinite sets are closed under Boolean operations.
open Topology in
theorem small_or_big {σ : Type} [Fintype σ] (D : Set (σ → ℂ))
    (hd : ∀ p : MvPolynomial σ ℂ, {w | w ∈ D ∧ eval w p = 0}.Finite ∨ ∀ w ∈ D, eval w p = 0)
    (U : Set (PrimeSpectrum (MvPolynomial σ ℂ))) (hu : IsConstructible U) :
    {w | w ∈ D ∧ point w ∈ U}.Finite ∨ {w | w ∈ D ∧ point w ∉ U}.Finite := by
  classical
  induction hu using IsConstructible.empty_union_induction with
  | open_retrocompact V hv _ =>
    obtain ⟨S, he⟩ := (PrimeSpectrum.isOpen_iff V).mp hv
    have hz (w : σ → ℂ) : point w ∉ V ↔ ∀ p ∈ S, eval w p = 0 := by
      rw [← Set.mem_compl_iff, he, PrimeSpectrum.mem_zeroLocus]
      rfl
    by_cases h : ∀ p ∈ S, ∀ w ∈ D, eval w p = 0
    · left
      refine Set.finite_empty.subset ?_
      rintro w ⟨hw, hvw⟩
      exact ((hz w).mpr (fun p hp => h p hp w hw) hvw).elim
    · push Not at h
      obtain ⟨p, hp, x, hx, hn⟩ := h
      right
      exact ((hd p).resolve_right (fun hh => hn (hh x hx))).subset fun w hw =>
        ⟨hw.1, (hz w).mp hw.2 p hp⟩
  | union V _ W _ hv hw =>
    rcases hv with hv | hv
    · rcases hw with hw | hw
      · left
        refine (hv.union hw).subset ?_
        rintro x ⟨hx,hx' | hx'⟩
        · exact Or.inl ⟨hx,hx'⟩
        · exact Or.inr ⟨hx,hx'⟩
      · exact Or.inr (hw.subset fun _ h => ⟨h.1, fun h' => h.2 (Or.inr h')⟩)
    · exact Or.inr (hv.subset fun _ h => ⟨h.1, fun h' => h.2 (Or.inl h')⟩)
  | compl V _ hv =>
    simpa only [Set.mem_compl_iff, not_not] using hv.symm


-- Two plane points use four coordinates. For a finite slope and a common
-- intercept, distinctness is equivalent to the first coordinates differing.
-- The fifth coordinate records the inverse of this difference.
section CollisionEncoding
private abbrev Five := MvPolynomial (Fin 5) ℂ
private def leftVars : Fin 2 → Five := ![X 0, X 1]
private def rightVars : Fin 2 → Five := ![X 2, X 3]
private def leftPt (x : Fin 5 → ℂ) : Plane := ![x 0, x 1]
private def rightPt (x : Fin 5 → ℂ) : Plane := ![x 2, x 3]
private def values (F : Fin 2 → Poly) : Fin 2 → Five := fun i => bind₁ leftVars (F i)
private def off (s : ℂ) : Five := X 1 - C s * X 0

private def collisionIdeal (F : Fin 2 → Poly) (s : ℂ) (H : Poly) : Ideal Five :=
  Ideal.span ((Set.range fun i => values F i - bind₁ rightVars (F i)) ∪
    {X 4 * (X 0 - X 2) - 1, off s - (X 3 - C s * X 2), bind₁ (values F) H})

private theorem eval_assign (x : Fin 5 → ℂ) (U : Fin 2 → Five) (P : Poly) :
    eval x (bind₁ U P) = eval (fun i => eval x (U i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem eval_values (F : Fin 2 → Poly) (x : Fin 5 → ℂ) (i : Fin 2) :
    eval x (values F i) = ev F (leftPt x) i := by
  have h : (fun j => eval x (leftVars j)) = leftPt x := by
    funext j
    fin_cases j <;> simp [leftPt, leftVars]
  rw [values, eval_assign, h]
  rfl

private theorem ideal_equations (F : Fin 2 → Poly) (s : ℂ) (H : Poly) (x : Fin 5 → ℂ) :
    (∀ p ∈ collisionIdeal F s H, eval x p = 0) ↔
      ev F (leftPt x) = ev F (rightPt x) ∧ x 4 * (x 0 - x 2) = 1 ∧
      x 1 - s * x 0 = x 3 - s * x 2 ∧ eval (ev F (leftPt x)) H = 0 := by
  have h : (fun j => eval x (rightVars j)) = rightPt x := by
    funext j
    fin_cases j <;> simp [rightPt, rightVars]
  change collisionIdeal F s H ≤ RingHom.ker (eval x) ↔ _
  simp only [collisionIdeal, Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff,
    Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
    map_sub, map_mul, map_one, off, eval_C, eval_X, sub_eq_zero, eval_values, eval_assign,
    h, funext_iff, ev]
  rfl

private theorem represent_hit (F : Fin 2 → Poly) (s : ℂ) (H : Poly) (t : ℂ) (w : Plane) :
    (∃ x : Fin 5 → ℂ, (∀ p ∈ collisionIdeal F s H, eval x p = 0) ∧
      eval x (off s) = t ∧ ev F (leftPt x) = w) ↔ hit F s t w ∧ eval w H = 0 := by
  constructor
  · rintro ⟨x,hx,ht,rfl⟩
    obtain ⟨he,hinv,hs,hH⟩ := (ideal_equations F s H x).mp hx
    simp only [off, map_sub, map_mul, eval_X, eval_C] at ht
    refine ⟨⟨leftPt x,rightPt x,?_,rfl,he.symm,ht,hs.symm.trans ht⟩,hH⟩
    intro eq
    have h0 : x 0 = x 2 := congrFun eq 0
    simp [h0] at hinv
  · rintro ⟨⟨a,b,hne,rfl,he,ha,hb⟩,hH⟩
    have hd : a 0 - b 0 ≠ 0 := by
      intro h
      have h0 := sub_eq_zero.mp h
      rw [h0] at ha
      have h1 := sub_left_inj.mp (ha.trans hb.symm)
      apply hne
      funext i
      fin_cases i <;> assumption
    let x : Fin 5 → ℂ := ![a 0, a 1, b 0, b 1, (a 0 - b 0)⁻¹]
    have hx : leftPt x = a := by funext i; fin_cases i <;> rfl
    have hy : rightPt x = b := by funext i; fin_cases i <;> rfl
    refine ⟨x,(ideal_equations F s H x).mpr ?_,?_,by rw [hx]⟩
    · rw [hx,hy]
      exact ⟨he.symm,inv_mul_cancel₀ hd,ha.trans hb.symm,hH⟩
    · rw [off,map_sub,map_mul,eval_C,eval_X,eval_X]
      exact ha

theorem hit_image (F : Fin 2 → Poly) (s : ℂ) :
    ∃ (f : Poly →ₐ[ℂ] MvPolynomial (Fin 5) ℂ) (I : Ideal (MvPolynomial (Fin 5) ℂ)),
      ∀ w, imageAt f I w ↔ ∃ t, hit F s t w := by
  refine ⟨bind₁ (values F),collisionIdeal F s 0,fun w => ?_⟩
  constructor
  · rintro ⟨x,hx,hw⟩
    refine ⟨eval x (off s), ((represent_hit F s 0 _ w).mp ⟨x,hx,rfl,?_⟩).1⟩
    funext i
    simpa only [bind₁_X_right, eval_values] using hw i
  · rintro ⟨t,ht⟩
    obtain ⟨x,hx,_,he⟩ := (represent_hit F s 0 t w).mpr ⟨ht,map_zero _⟩
    exact ⟨x,hx,fun i => by rw [bind₁_X_right, eval_values, he]⟩

theorem intercept_image (F : Fin 2 → Poly) (s : ℂ) (H : Poly) :
    ∃ (f : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ) (I : Ideal (MvPolynomial (Fin 5) ℂ)),
      ∀ w, imageAt f I w ↔ ∃ z, hit F s (w 0) z ∧ eval z H = 0 := by
  refine ⟨bind₁ (fun _ => off s),collisionIdeal F s H,fun w => ?_⟩
  constructor
  · rintro ⟨x,hx,hw⟩
    refine ⟨ev F (leftPt x), (represent_hit F s H (w 0) _).mp ⟨x,hx,?_,rfl⟩⟩
    simpa only [bind₁_X_right] using hw 0
  · rintro ⟨z,hz⟩
    obtain ⟨x,hx,ht,_⟩ := (represent_hit F s H (w 0) z).mpr hz
    refine ⟨x,hx,fun i => ?_⟩
    rw [bind₁_X_right, ht, Subsingleton.elim (0 : Fin 1) i]

end CollisionEncoding


-- Elimination in the two coordinate directions, adapted from
-- @zhupengshao-star's GaloisCase (c3b1eb12a, Apache-2.0).
section
open Polynomial IsLocalization
open scoped nonZeroDivisors

private theorem w2ElimPoly {R : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    (P Q : R[X]) (hp : P ≠ 0) (h : IsRelPrime P Q) :
    ∃ (a : R) (A B : R[X]), a ≠ 0 ∧ Polynomial.C a = A * P + B * Q := by
  classical
  let K := FractionRing R
  let f : R →+* K := algebraMap R K
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hP : P.map f ≠ 0 := by
    intro hh
    exact hp (Polynomial.map_injective _ hf (by simpa using hh))
  have hcp : IsCoprime (P.map f) (Q.map f) := by
    apply isRelPrime_iff_isCoprime.mp
    intro t htP htQ
    have ht : t ≠ 0 := ne_zero_of_dvd_ne_zero hP htP
    let D := integerNormalization R⁰ t
    obtain ⟨c, hc, he⟩ := integerNormalization_spec R⁰ t
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at he
    have hc' : IsUnit (Polynomial.C (f c)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (fun hh => nonZeroDivisors.ne_zero hc (hf (by simpa using hh))))
    have hh : (D.primPart.map f) ∣ t := by
      have e : D.map f = Polynomial.C (f c) * t := he
      apply hc'.dvd_mul_left.mp
      rw [← e]
      obtain ⟨w, hw⟩ := D.primPart_dvd
      exact ⟨w.map f, by simpa only [Polynomial.map_mul] using congrArg (Polynomial.map f) hw⟩
    exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart ht
      (h (D.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (hh.trans htP))
         (D.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (hh.trans htQ)))
  obtain ⟨a,b,hab⟩ := hcp
  obtain ⟨u, hu, e1⟩ := integerNormalization_spec R⁰ a
  obtain ⟨v, hv, e2⟩ := integerNormalization_spec R⁰ b
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at e1 e2
  refine ⟨u*v, Polynomial.C v * integerNormalization R⁰ a, Polynomial.C u * integerNormalization R⁰ b,
    mul_ne_zero (nonZeroDivisors.ne_zero hu) (nonZeroDivisors.ne_zero hv), ?_⟩
  apply Polynomial.map_injective f hf
  simp only [Polynomial.map_C, Polynomial.map_add, Polynomial.map_mul]
  rw [e1, e2, map_mul, map_mul]
  linear_combination -(Polynomial.C (f u) * Polynomial.C (f v)) * hab

private theorem w2GalElim {k : Type*} [Field k] (P Q : MvPolynomial (Fin 2) k)
    (hp : P ≠ 0) (h : IsRelPrime P Q) (i : Fin 2) :
    ∃ (p : k[X]) (A B : MvPolynomial (Fin 2) k),
      p ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i) p = A*P+B*Q := by
  classical
  let R := MvPolynomial (Fin 1) k
  let E := (MvPolynomial.renameEquiv k (Equiv.swap i 1)).trans (MvPolynomial.finSuccEquiv k 1)
  let T := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  let := Classical.arbitrary (NormalizedGCDMonoid R)
  have hE : IsRelPrime (E P) (E Q) := by
    apply IsRelPrime.of_map E.symm
    simpa using h
  obtain ⟨c,a,b,hc,he⟩ := w2ElimPoly (E P) (E Q) (fun hz => hp (E.injective (by simpa using hz))) hE
  refine ⟨T c,E.symm a,E.symm b,fun hz => hc (T.injective (by simpa using hz)),?_⟩
  apply E.injective
  simp only [map_add, map_mul, AlgEquiv.apply_symm_apply]
  rw [← he]
  have hX : E (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left]
    exact MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have hh (q : k[X]) : E (Polynomial.aeval (MvPolynomial.X i) q) = Polynomial.C (T.symm q) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n x =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hX]
      have hTC : T.symm (Polynomial.C x) = MvPolynomial.C x := by
        change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X default) (Polynomial.C x) = _
        simp
      have hTX : T.symm Polynomial.X = MvPolynomial.X 0 := by
        change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X default) Polynomial.X = _
        simp
      rw [hTC, hTX, E.commutes]
      rfl
  simpa only [AlgEquiv.symm_apply_apply] using hh (T c)
end

theorem finite_inter (H : Poly) (hH : Irreducible H) (p : Poly) :
    {w : Plane | eval w H = 0 ∧ eval w p = 0}.Finite ∨
    ∀ w : Plane, eval w H = 0 → eval w p = 0 := by
  classical
  by_cases h : H ∣ p
  · obtain ⟨q,rfl⟩ := h
    exact Or.inr fun w hw => by rw [map_mul,hw,zero_mul]
  left
  have hr := hH.isRelPrime_iff_not_dvd.mpr h
  choose r a b hn he using w2GalElim H p hH.ne_zero hr
  let S (i : Fin 2) := (↑(r i).roots.toFinset : Set ℂ)
  have hS : ∀ i, (S i).Finite := fun i => Finset.finite_toSet _
  apply (Set.Finite.pi' hS).subset
  intro w hw i
  change w i ∈ (r i).roots.toFinset
  rw [Multiset.mem_toFinset,Polynomial.mem_roots (hn i)]
  have hz : aeval w (Polynomial.aeval (X i : Poly) (r i)) = 0 := by
    rw [he,MvPolynomial.aeval_eq_eval,map_add,map_mul,map_mul,hw.1,hw.2]
    simp
  rw [← Polynomial.aeval_algHom_apply, aeval_X] at hz
  simpa [Polynomial.IsRoot, Polynomial.aeval_def] using hz

theorem cofinite_hits (F : Fin 2 → Poly) (s : ℂ) (H : Poly) (hH : Irreducible H)
    (hi : {w : Plane | eval w H = 0 ∧ ∃ t, hit F s t w}.Infinite) :
    {w : Plane | eval w H = 0 ∧ ¬ ∃ t, hit F s t w}.Finite := by
  obtain ⟨f,I,hf⟩ := hit_image F s
  obtain ⟨U,hu,he⟩ := image_spec f I
  have h (w : Plane) : point w ∈ U ↔ ∃ t, hit F s t w := (he w).symm.trans (hf w)
  have hD := small_or_big {w : Plane | eval w H = 0} (fun p => finite_inter H hH p) U hu
  simp only [Set.mem_ofPred_eq,h] at hD
  exact hD.resolve_left hi


-- Distinct slopes through a fixed target point require distinct unordered
-- pairs of preimages. Both members of each pair lie on the same source line.
theorem slopes_at (F : Fin 2 → Poly) (w : Plane) (d : ℕ)
    (hf : {z : Plane | ev F z = w}.Finite) (hc : {z : Plane | ev F z = w}.ncard ≤ d)
    (s : Finset ℂ) (hs : ∀ a ∈ s, ∃ t, hit F a t w) : s.card ≤ Nat.choose d 2 := by
  classical
  have h (x : s) : ∃ t, ∃ a b : Plane, a ≠ b ∧ ev F a = w ∧ ev F b = w ∧
      a 1 - x.val * a 0 = t ∧ b 1 - x.val * b 0 = t := hs x.val x.property
  choose t a b hne ha hb hat hbt using h
  let φ (x : s) : Finset Plane := {a x, b x}
  have hφ (x : s) : φ x ∈ hf.toFinset.powersetCard 2 := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (hne x)⟩
    intro z hz
    rw [Set.Finite.mem_toFinset]
    change ev F z = w
    simp only [φ, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha x
    · exact hb x
  have line (x : s) (z : Plane) (hz : z ∈ φ x) : z 1 - x.val * z 0 = t x := by
    simp only [φ, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hat x
    · exact hbt x
  let g : s → ↥(hf.toFinset.powersetCard 2) := fun x => ⟨φ x, hφ x⟩
  have inj : Function.Injective g := by
    intro x y hxy
    have he : φ x = φ y := congrArg Subtype.val hxy
    have hya := line y (a x) (by rw [← he]; simp [φ])
    have hyb := line y (b x) (by rw [← he]; simp [φ])
    have h0 : a x 0 ≠ b x 0 := by
      intro eq
      have h1 : a x 1 = b x 1 := by
        have h' := (hat x).trans (hbt x).symm
        rw [eq] at h'
        exact sub_left_inj.mp h'
      apply hne x
      funext i
      fin_cases i
      · exact eq
      · exact h1
    have hz : (x.val - y.val) * (a x 0 - b x 0) = 0 := by
      linear_combination -(hat x) + hbt x + hya - hyb
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h0)))
  have hcard := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, ← Set.ncard_coe_finset hf.toFinset, Set.Finite.coe_toFinset] at hcard
  exact hcard.trans (Nat.choose_le_choose 2 hc)



theorem bound (F : Fin 2 → Poly) (H : Poly) (hH : Irreducible H) (d : ℕ)
    (hb : ∀ w, {z | ev F z = w}.Finite ∧ {z | ev F z = w}.ncard ≤ d) :
    let S := {s : ℂ | {w : Plane | eval w H = 0 ∧ ∃ t, hit F s t w}.Infinite}
    S.Finite ∧ S.ncard ≤ d.choose 2 := by
  classical
  intro S
  have small (s : Finset ℂ) (hs : (s : Set ℂ) ⊆ S) : s.card ≤ d.choose 2 := by
    by_cases h : s.Nonempty
    · obtain ⟨a,ha⟩ := h
      let T (c : ℂ) := {w : Plane | eval w H = 0 ∧ ¬ ∃ t, hit F c t w}
      have ht : (⋃ c ∈ (s : Set ℂ), T c).Finite :=
        s.finite_toSet.biUnion fun c hc => cofinite_hits F c H hH (hs hc)
      have hinf : {w : Plane | eval w H = 0 ∧ ∃ t, hit F a t w}.Infinite := hs ha
      obtain ⟨w,hw,hout⟩ := hinf.exists_notMem_finite ht
      apply slopes_at F w d (hb w).1 (hb w).2 s
      intro c hc
      by_contra hn
      exact hout (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc,hw.1,hn⟩⟩)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hf : S.Finite := by
    by_contra h
    obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq h (d.choose 2 + 1)
    exact (Nat.not_succ_le_self _) (hc ▸ small s hs)
  exact ⟨hf, by simpa [Set.ncard_eq_toFinset_card S hf] using small hf.toFinset (by simp)⟩

end Slopes
end

theorem Conjectures.PlanarJacobian.RedCurveSlopeCapacity : (by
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
    let hit := fun (s t : k) (w : Fin 2 → k) =>
      ∃ a b : Fin 2 → k, a ≠ b ∧ Ev F a = w ∧ Ev F b = w ∧
        a 1 - s * a 0 = t ∧ b 1 - s * b 0 = t
    let d := Module.finrank (fieldOf F) L
    ∀ H : A, Irreducible H →
    let S : Set k := {s | {w : Fin 2 → k | MvPolynomial.eval w H = 0 ∧
      ∃ t, hit s t w}.Infinite}
    S.Finite ∧ S.ncard ≤ Nat.choose d 2) := by
  classical
  intro k A X J Inv Ev L fieldOf F hJ hbad hit
  have hb := FiberDefect.bound_fibers _ _ (FiberDefect.local_ev F hJ)
    (FiberDefect.general_ev F hJ hbad)
  intro d H hH
  exact Slopes.bound F H hH d hb
