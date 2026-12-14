import Mathlib
import Conjectures.PlanarJacobian.AuditFiberAlgebraLength
import Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheets
import Conjectures.PlanarJacobian.SingleLineTheorem

-- Fiber finiteness follows from AuditFiberAlgebraLength (99c9974dd).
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


private lemma univariate (p : MvPolynomial (Fin 1) ℂ) :
    ∃ q : Polynomial ℂ, ∀ w : Fin 1 → ℂ, eval w p = q.eval (w 0) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, fun w => by simp⟩
  | add p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨f+g, fun w => by rw [map_add, hf, hg, Polynomial.eval_add]⟩
  | mul_X p i hp =>
    obtain ⟨f,hf⟩ := hp
    have hi : i = 0 := Subsingleton.elim _ _
    exact ⟨f * Polynomial.X, fun w => by
      rw [map_mul, hf, eval_X, hi, Polynomial.eval_mul, Polynomial.eval_X]⟩

theorem line_small_or_big (U : Set (PrimeSpectrum (MvPolynomial (Fin 1) ℂ)))
    (hu : IsConstructible U) :
    {t : ℂ | point (fun _ : Fin 1 => t) ∈ U}.Finite ∨
    {t : ℂ | point (fun _ : Fin 1 => t) ∉ U}.Finite := by
  have hd (p : MvPolynomial (Fin 1) ℂ) :
      {w | w ∈ (Set.univ : Set (Fin 1 → ℂ)) ∧ eval w p = 0}.Finite ∨
        ∀ w ∈ (Set.univ : Set (Fin 1 → ℂ)), eval w p = 0 := by
    obtain ⟨q,hq⟩ := univariate p
    by_cases h : q = 0
    · exact Or.inr (fun w _ => by rw [hq, h, Polynomial.eval_zero])
    left
    refine ((Polynomial.finite_setOfPred_isRoot h).image (fun t (_ : Fin 1) => t)).subset ?_
    rintro w ⟨_, hw⟩
    refine ⟨w 0, (hq w).symm.trans hw, ?_⟩
    funext i
    exact congrArg w (Subsingleton.elim _ _)
  rcases small_or_big Set.univ hd U hu with h | h
  · exact Or.inl ((h.image (fun w => w 0)).subset fun t ht =>
      ⟨fun _ => t, ⟨Set.mem_univ _, ht⟩, rfl⟩)
  · exact Or.inr ((h.image (fun w => w 0)).subset fun t ht =>
      ⟨fun _ => t, ⟨Set.mem_univ _, ht⟩, rfl⟩)


theorem one_factor (F : Fin 2 → Poly) (s : ℂ) (g : Poly) (hg : g ≠ 0)
    (hall : ∀ t : ℂ, ∃ w, hit F s t w ∧ eval w g = 0) :
    ∃ H, Irreducible H ∧ H ∣ g ∧ {t : ℂ | ∃ w, hit F s t w ∧ eval w H = 0}.Infinite := by
  let T (p : Poly) := {t : ℂ | ∃ w, hit F s t w ∧ eval w p = 0}
  have hT : (T g).Infinite := Set.infinite_univ.mono (fun t _ => hall t)
  clear hall
  change ∃ H, Irreducible H ∧ H ∣ g ∧ (T H).Infinite
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hg rfl).elim
  | unit a ha =>
    obtain ⟨_,w,_,hw⟩ := hT.nonempty
    exact ((ha.map (eval w)).ne_zero hw).elim
  | mul a i ha hi ih =>
    have hs : T (i * a) ⊆ T i ∪ T a := by
      rintro t ⟨w,hw,he⟩
      rw [map_mul, mul_eq_zero] at he
      exact he.imp (fun h => ⟨w,hw,h⟩) (fun h => ⟨w,hw,h⟩)
    rcases Set.infinite_union.mp (hT.mono hs) with h | h
    · exact ⟨i, hi, dvd_mul_right _ _, h⟩
    obtain ⟨H,hH,hd,ht⟩ := ih ha h
    exact ⟨H,hH,dvd_mul_of_dvd_right hd _,ht⟩


-- The generic separation result of @384615666 (de931260a) is applied
-- to the projection y - s*x. The same author's single-line theorem
-- (f446fca29) forces a collision on each member of this parallel family.
theorem all_lines (F : Fin 2 → Poly) (hJ : IsUnit (FiberDefect.J (F 0) (F 1)))
    (hbad : ¬ FiberDefect.Inv F) (s : ℂ) :
    ∃ g : Poly, g ≠ 0 ∧ (∀ t w, hit F s t w → eval w g = 0) ∧
      ∀ t, ∃ w, hit F s t w := by
  obtain ⟨g,_,hg,_,hgen⟩ :=
    (Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheets F hJ hbad).2 (-s) 1
      (Or.inr one_ne_zero)
  refine ⟨g,hg,?_,?_⟩
  · rintro t w ⟨a,b,hne,ha,hb,hta,htb⟩
    by_contra hw
    obtain ⟨S,_,hs,hinj⟩ := hgen w hw
    apply hne
    apply hinj ((hs a).mpr ha) ((hs b).mpr hb)
    change -s * a 0 + 1 * a 1 = -s * b 0 + 1 * b 1
    linear_combination hta - htb
  · intro t
    let a : Plane := ![0, t]
    let v : Plane := ![1, s]
    let line (u : ℂ) : Plane := fun i => a i + u * v i
    have hv : v ≠ 0 := fun h => one_ne_zero (show (1 : ℂ) = 0 from congrFun h 0)
    have hn : ¬ Function.Injective (fun u => ev F (line u)) :=
      fun h => hbad (Conjectures.PlanarJacobian.SingleLineTheorem ℂ F a v hv hJ h)
    obtain ⟨u,r,he,hur⟩ := Function.not_injective_iff.mp hn
    have hline (z : ℂ) : line z 1 - s * line z 0 = t := by
      change t + z * s - s * (0 + z * 1) = t
      ring
    refine ⟨ev F (line r),line u,line r,?_,he,rfl,hline u,hline r⟩
    intro h
    exact hur (by simpa [line, a, v] using congrFun h 0)


theorem parallel (F : Fin 2 → Poly) (hJ : IsUnit (FiberDefect.J (F 0) (F 1)))
    (hbad : ¬ FiberDefect.Inv F) (s : ℂ) (hb : ∀ w, {z | ev F z = w}.Finite) :
    ∃ g H : Poly, g ≠ 0 ∧ Irreducible H ∧ H ∣ g ∧
      (∀ t w, hit F s t w → eval w g = 0) ∧
      {t : ℂ | ¬ ∃ w, hit F s t w ∧ eval w H = 0}.Finite ∧
      {w : Plane | eval w H = 0 ∧ ¬ ∃ t, hit F s t w}.Finite := by
  obtain ⟨g,hg,hzero,hall⟩ := all_lines F hJ hbad s
  obtain ⟨H,hH,hd,hi⟩ := one_factor F s g hg (fun t => by
    obtain ⟨w,hw⟩ := hall t
    exact ⟨w,hw,hzero t w hw⟩)
  refine ⟨g,H,hg,hH,hd,hzero,?_,?_⟩
  · obtain ⟨f,I,hf⟩ := intercept_image F s H
    obtain ⟨U,hu,he⟩ := image_spec f I
    have h (t : ℂ) : point (fun _ : Fin 1 => t) ∈ U ↔ ∃ z, hit F s t z ∧ eval z H = 0 :=
      (he _).symm.trans (hf _)
    have he' := line_small_or_big U hu
    simp only [h] at he'
    exact he'.resolve_left hi
  · apply cofinite_hits F s H hH
    intro hfin
    apply hi
    have ht := hfin.biUnion (fun w _ => (hb w).image (fun a : Plane => a 1 - s * a 0))
    apply ht.subset
    rintro t ⟨w,hh,hw⟩
    refine Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨⟨hw, t,hh⟩,?_⟩⟩
    obtain ⟨a,b,_,ha,_,ht,_⟩ := hh
    exact ⟨a,ha,ht⟩

end Slopes
end

theorem Conjectures.PlanarJacobian.RedParallelCollisionCurve : (by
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
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) → ¬ Inv F →
    let hit := fun (s t : k) (w : Fin 2 → k) =>
      ∃ a b : Fin 2 → k, a ≠ b ∧ Ev F a = w ∧ Ev F b = w ∧
        a 1 - s * a 0 = t ∧ b 1 - s * b 0 = t
    ∀ s : k, ∃ g H : A, g ≠ 0 ∧ Irreducible H ∧ H ∣ g ∧
      (∀ t w, hit s t w → MvPolynomial.eval w g = 0) ∧
      {t : k | ¬ ∃ w, hit s t w ∧ MvPolynomial.eval w H = 0}.Finite ∧
      {w : Fin 2 → k | MvPolynomial.eval w H = 0 ∧ ¬ ∃ t, hit s t w}.Finite) := by
  classical
  intro k A X J Inv Ev F hJ hbad hit s
  exact Slopes.parallel F hJ hbad s
    (fun w => (Conjectures.PlanarJacobian.AuditFiberAlgebraLength ℂ F hJ w).2.2.1)
