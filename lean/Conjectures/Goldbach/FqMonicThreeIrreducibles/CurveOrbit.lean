import Conjectures.Goldbach.FqMonicThreeIrreducibles.CurveAuxiliary
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Conjectures.Goldbach.FqMonicThreeIrreducibles.HayesGermEvaluation
import Mathlib.Order.Filter.Finite
import Conjectures.Goldbach.FqMonicThreeIrreducibles.CurveCounts

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

theorem factorOfVanishing {A K : Type*} [CommRing A] [WfDvdMonoid A] [Field K]
    (φ : A →+* K) (R : A) (hn : R ≠ 0) (he : φ R = 0) :
    ∃ P : A, Irreducible P ∧ φ P = 0 := by
  induction R using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hn rfl).elim
  | unit u hu => exact ((hu.map φ).ne_zero he).elim
  | mul a p ha hp ih =>
    rw [map_mul,mul_eq_zero] at he
    exact he.elim (fun h => ⟨p,hp,h⟩) (fun h => ih ha h)

variable {Ω E : Type*} [Field Ω] [Field E] [Algebra (RatFunc Ω) E]

noncomputable def relationEval (w : E) : Polynomial (Polynomial Ω) →+* E :=
  eval₂RingHom ((algebraMap (RatFunc Ω) E).comp (algebraMap (Polynomial Ω) (RatFunc Ω))) w

noncomputable def fixedPlaneDegree (P : Polynomial (Polynomial Ω)) : ℕ :=
  (Finset.range (P.natDegree+1)).sup (fun j => (P.coeff j).natDegree) + P.natDegree

theorem fixedPlaneDegreeBudget (P : Polynomial (Polynomial Ω)) : planeBudget P (fixedPlaneDegree P) := by
  intro j hj
  have hj' : j ≤ P.natDegree := le_natDegree_of_ne_zero hj
  exact Nat.add_le_add (Finset.le_sup (f := fun i => (P.coeff i).natDegree) (Finset.mem_range.mpr (by omega))) hj'

theorem fixedIrreduciblePlaneRelation (w : E) (hw : IsIntegral (RatFunc Ω) w) :
    ∃ P : Polynomial (Polynomial Ω), Irreducible P ∧ 0 < P.natDegree ∧
      planeBudget P (fixedPlaneDegree P) ∧ relationEval (Ω := Ω) w P = 0 := by
  classical
  let M := minpoly (RatFunc Ω) w
  let R := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial Ω)) M
  have hM : M ≠ 0 := minpoly.ne_zero hw
  have hn : R ≠ 0 := fun h => hM (IsFractionRing.integerNormalization_eq_zero_iff.mp h)
  have he : relationEval (Ω := Ω) w R = 0 :=
    IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors (Polynomial Ω))
      (algebraMap (RatFunc Ω) E) M (minpoly.aeval _ _)
  obtain ⟨P,hP,hv⟩ := factorOfVanishing (relationEval (Ω := Ω) w) R hn he
  refine ⟨P,hP,?_,fixedPlaneDegreeBudget P,hv⟩
  by_contra! hz
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
  have hc' : c ≠ 0 := fun h => hP.ne_zero (by rw [← hc,h,map_zero])
  rw [← hc] at hv
  change eval₂ ((algebraMap (RatFunc Ω) E).comp (algebraMap (Polynomial Ω) (RatFunc Ω))) w (C c) = 0 at hv
  rw [eval₂_C,RingHom.comp_apply] at hv
  exact (algebraMap (RatFunc Ω) E).injective.ne (RatFunc.algebraMap_ne_zero hc') (by simpa only [map_zero] using hv)

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Filter Polynomial

variable {Ω E : Type*} [Field Ω] [Field E] [Algebra (RatFunc Ω) E]

theorem ratGermPolynomial (p : Polynomial Ω) :
    ratCurveGerm Ω (algebraMap (Polynomial Ω) (RatFunc Ω) p) = Germ.ofFun (fun x : Ω => p.eval x) := by
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro x
  change RatFunc.eval (RingHom.id Ω) x (algebraMap (Polynomial Ω) (RatFunc Ω) p) = p.eval x
  simpa only [Algebra.algebraMap_self_apply,eval₂_id] using
    RatFunc.eval_algebraMap (RingHom.id Ω) x p

theorem fixedRelationGerm (J : E →+* curveGerm Ω)
    (hJ : ∀ r : RatFunc Ω, J (algebraMap (RatFunc Ω) E r) = ratCurveGerm Ω r)
    (w : E) (u : Ω → Ω) (hu : Germ.ofFun u = J w) (P : Polynomial (Polynomial Ω)) :
    (Germ.ofFun (fun x : Ω => planeEval P x (u x)) : curveGerm Ω) = J (relationEval (Ω := Ω) w P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add,map_add,← hP,← hQ]
    apply Germ.coe_eq.mpr
    apply Eventually.of_forall
    intro x
    simp only [planeEval,Polynomial.map_add,eval_add]
  | monomial n c =>
    have hh : relationEval (Ω := Ω) w (monomial n c) =
        algebraMap (RatFunc Ω) E (algebraMap (Polynomial Ω) (RatFunc Ω) c) * w^n := by
      change eval₂ _ _ _ = _
      rw [eval₂_monomial,RingHom.comp_apply]
    rw [hh,map_mul,map_pow,hJ,ratGermPolynomial,← hu]
    apply Germ.coe_eq.mpr
    apply Eventually.of_forall
    intro x
    simp only [planeEval,map_monomial,eval_monomial,coe_evalRingHom,Function.comp_apply]

theorem fixedRelationSpecializes (J : E →+* curveGerm Ω)
    (hJ : ∀ r : RatFunc Ω, J (algebraMap (RatFunc Ω) E r) = ratCurveGerm Ω r)
    (w : E) (u : Ω → Ω) (hu : Germ.ofFun u = J w) (P : Polynomial (Polynomial Ω))
    (he : relationEval (Ω := Ω) w P = 0) : ∀ᶠ x in (cofinite : Filter Ω), planeEval P x (u x) = 0 := by
  have h := fixedRelationGerm J hJ w u hu P
  rw [he,J.map_zero] at h
  exact Germ.coe_eq.mp h

theorem fixedIntegralCurveSpecialization (w : E) (hw : IsIntegral (RatFunc Ω) w) :
    ∃ (P : Polynomial (Polynomial Ω)) (t : ℕ), Irreducible P ∧ 0 < P.natDegree ∧ planeBudget P t ∧
      ∀ (J' : E →+* curveGerm Ω), (∀ r : RatFunc Ω, J' (algebraMap (RatFunc Ω) E r) = ratCurveGerm Ω r) →
        ∀ u : Ω → Ω, Germ.ofFun u = J' w → ∀ᶠ x in (cofinite : Filter Ω), planeEval P x (u x) = 0 := by
  obtain ⟨P,hi,hp,hb,he⟩ := fixedIrreduciblePlaneRelation w hw
  exact ⟨P,_,hi,hp,hb,fun J' h u hu => fixedRelationSpecializes J' h w u hu P he⟩

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Filter Polynomial
open scoped BigOperators

variable {Ω E : Type*} [Field Ω] [Field E]

/-- Only the coefficient rows present in P must have the specified germs. -/
theorem planePartialRelationGerm (ψ : Polynomial Ω →+* E) (J : E →+* curveGerm Ω)
    (w : E) (u : Ω → Ω) (hu : Germ.ofFun u = J w) (P : Polynomial (Polynomial Ω))
    (hrow : ∀ n ∈ P.support, J (ψ (P.coeff n)) = Germ.ofFun (fun x : Ω => (P.coeff n).eval x)) :
    (Germ.ofFun (fun x : Ω => planeEval P x (u x)) : curveGerm Ω) = J (P.eval₂ ψ w) := by
  have hfun : (fun x : Ω => planeEval P x (u x)) =
      ∑ n ∈ P.support, (fun x : Ω => (P.coeff n).eval x) * u^n := by
    funext x
    simp only [planeEval, eval_map, eval₂_eq_sum, Polynomial.sum, Finset.sum_apply,
      Pi.mul_apply, Pi.pow_apply, coe_evalRingHom]
  let γ : (Ω → Ω) →+* curveGerm Ω := Germ.coeRingHom cofinite
  change γ (fun x => planeEval P x (u x)) = _
  rw [hfun,map_sum,eval₂_eq_sum,Polynomial.sum,map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [map_mul,map_pow]
  change (Germ.ofFun (fun x : Ω => (P.coeff n).eval x) : curveGerm Ω) * (Germ.ofFun u)^n =
    J (ψ (P.coeff n)) * (J w)^n
  rw [hrow n hn,hu]

theorem planePartialGermSpecializes (ψ : Polynomial Ω →+* E) (J : E →+* curveGerm Ω)
    (w : E) (u : Ω → Ω) (hu : Germ.ofFun u = J w) (P : Polynomial (Polynomial Ω))
    (hrow : ∀ n ∈ P.support, J (ψ (P.coeff n)) = Germ.ofFun (fun x : Ω => (P.coeff n).eval x))
    (he : P.eval₂ ψ w = 0) :
    ∀ᶠ x in (cofinite : Filter Ω), planeEval P x (u x) = 0 := by
  have h := planePartialRelationGerm ψ J w u hu P hrow
  rw [he,map_zero] at h
  exact Germ.coe_eq.mp h

/-- A ring endomorphism may move other coefficients, but preserving the finitely many
    used rows is sufficient for equivariance of this evaluation. -/
theorem planeRowConjugateEval (ψ : Polynomial Ω →+* E) (τ : E →+* E)
    (w : E) (P : Polynomial (Polynomial Ω))
    (hfix : ∀ n ∈ P.support, τ (ψ (P.coeff n)) = ψ (P.coeff n)) :
    P.eval₂ ψ (τ w) = τ (P.eval₂ ψ w) := by
  simp only [eval₂_eq_sum,Polynomial.sum,map_sum,map_mul,map_pow]
  exact Finset.sum_congr rfl (fun n hn => by rw [hfix n hn])

theorem planePartialGermConjugates {ι : Type*} [Finite ι] (ψ : Polynomial Ω →+* E)
    (J : E →+* curveGerm Ω) (w : E) (P : Polynomial (Polynomial Ω))
    (hrow : ∀ n ∈ P.support, J (ψ (P.coeff n)) = Germ.ofFun (fun x : Ω => (P.coeff n).eval x))
    (he : P.eval₂ ψ w = 0) (τ : ι → E →+* E)
    (hfix : ∀ i, ∀ n ∈ P.support, τ i (ψ (P.coeff n)) = ψ (P.coeff n))
    (u : ι → Ω → Ω) (hu : ∀ i, Germ.ofFun (u i) = J (τ i w)) :
    ∀ᶠ x in (cofinite : Filter Ω), ∀ i : ι, planeEval P x (u i x) = 0 := by
  apply eventually_all.mpr
  intro i
  apply planePartialGermSpecializes ψ J (τ i w) (u i) (hu i) P hrow
  rw [planeRowConjugateEval ψ (τ i) w P (hfix i),he,map_zero]

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Filter Polynomial

variable {Ω E ι : Type*} [Field Ω] [Field E] [Fintype ι]

theorem distinctGermValues {v w : E} (J : E →+* curveGerm Ω) (h : v ≠ w)
    (f g : Ω → Ω) (hf : Germ.ofFun f = J v) (hg : Germ.ofFun g = J w) :
    ∀ᶠ x in (cofinite : Filter Ω), f x ≠ g x := by
  have hu : IsUnit (Germ.ofFun (fun x => f x - g x) : curveGerm Ω) := by
    change IsUnit ((Germ.ofFun f : curveGerm Ω) - Germ.ofFun g)
    rw [hf,hg,← map_sub]
    exact ((sub_ne_zero.mpr h).isUnit.map J)
  exact (germUnitNonzero cofinite _ hu).mono (fun _ he => sub_ne_zero.mp he)

theorem finiteGermInjective (J : E →+* curveGerm Ω) (v : ι → E) (hinj : Function.Injective v)
    (u : ι → Ω → Ω) (hu : ∀ i, Germ.ofFun (u i) = J (v i)) :
    ∀ᶠ x in (cofinite : Filter Ω), Function.Injective (fun i => u i x) := by
  classical
  have h : ∀ᶠ x in (cofinite : Filter Ω), ∀ i j : ι, i ≠ j → u i x ≠ u j x := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ hn => (hn hij).elim)
    · exact (distinctGermValues J (hinj.ne hij) _ _ (hu i) (hu j)).mono (fun _ h _ => h)
  filter_upwards [h] with x hx
  exact fun i j h => by_contra (fun hn => hx i j hn h)

theorem fixedFiniteOrbitPlane [Algebra (RatFunc Ω) E] (J : E →+* curveGerm Ω)
    (hJ : ∀ r : RatFunc Ω, J (algebraMap (RatFunc Ω) E r) = ratCurveGerm Ω r)
    (w : E) (hw : IsIntegral (RatFunc Ω) w) (σ : ι → E →ₐ[RatFunc Ω] E)
    (hs : Function.Injective (fun i => σ i w)) (u : ι → Ω → Ω)
    (hu : ∀ i, Germ.ofFun (u i) = J (σ i w)) :
    ∃ (P : Polynomial (Polynomial Ω)) (t : ℕ) (B : Finset Ω),
      Irreducible P ∧ 0 < P.natDegree ∧ planeBudget P t ∧
      ∀ x ∉ B, Function.Injective (fun i => u i x) ∧ ∀ i, planeEval P x (u i x) = 0 := by
  classical
  obtain ⟨P,t,hp,hdeg,hb,he⟩ := fixedIntegralCurveSpecialization w hw
  have Hall : ∀ᶠ x in (cofinite : Filter Ω), ∀ i : ι, planeEval P x (u i x) = 0 := by
    apply eventually_all.mpr
    intro i
    exact he (J.comp (σ i).toRingHom) (fun r => by
      change J (σ i (algebraMap (RatFunc Ω) E r)) = ratCurveGerm Ω r
      rw [(σ i).commutes,hJ]) (u i) (hu i)
  have H := (finiteGermInjective J _ hs u hu).and Hall
  let S := (eventually_cofinite.mp H).toFinset
  refine ⟨P,t,S,hp,hdeg,hb,?_⟩
  intro x hx
  by_contra hn
  exact hx (((eventually_cofinite.mp H).mem_toFinset).mpr hn)

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k Ω ι : Type*} [Field k] [Field Ω] [Algebra k Ω] [Fintype k] [Fintype ι]

/-- Distinct geometric orbit values which descend to k give distinct elements of
    the actual k-fibre, not merely distinct roots over the larger field. -/
theorem planeOrbitFibreCard (F : Polynomial (Polynomial Ω)) (x : k) (v : ι → Ω)
    (hinj : Function.Injective v) (hroot : ∀ i, planeEval F (algebraMap k Ω x) (v i) = 0)
    (hrange : ∀ i, v i ∈ Set.range (algebraMap k Ω)) :
    Fintype.card ι ≤ (subfieldFibre F x).card := by
  classical
  choose f hf using hrange
  let e : ι → ↥(subfieldFibre F x) := fun i =>
    ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf i]; exact hroot i⟩⟩
  have he : Function.Injective e := by
    intro i j h
    have hh : f i = f j := congrArg Subtype.val h
    exact hinj ((hf i).symm.trans ((congrArg (algebraMap k Ω) hh).trans (hf j)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e he

/-- Sum actual local lower bounds over an arbitrary chosen subset of the horizontal coordinates. -/
theorem planeSubsetFibreCapacity (F : Polynomial (Polynomial Ω)) (C : Finset k) (r : ℕ)
    (hr : ∀ x ∈ C, r ≤ (subfieldFibre F x).card) :
    r*C.card ≤ ∑ x : k, (subfieldFibre F x).card := by
  classical
  calc
    r*C.card = ∑ _x ∈ C, r := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ C, (subfieldFibre F x).card := Finset.sum_le_sum hr
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) (fun _ _ _ => Nat.zero_le _)

/-- All exceptional coordinates belong to a single fixed finite subset of the ambient
    field. The correction counts that set once per orbit element. -/
theorem planeOrbitCapacity (F : Polynomial (Polynomial Ω)) (t : ℕ) (B : Finset Ω)
    (u : ι → Ω → Ω) (hi : Irreducible F) (hF : planeBudget F t)
    (horbit : ∀ z ∉ B, Function.Injective (fun i => u i z) ∧ ∀ i, planeEval F z (u i z) = 0)
    (C : Finset k) (hrange : ∀ x ∈ C, algebraMap k Ω x ∉ B →
      ∀ i, u i (algebraMap k Ω x) ∈ Set.range (algebraMap k Ω)) :
    Fintype.card ι*C.card ≤ Fintype.card k + subfieldPlaneError t*Nat.sqrt (Fintype.card k) +
      Fintype.card ι*B.card := by
  classical
  let φ := algebraMap k Ω
  let G := C.filter (fun x => φ x ∉ B)
  let E := C.filter (fun x => φ x ∈ B)
  have hsplit : E.card+G.card = C.card :=
    Finset.card_filter_add_card_filter_not (fun x => φ x ∈ B)
  have hE : E.card ≤ B.card := by
    let e : k ↪ Ω := ⟨φ,φ.injective⟩
    have hs : E.map e ⊆ B := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      exact (Finset.mem_filter.mp hx).2
    simpa only [Finset.card_map] using Finset.card_le_card hs
  have hG : Fintype.card ι*G.card ≤ ∑ x : k, (subfieldFibre F x).card := by
    apply planeSubsetFibreCapacity
    intro x hx
    obtain ⟨hC,hB⟩ := Finset.mem_filter.mp hx
    exact planeOrbitFibreCard F x (fun i => u i (φ x)) (horbit _ hB).1 (horbit _ hB).2 (hrange _ hC hB)
  calc
    Fintype.card ι*C.card = Fintype.card ι*G.card+Fintype.card ι*E.card := by
      rw [← hsplit, Nat.mul_add, Nat.add_comm]
    _ ≤ (∑ x : k, (subfieldFibre F x).card)+Fintype.card ι*B.card :=
      Nat.add_le_add hG (Nat.mul_le_mul_left _ hE)
    _ ≤ _ := Nat.add_le_add_right (subfieldIrreduciblePlanePointCount (k := k) F t hi hF) _

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Filter Polynomial

universe u

variable {Ω E ι : Type*} [Field Ω] [Field E] [Fintype ι]

theorem fixedPlaneFamilyCapacity (P : Polynomial (Polynomial Ω)) (t : ℕ) (B : Finset Ω)
    (u : ι → Ω → Ω) (hi : Irreducible P) (hP : planeBudget P t)
    (horbit : ∀ z ∉ B, Function.Injective (fun i => u i z) ∧ ∀ i, planeEval P z (u i z) = 0) :
    ∀ (k : Type u) [Field k] [Algebra k Ω] [Fintype k], ∀ (S : Finset k) (A : Finset Ω),
      (∀ x ∈ S, algebraMap k Ω x ∉ A → ∀ i, u i (algebraMap k Ω x) ∈ Set.range (algebraMap k Ω)) →
      Fintype.card ι * S.card ≤ Fintype.card k +
        (subfieldPlaneError t+Fintype.card ι*B.card) * Nat.sqrt (Fintype.card k) +
          Fintype.card ι*A.card := by
  classical
  intro k _ _ _ S A hr
  have hnew (x : Ω) (hx : x ∉ B ∪ A) := horbit x (fun he => hx (Finset.mem_union_left A he))
  have he := planeOrbitCapacity P t (B ∪ A) u hi hP hnew S (fun x hx hA i =>
    hr x hx (fun ha => hA (Finset.mem_union_right B ha)) i)
  have hs : 1 ≤ Nat.sqrt (Fintype.card k) := Nat.sqrt_pos.mpr Fintype.card_pos
  have hB : Fintype.card ι*B.card ≤ (Fintype.card ι*B.card)*Nat.sqrt (Fintype.card k) := by
    simpa only [mul_one] using Nat.mul_le_mul_left (Fintype.card ι*B.card) hs
  have hU := Nat.mul_le_mul_left (Fintype.card ι) (Finset.card_union_le B A)
  rw [Nat.mul_add] at hU
  rw [Nat.add_mul]
  omega

theorem fixedGeneratorFamilyCapacity [Algebra (RatFunc Ω) E]
    (J : E →+* curveGerm Ω) (hJ : ∀ r : RatFunc Ω, J (algebraMap (RatFunc Ω) E r) = ratCurveGerm Ω r)
    (w : E) (hw : IsIntegral (RatFunc Ω) w) (σ : ι → E →ₐ[RatFunc Ω] E)
    (hs : Function.Injective (fun i => σ i w)) (u : ι → Ω → Ω)
    (hu : ∀ i, Germ.ofFun (u i) = J (σ i w)) :
    ∃ C : ℕ, ∀ (k : Type u) [Field k] [Algebra k Ω] [Fintype k], ∀ (S : Finset k) (A : Finset Ω),
      (∀ x ∈ S, algebraMap k Ω x ∉ A → ∀ i, u i (algebraMap k Ω x) ∈ Set.range (algebraMap k Ω)) →
      Fintype.card ι * S.card ≤ Fintype.card k + C*Nat.sqrt (Fintype.card k) + Fintype.card ι*A.card := by
  obtain ⟨P,t,B,hP,_,hb,ho⟩ := fixedFiniteOrbitPlane J hJ w hw σ hs u hu
  exact ⟨_,fixedPlaneFamilyCapacity P t B u hP hb ho⟩

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Filter Polynomial

universe u

variable {Ω E ι : Type*} [Field Ω] [Field E] [Fintype ι]

theorem fixedRowFamilyCapacity (ψ : Polynomial Ω →+* E) (w : E) (P : Polynomial (Polynomial Ω))
    (hi : Irreducible P) (he : P.eval₂ ψ w = 0) (J : E →+* curveGerm Ω)
    (hrow : ∀ n ∈ P.support, J (ψ (P.coeff n)) = Germ.ofFun (fun x : Ω => (P.coeff n).eval x))
    (σ : ι → E →+* E) (hs : Function.Injective (fun i => σ i w))
    (hfix : ∀ i, ∀ n ∈ P.support, σ i (ψ (P.coeff n)) = ψ (P.coeff n))
    (u : ι → Ω → Ω) (hu : ∀ i, Germ.ofFun (u i) = J (σ i w)) :
    ∃ C : ℕ, ∀ (k : Type u) [Field k] [Algebra k Ω] [Fintype k], ∀ (S : Finset k) (A : Finset Ω),
      (∀ x ∈ S, algebraMap k Ω x ∉ A → ∀ i, u i (algebraMap k Ω x) ∈ Set.range (algebraMap k Ω)) →
      Fintype.card ι*S.card ≤ Fintype.card k+C*Nat.sqrt (Fintype.card k)+Fintype.card ι*A.card := by
  classical
  have hl : ∀ᶠ z in (cofinite : Filter Ω), ∀ i : ι, planeEval P z (u i z) = 0 := by
    apply eventually_all.mpr
    intro i
    apply planePartialGermSpecializes ψ J (σ i w) (u i) (hu i) P hrow
    rw [planeRowConjugateEval ψ (σ i) w P (hfix i),he,map_zero]
  have hh := (finiteGermInjective J (fun i => σ i w) hs u hu).and hl
  let B := (eventually_cofinite.mp hh).toFinset
  have hf (z : Ω) (hz : z ∉ B) :
      Function.Injective (fun i => u i z) ∧ ∀ i, planeEval P z (u i z) = 0 := by
    by_contra hn
    exact hz ((eventually_cofinite.mp hh).mem_toFinset.mpr hn)
  exact ⟨_,fixedPlaneFamilyCapacity P (fixedPlaneDegree P) B u hi (fixedPlaneDegreeBudget P) hf⟩

theorem choosePlaneOfFixedRelation (ψ : Polynomial Ω →+* E) (w : E)
    (hn : ∃ R : Polynomial (Polynomial Ω), R ≠ 0 ∧ R.eval₂ ψ w = 0) :
    ∃ P : Polynomial (Polynomial Ω), Irreducible P ∧ P.eval₂ ψ w = 0 ∧
      planeBudget P (fixedPlaneDegree P) := by
  obtain ⟨R,hr,he⟩ := hn
  obtain ⟨P,hP,h⟩ := factorOfVanishing (eval₂RingHom ψ w) R hr he
  exact ⟨P,hP,h,fixedPlaneDegreeBudget P⟩

end GoldbachDesk.Hayes
