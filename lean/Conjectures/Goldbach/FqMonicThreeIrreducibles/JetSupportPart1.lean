import Conjectures.Goldbach.FqMonicThreeIrreducibles.TraceCorePart1
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

section

namespace FqMonicThree.Jet

open Polynomial
open scoped BigOperators

section Abstract
variable {G : Type*} [CommGroup G] [Fintype G]

/-- Unnormalised multiplicative Fourier coefficient, with inverse character convention. -/
noncomputable def coefficient (f : G → ℂ) (χ : G →* ℂˣ) : ℂ :=
  ∑ x : G, f x * (↑((χ x)⁻¹) : ℂ)

/-- A translating eigenfunction has no coefficient away from its prescribed restriction. -/
theorem nonzero_restrict (K : Subgroup G) (f : G → ℂ) (θ : K →* ℂˣ)
    (hcov : ∀ (x : G) (h : K), f (x*h) = f x * (↑(θ h) : ℂ))
    {χ : G →* ℂˣ} (hn : coefficient f χ ≠ 0) (h : K) :
    χ h = θ h := by
  classical
  have e : coefficient f χ = coefficient f χ * ((↑(θ h) : ℂ) * (↑((χ h)⁻¹) : ℂ)) := by
    calc
      coefficient f χ =
          ∑ x : G, f (x * (h : G)) * (↑((χ (x * (h : G)))⁻¹) : ℂ) :=
        (Equiv.sum_comp (Equiv.mulRight (h : G)) (fun x => f x * (↑((χ x)⁻¹) : ℂ))).symm
      _ = _ := by
        unfold coefficient
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        rw [hcov, map_mul, mul_inv_rev, Units.val_mul]
        ring
  have h1 : (1 : ℂ) = (↑(θ h) : ℂ) * (↑((χ h)⁻¹) : ℂ) :=
    mul_left_cancel₀ hn (by simpa only [mul_one] using e)
  have h2 : (χ h : ℂ) = θ h := by
    calc
      (χ h : ℂ) = (1 : ℂ) * (χ h : ℂ) := by simp
      _ = _ := by rw [h1, mul_assoc]; simp
  exact Units.ext h2

/-- Sharp representation-theoretic bound: no more than one dual of the quotient. -/
theorem card_support_le_quotient (K : Subgroup G) (f : G → ℂ) (θ : K →* ℂˣ)
    (hcov : ∀ (x : G) (h : K), f (x*h) = f x * (↑(θ h) : ℂ)) :
    Nat.card {χ : G →* ℂˣ // coefficient f χ ≠ 0} ≤ Nat.card (G ⧸ K) := by
  classical
  let S := {χ : G →* ℂˣ // coefficient f χ ≠ 0}
  by_cases hs : Nonempty S
  · let χ₀ : S := hs.some
    let H' := (CommGroup.subgroupOrderIsoSubgroupMonoidHom G ℂ K).ofDual
    let ι (χ : S) : H' := ⟨χ.1 / χ₀.1, by
      apply (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ K _).2
      intro h hh
      have ea := nonzero_restrict K f θ hcov χ.2 ⟨h, hh⟩
      have eb := nonzero_restrict K f θ hcov χ₀.2 ⟨h, hh⟩
      change χ.1 h / χ₀.1 h = 1
      exact div_eq_one.mpr (ea.trans eb.symm)⟩
    have hi : Function.Injective ι := by
      intro χ ψ eq
      apply Subtype.ext
      exact (div_left_inj).mp (congrArg Subtype.val eq)
    exact (Nat.card_le_card_of_injective ι hi).trans_eq
      (CommGroup.card_subgroupOrderIsoSubgroupMonoidHom ℂ K)
  · have : IsEmpty S := not_nonempty_iff.mp hs
    change Nat.card S ≤ _
    simp

end Abstract

section Jets
variable {K : Type*} [CommRing K]

/-- Degrees d+2,d+3 are the last two of a truncated unit of order d+3 (so order≥3). -/
noncomputable def twin (d : ℕ) (u v : K) : K[X] :=
  1 + C u * X^(d+2) + C v * X^(d+3)

theorem twin_mul_coeff (P : K[X]) (d i : ℕ) (u v : K) :
    (P * twin d u v).coeff i = P.coeff i +
      (if d+2 ≤ i then P.coeff (i-(d+2)) * u else 0) +
      (if d+3 ≤ i then P.coeff (i-(d+3)) * v else 0) := by
  simp only [twin, mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X_pow', coeff_mul_C]

theorem twin_mul_low (P : K[X]) (d i : ℕ) (hi : i < d+2) (u v : K) :
    (P * twin d u v).coeff i = P.coeff i := by
  rw [twin_mul_coeff]
  simp [show ¬ d+2 ≤ i by omega, show ¬ d+3 ≤ i by omega]

theorem twin_mul_last (P : K[X]) (d : ℕ) (h0 : P.coeff 0 = 1)
    (c : K) (hc : P.coeff 1 = c) (u v : K) :
    (P * twin d u v).coeff (d+2) = P.coeff (d+2) + u ∧
    (P * twin d u v).coeff (d+3) = P.coeff (d+3) + v + c*u := by
  constructor
  · rw [twin_mul_coeff]
    simp [h0,show ¬ d+3 ≤ d+2 by omega]
  · rw [twin_mul_coeff]
    simp [h0, hc, show d+2 ≤ d+3 by omega, show d+3-(d+2)=1 by omega]
    ring

noncomputable def linearPhase (w : ℕ → K) (d : ℕ) (P : K[X]) : K :=
  ∑ i ∈ Finset.range (d+4), w i * P.coeff i

theorem linearPhase_twin (w : ℕ → K) (d : ℕ) (P : K[X]) (h0 : P.coeff 0 = 1)
    (c : K) (hc : P.coeff 1 = c) (u v : K) :
    linearPhase w d (P*twin d u v) = linearPhase w d P +
      (w (d+2)*u + w (d+3)*(v+c*u)) := by
  have hlow : ∑ i ∈ Finset.range (d+2), w i * (P*twin d u v).coeff i =
      ∑ i ∈ Finset.range (d+2), w i * P.coeff i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [twin_mul_low P d i (Finset.mem_range.mp hi)]
  obtain ⟨h1,h2⟩ := twin_mul_last P d h0 c hc u v
  unfold linearPhase
  simp only [show d+4=(d+2)+1+1 by omega, Finset.sum_range_succ, hlow, h1, h2]
  ring

/-- The support flag is preserved and the full additive polynomial phase gets a fixed multiplier. -/
theorem flagged_twin (w : ℕ → K) (ψ : AddChar K ℂ) (d : ℕ) (P : K[X])
    (h0 : P.coeff 0=1) (c u v : K) [DecidableEq K] :
    (if (P*twin d u v).coeff 1=c then ψ (linearPhase w d (P*twin d u v)) else 0) =
    (if P.coeff 1=c then ψ (linearPhase w d P) else 0) *
      ψ (w (d+2)*u + w (d+3)*(v+c*u)) := by
  rw [twin_mul_low P d 1 (by omega) u v]
  by_cases hc : P.coeff 1=c
  · simp [hc, linearPhase_twin w d P h0 c hc u v, ψ.map_add_eq_mul]
  · simp [hc]

end Jets
end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open scoped BigOperators

variable (K : Type*) [Field K]

abbrev Trunc (d : ℕ) := AdjoinRoot ((X : K[X])^(d+4))

noncomputable def classOf (d : ℕ) : K[X] →+* Trunc K d :=
  AdjoinRoot.mk _
noncomputable def polyRep (d : ℕ) (a : Trunc K d) : K[X] :=
  AdjoinRoot.modByMonicHom (monic_X_pow _) a
theorem class_polyRep (d : ℕ) (a : Trunc K d) : classOf K d (polyRep K d a) = a :=
  AdjoinRoot.mk_leftInverse (monic_X_pow _) a

theorem coeff_classOf (d i : ℕ) (hi : i<d+4) (P : K[X]) :
    (polyRep K d (classOf K d P)).coeff i = P.coeff i := by
  have he := class_polyRep K d (classOf K d P)
  have hdvd := AdjoinRoot.mk_eq_mk.mp he
  have h := Polynomial.X_pow_dvd_iff.mp hdvd i hi
  simpa only [coeff_sub, sub_eq_zero] using h

noncomputable def evZero (d : ℕ) : Trunc K d →+* K :=
  AdjoinRoot.lift (RingHom.id K) 0 (by simp)
theorem evZero_mk (d : ℕ) (P : K[X]) : evZero K d (classOf K d P) = P.coeff 0 := by
  simp [evZero, classOf]
theorem val_evZero (d : ℕ) (a : Trunc K d) :
    evZero K d a = (polyRep K d a).coeff 0 := by
  rw [← evZero_mk, class_polyRep]

/-- The exact group 1+X K[X]/X^(d+4), as the constant-1 kernel inside quotient units. -/
noncomputable def principalUnits (d : ℕ) : Subgroup (Trunc K d)ˣ :=
  (Units.map (evZero K d).toMonoidHom).ker

theorem twin_low_self (d i : ℕ) (hi : i<d+2) (u v : K) :
    (twin d u v).coeff i = (1 : K[X]).coeff i := by
  simpa using twin_mul_low (1 : K[X]) d i hi u v

theorem twin_last_self (d : ℕ) (u v : K) :
    (twin d u v).coeff (d+2)=u ∧ (twin d u v).coeff (d+3)=v := by
  simpa [Polynomial.coeff_one] using twin_mul_last (1 : K[X]) d (by simp) 0 (by simp [Polynomial.coeff_one]) u v

theorem class_twin_mul (d : ℕ) (u v u' v' : K) :
    classOf K d (twin d u v * twin d u' v') = classOf K d (twin d (u+u') (v+v')) := by
  apply AdjoinRoot.mk_eq_mk.mpr
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub,sub_eq_zero]
  have h0 : (twin d u v).coeff 0 = 1 := by rw [twin_low_self K d 0 (by omega)]; simp
  have h1 : (twin d u v).coeff 1 = 0 := by rw [twin_low_self K d 1 (by omega)]; simp [Polynomial.coeff_one]
  by_cases h : i<d+2
  · rw [twin_mul_low _ d i h, twin_low_self K d i h, twin_low_self K d i h]
  · obtain h'|h' : i=d+2 ∨ i=d+3 := by omega
    · subst i
      rw [(twin_mul_last _ d h0 0 h1 u' v').1,(twin_last_self K d u v).1,
        (twin_last_self K d (u+u') (v+v')).1]
    · subst i
      rw [(twin_mul_last _ d h0 0 h1 u' v').2,(twin_last_self K d u v).2,
        (twin_last_self K d (u+u') (v+v')).2]
      simp

noncomputable def twinRaw (d : ℕ) : Multiplicative (K × K) →* Trunc K d where
  toFun x := classOf K d (twin d x.toAdd.1 x.toAdd.2)
  map_one' := by simp [twin]
  map_mul' x y := by
    change classOf K d (twin d (x.toAdd.1+y.toAdd.1) (x.toAdd.2+y.toAdd.2)) = _
    rw [← class_twin_mul, map_mul]

noncomputable def twinGroup (d : ℕ) : Multiplicative (K × K) →* principalUnits K d :=
  (twinRaw K d).toHomUnits.codRestrict _ fun x => by
    change Units.map (evZero K d).toMonoidHom ((twinRaw K d).toHomUnits x) = 1
    apply Units.ext
    change evZero K d (classOf K d (twin d x.toAdd.1 x.toAdd.2)) = 1
    rw [evZero_mk, twin_low_self K d 0 (by omega)]
    simp

theorem twinGroup_injective (d : ℕ) : Function.Injective (twinGroup K d) := by
  intro a b eq
  have he : classOf K d (twin d a.toAdd.1 a.toAdd.2) =
      classOf K d (twin d b.toAdd.1 b.toAdd.2) :=
    congrArg (fun c : principalUnits K d => (c.1 : Trunc K d)) eq
  have hcoeff (i : ℕ) (hi : i<d+4) :
      (twin d a.toAdd.1 a.toAdd.2).coeff i = (twin d b.toAdd.1 b.toAdd.2).coeff i := by
    rw [← coeff_classOf K d i hi (twin d a.toAdd.1 a.toAdd.2),
      ← coeff_classOf K d i hi (twin d b.toAdd.1 b.toAdd.2), he]
  have e1 := (twin_last_self K d a.toAdd.1 a.toAdd.2).1.symm.trans
    ((hcoeff (d+2) (by omega)).trans (twin_last_self K d b.toAdd.1 b.toAdd.2).1)
  have e2 := (twin_last_self K d a.toAdd.1 a.toAdd.2).2.symm.trans
    ((hcoeff (d+3) (by omega)).trans (twin_last_self K d b.toAdd.1 b.toAdd.2).2)
  exact Multiplicative.toAdd.injective (Prod.ext e1 e2)

theorem card_twinGroup_range (d : ℕ) : Nat.card (twinGroup K d).range = (Nat.card K)^2 := by
  change Nat.card (Set.range (twinGroup K d)) = _
  rw [Nat.card_range_of_injective (twinGroup_injective K d)]
  change Nat.card (K × K) = _
  simp [Nat.card_prod,pow_two]

end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open scoped BigOperators

variable (K : Type*) [Field K] [DecidableEq K]

noncomputable def unitTest (d : ℕ) (w : ℕ → K) (ψ : AddChar K ℂ)
    (c : K) (x : principalUnits K d) : ℂ :=
  let p := polyRep K d (x.1 : Trunc K d)
  if p.coeff 1=c then ψ (linearPhase w d p) else 0

theorem unitTest_of_class (d : ℕ) (w : ℕ → K) (ψ : AddChar K ℂ) (c : K)
    (x : principalUnits K d) (p : K[X]) (hp : classOf K d p = (x.1 : Trunc K d)) :
    unitTest K d w ψ c x = (if p.coeff 1=c then ψ (linearPhase w d p) else 0) := by
  have hlin : linearPhase w d (polyRep K d (classOf K d p)) = linearPhase w d p := by
    unfold linearPhase
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_classOf K d i (Finset.mem_range.mp hi)]
  simp only [unitTest, ← hp, coeff_classOf K d 1 (by omega) p, hlin]

noncomputable def twinTwist (d : ℕ) (w : ℕ → K) (ψ : AddChar K ℂ) (c : K) :
    Multiplicative (K × K) →* ℂˣ :=
  ({toFun := fun a => ψ (w (d+2)*a.toAdd.1 + w (d+3)*(a.toAdd.2+c*a.toAdd.1))
    map_one' := by simp
    map_mul' := by
      intro a b
      rw [← ψ.map_add_eq_mul]
      apply congrArg ψ
      change _ * (a.toAdd.1+b.toAdd.1) + _ * ((a.toAdd.2+b.toAdd.2)+c*(a.toAdd.1+b.toAdd.1)) = _
      ring} : Multiplicative (K × K) →* ℂ).toHomUnits

theorem unitTest_translate (d : ℕ) (w : ℕ → K) (ψ : AddChar K ℂ) (c : K)
    (x : principalUnits K d) (a : Multiplicative (K × K)) :
    unitTest K d w ψ c (x * twinGroup K d a) =
      unitTest K d w ψ c x * (↑(twinTwist K d w ψ c a) : ℂ) := by
  let p := polyRep K d (x.1 : Trunc K d)
  have hp : classOf K d p = x.1 := class_polyRep K d _
  have hpc : evZero K d (x.1 : Trunc K d)=1 := congrArg Units.val x.property
  have h0 : p.coeff 0 = 1 := (val_evZero K d _).symm.trans hpc
  have hp' : classOf K d (p * twin d a.toAdd.1 a.toAdd.2) =
        ((x * twinGroup K d a).1 : Trunc K d) := by
    rw [map_mul,hp]; rfl
  rw [unitTest_of_class K d w ψ c (x * twinGroup K d a) _ hp',
    unitTest_of_class K d w ψ c x p hp]
  exact flagged_twin w ψ d p h0 c a.toAdd.1 a.toAdd.2

variable (G : Type*) [CommGroup G]
noncomputable def mixedJets (d : ℕ) : Multiplicative (K × K) →* G × principalUnits K d :=
  (1 : Multiplicative (K × K) →* G).prod (twinGroup K d)
omit [DecidableEq K] in
theorem mixedJets_injective (d : ℕ) : Function.Injective (mixedJets K G d) := by
  intro a b he
  exact twinGroup_injective K d (congrArg Prod.snd he)

noncomputable instance truncFinite (d : ℕ) [Finite K] : Finite (Trunc K d) :=
  Finite.of_equiv _ (AdjoinRoot.powerBasisAux' (monic_X_pow (R:=K) (d+4))).equivFun.symm.toEquiv

noncomputable instance principalUnitsFintype (d : ℕ) [Finite K] : Fintype (principalUnits K d) :=
  Fintype.ofFinite _

/-- For the actual truncated units, *all* Fourier support cuts by q², including any finite ray side. -/
theorem flagged_mixed_fourier_card [Fintype G] [Finite K]
    (d : ℕ) (w : ℕ → K) (ψ : AddChar K ℂ) (c : K) (finiteTest : G → ℂ) :
    Nat.card {χ : (G × principalUnits K d) →* ℂˣ //
      coefficient (fun x : G × principalUnits K d => finiteTest x.1 * unitTest K d w ψ c x.2) χ ≠ 0}
        * (Nat.card K)^2 ≤ Nat.card (G × principalUnits K d) := by
  classical
  let ρ := mixedJets K G d
  have hi : Function.Injective ρ := mixedJets_injective K G d
  let e := MonoidHom.ofInjective hi
  let θ := (twinTwist K d w ψ c).comp e.symm.toMonoidHom
  let f : G × principalUnits K d → ℂ := fun x => finiteTest x.1 * unitTest K d w ψ c x.2
  have hcov (x : G × principalUnits K d) (h : ρ.range) :
      f (x * (h : G × principalUnits K d)) = f x * (↑(θ h) : ℂ) := by
    let a := e.symm h
    have hh : ρ a = h.1 := MonoidHom.apply_ofInjective_symm hi h
    rw [← hh]
    change finiteTest (x.1 * 1) * unitTest K d w ψ c (x.2 * twinGroup K d a) =
      (finiteTest x.1 * unitTest K d w ψ c x.2) * (↑(twinTwist K d w ψ c a) : ℂ)
    rw [mul_one, unitTest_translate]; ring
  have hc := card_support_le_quotient ρ.range f θ hcov
  have hr : Nat.card ρ.range = (Nat.card K)^2 := by
    change Nat.card (Set.range ρ) = _
    rw [Nat.card_range_of_injective hi]
    change Nat.card (K × K) = _
    simp [Nat.card_prod,pow_two]
  rw [← hr, ρ.range.card_eq_card_quotient_mul_card_subgroup]
  exact Nat.mul_le_mul_right _ hc

end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Complex
open scoped BigOperators ComplexConjugate

section Fourier
variable {G : Type*} [CommGroup G] [Fintype G]
noncomputable local instance groupDecidableEq : DecidableEq G := Classical.decEq G
noncomputable local instance dualFintype : Fintype (G →* ℂˣ) := Fintype.ofFinite _

theorem norm_eval_character (χ : G →* ℂˣ) (x : G) : ‖(χ x : ℂ)‖ = 1 :=
  (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite x)).norm_eq_one

theorem conj_inv_character (χ : G →* ℂˣ) (x : G) :
    conj (↑((χ x)⁻¹) : ℂ) = (χ x : ℂ) := by
  rw [Units.val_inv_eq_inv_val]
  rw [Complex.inv_eq_conj (norm_eval_character χ x)]
  simp

theorem dual_orthogonality (x : G) :
    (∑ χ : G →* ℂˣ, (χ x : ℂ)) = if x=1 then (Fintype.card G : ℂ) else 0 := by
  classical
  by_cases hx : x=1
  · subst x
    have hc : Fintype.card (G →* ℂˣ) = Fintype.card G := by
      simpa only [Nat.card_eq_fintype_card] using
        (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ)
    simp [hc]
  · simp only [hx, ite_false]
    obtain ⟨ξ,hξ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
    let S : ℂ := ∑ χ : G →* ℂˣ, (χ x : ℂ)
    have hs : S = S*(ξ x : ℂ) := by
      calc
        _ = ∑ χ : G →* ℂˣ, (↑((χ*ξ) x) : ℂ) :=
          (Equiv.sum_comp (Equiv.mulRight ξ) (fun χ : G →* ℂˣ => (χ x : ℂ))).symm
        _ = _ := by dsimp [S]; rw [Finset.sum_mul]
    by_contra h
    have hh : (1 : ℂ) = (ξ x : ℂ) := mul_left_cancel₀ h (by simpa only [mul_one] using hs)
    exact hξ (Units.ext hh.symm)

theorem inversion_unnormalized (f : G → ℂ) (x : G) :
    (∑ χ : G →* ℂˣ, coefficient f χ * (χ x : ℂ)) = (Fintype.card G : ℂ) * f x := by
  classical
  calc
    _ = ∑ χ : G →* ℂˣ, ∑ y : G, f y * (↑(χ (y⁻¹*x)) : ℂ) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [coefficient,Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [mul_assoc]
    _ = ∑ y : G, f y * ∑ χ : G →* ℂˣ, (↑(χ (y⁻¹*x)) : ℂ) := by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    _ = _ := by
      simp_rw [dual_orthogonality, inv_mul_eq_one, mul_ite, mul_zero]
      simp [mul_comm]

theorem complex_plancherel (f g : G → ℂ) :
    (∑ χ : G →* ℂˣ, coefficient f χ * conj (coefficient g χ)) =
        (Fintype.card G : ℂ) * ∑ x : G, f x * conj (g x) := by
  classical
  calc
    _ = ∑ χ : G →* ℂˣ, ∑ x : G, conj (g x) * (coefficient f χ * (χ x : ℂ)) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      conv_lhs => arg 2; rw [coefficient, map_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul,conj_inv_character]
      ring
    _ = ∑ x : G, conj (g x) * (∑ χ : G →* ℂˣ, coefficient f χ * (χ x : ℂ)) := by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    _ = _ := by
      simp_rw [inversion_unnormalized]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring

theorem normsq_plancherel (f : G → ℂ) :
    (∑ χ : G →* ℂˣ, ‖coefficient f χ‖^2) =
        (Fintype.card G : ℝ) * ∑ x : G, ‖f x‖^2 := by
  classical
  have h := complex_plancherel f f
  simp_rw [Complex.mul_conj'] at h
  exact_mod_cast h

/-- Cauchy and the *actual* nonzero spectrum, with no dependence on a chosen subgroup. -/
theorem l1_sq_le_support_energy (f : G → ℂ) :
    (∑ χ : G →* ℂˣ, ‖coefficient f χ‖)^2 ≤
        ((Nat.card {χ : G →* ℂˣ // coefficient f χ ≠ 0} : ℕ) : ℝ)
        * ((Fintype.card G : ℝ) * ∑ x : G, ‖f x‖^2) := by
  classical
  let S : Finset (G →* ℂˣ) := Finset.univ.filter fun χ => coefficient f χ ≠ 0
  have hsum : ∑ χ : G →* ℂˣ, ‖coefficient f χ‖ = ∑ χ ∈ S, ‖coefficient f χ‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro χ hχ hn
    have h0 : coefficient f χ = 0 := by simpa [S] using hn
    simp [h0]
  have hsum2 : ∑ χ : G →* ℂˣ, ‖coefficient f χ‖^2 = ∑ χ ∈ S, ‖coefficient f χ‖^2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro χ hχ hn
    have h0 : coefficient f χ = 0 := by simpa [S] using hn
    simp [h0]
  have hcard : Nat.card {χ : G →* ℂˣ // coefficient f χ ≠ 0} = S.card := by
    simp [S,Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum,← normsq_plancherel,hsum2,hcard]
  exact sq_sum_le_card_mul_sum_sq

end Fourier
end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open scoped BigOperators

section Moment
variable {G : Type*} [CommGroup G] [Fintype G]
noncomputable local instance dualFT : Fintype (G →* ℂˣ) := Fintype.ofFinite _

noncomputable def rayMoment (a : G → ℂ) (χ : G →* ℂˣ) : ℂ :=
  ∑ x : G, a x * (χ x : ℂ)

noncomputable def centered (a f : G → ℂ) : ℂ :=
  ∑ x : G, a x * f x - (∑ x : G, a x) * (∑ x : G, f x) / (Fintype.card G : ℂ)

theorem spectral_identity (a f : G → ℂ) :
    (∑ χ : G →* ℂˣ, coefficient f χ * rayMoment a χ) =
      (Fintype.card G : ℂ) * ∑ x : G, a x * f x := by
  classical
  calc
    _ = ∑ χ : G →* ℂˣ, ∑ x : G, a x * (coefficient f χ * (χ x : ℂ)) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [rayMoment,Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    _ = ∑ x : G, a x * (∑ χ : G →* ℂˣ, coefficient f χ * (χ x : ℂ)) := by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    _ = _ := by
      simp_rw [inversion_unnormalized]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring

theorem norm_centered_times_card (a f : G → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (ha : ∀ χ : G →* ℂˣ, χ≠1 → ‖rayMoment a χ‖≤E) :
    (Fintype.card G : ℝ)*‖centered a f‖ ≤ E * ∑ χ : G →* ℂˣ, ‖coefficient f χ‖ := by
  classical
  let s : Finset (G →* ℂˣ) := Finset.univ.erase 1
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : (Fintype.card G : ℂ)*centered a f = ∑ χ ∈ s, coefficient f χ * rayMoment a χ := by
    have h := Finset.sum_erase_add (s:=Finset.univ)
      (f:=fun χ : G →* ℂˣ => coefficient f χ * rayMoment a χ) (by simp : (1 : G →* ℂˣ)∈Finset.univ)
    rw [spectral_identity] at h
    have hcf : coefficient f 1 = ∑ x : G, f x := by simp [coefficient]
    have hca : rayMoment a 1 = ∑ x : G, a x := by simp [rayMoment]
    rw [hcf,hca] at h
    dsimp [s]
    rw [eq_sub_of_add_eq h]
    unfold centered
    field_simp
  calc
    _ = ‖(Fintype.card G : ℂ)*centered a f‖ := by simp
    _ ≤ ∑ χ ∈ s, ‖coefficient f χ * rayMoment a χ‖ := by rw [hs]; exact norm_sum_le _ _
    _ ≤ ∑ χ ∈ s, E * ‖coefficient f χ‖ := by
      refine Finset.sum_le_sum fun χ hχ => ?_
      rw [norm_mul,mul_comm E]
      exact mul_le_mul_of_nonneg_left (ha χ (Finset.mem_erase.mp hχ).1) (norm_nonneg _)
    _ ≤ ∑ χ : G →* ℂˣ, E * ‖coefficient f χ‖ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro χ _ _; positivity
    _ = _ := (Finset.mul_sum ..).symm

theorem centered_sq_le_analytic_energy (a f : G → ℂ) (E : ℝ) (hE : 0≤E)
    (ha : ∀ χ : G →* ℂˣ, χ≠1 → ‖rayMoment a χ‖≤E) :
    (Fintype.card G : ℝ) * ‖centered a f‖^2 ≤ E^2 *
      (Nat.card {χ : G →* ℂˣ // coefficient f χ ≠ 0} : ℝ) * ∑ x : G, ‖f x‖^2 := by
  classical
  have h₁ := norm_centered_times_card a f E hE ha
  have h₂ : ((Fintype.card G : ℝ) * ‖centered a f‖)^2 ≤
      E^2*(∑ χ : G →* ℂˣ, ‖coefficient f χ‖)^2 := by
    rw [←mul_pow]
    gcongr
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (l1_sq_le_support_energy f) (sq_nonneg E))
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hn).mp
  convert h₃ using 1 <;> ring

end Moment

section Mixed

/-- The concrete double-jet error: exact gain q² in the *squared* centered moment. -/
theorem square_error_mixed_jet
    (K : Type*) [Field K] [DecidableEq K] [Finite K]
    (G : Type*) [CommGroup G] [Fintype G] (d : ℕ)
    (w : ℕ → K) (ψ : AddChar K ℂ) (c : K) (v : G → ℂ)
    (a : G × principalUnits K d → ℂ) (E : ℝ) (hE : 0≤E)
    (ha : ∀ χ : (G × principalUnits K d) →* ℂˣ, χ≠1 → ‖rayMoment a χ‖≤E) :
    let f := fun x : G × principalUnits K d => v x.1 * unitTest K d w ψ c x.2
    (Nat.card K : ℝ)^2 * ‖centered a f‖^2 ≤ E^2 * ∑ x, ‖f x‖^2 := by
  classical
  dsimp only
  let f := fun x : G × principalUnits K d => v x.1 * unitTest K d w ψ c x.2
  let N : ℝ := Fintype.card (G × principalUnits K d)
  let S : ℝ := (Nat.card {χ : (G × principalUnits K d) →* ℂˣ // coefficient f χ ≠ 0} : ℝ)
  have hn : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (G × principalUnits K d))
  have h₁ : N*‖centered a f‖^2 ≤ E^2*S*∑ x, ‖f x‖^2 :=
    centered_sq_le_analytic_energy a f E hE ha
  have h₂ : S*(Nat.card K : ℝ)^2≤N := by
    dsimp [S,N,f]
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using
      flagged_mixed_fourier_card K G d w ψ c v)
  change (Nat.card K : ℝ)^2 * ‖centered a f‖^2 ≤ E^2 * ∑ x, ‖f x‖^2
  apply (mul_le_mul_iff_right₀ hn).mp
  calc
    _ = (N*‖centered a f‖^2)*(Nat.card K : ℝ)^2 := by ring
    _ ≤ (E^2*S*∑ x, ‖f x‖^2)*(Nat.card K : ℝ)^2 := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = (E^2*(∑ x, ‖f x‖^2))*(S*(Nat.card K : ℝ)^2) := by ring
    _ ≤ (E^2*(∑ x, ‖f x‖^2))*N := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := mul_comm _ _

end Mixed
end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open scoped BigOperators

variable (K : Type*) [Field K]

theorem principal_rep_constant (d : ℕ) (x : principalUnits K d) :
    (polyRep K d (x.1 : Trunc K d)).coeff 0 = 1 := by
  rw [← val_evZero]
  exact congrArg Units.val x.property

/-- First nonconstant coefficient: a homomorphism into the additive group of the field. -/
noncomputable def firstJet (d : ℕ) : principalUnits K d →* Multiplicative K where
  toFun x := Multiplicative.ofAdd ((polyRep K d (x.1 : Trunc K d)).coeff 1)
  map_one' := by
    change (polyRep K d 1).coeff 1 = 0
    rw [← map_one (classOf K d), coeff_classOf K d 1 (by omega)]
    simp [Polynomial.coeff_one]
  map_mul' u v := by
    let p := polyRep K d (u.1 : Trunc K d)
    let r := polyRep K d (v.1 : Trunc K d)
    have hpr : classOf K d (p*r) = ((u*v).1 : Trunc K d) := by
      rw [map_mul,class_polyRep,class_polyRep];rfl
    change (polyRep K d ((u*v).1 : Trunc K d)).coeff 1 = p.coeff 1+r.coeff 1
    rw [← hpr,coeff_classOf K d 1 (by omega), Polynomial.mul_coeff_one]
    have hp : p.coeff 0=1 := principal_rep_constant K d u
    have hr : r.coeff 0=1 := principal_rep_constant K d v
    rw [hp,hr];ring

theorem firstJet_surjective (d : ℕ) : Function.Surjective (firstJet K d) := by
  intro t
  let p : K[X] := 1 + C t.toAdd * X
  have hz : IsNilpotent (classOf K d (C t.toAdd * X)) := by
    use d+4
    rw [← map_pow, mul_pow]
    apply AdjoinRoot.mk_eq_zero.mpr
    exact dvd_mul_left _ _
  have hu : IsUnit (classOf K d p) := by
    change IsUnit (classOf K d (1+C t.toAdd*X))
    rw [map_add,map_one]
    exact hz.isUnit_one_add
  let u := hu.unit
  have heu : (u : Trunc K d)= classOf K d p := hu.unit_spec
  have hm : u ∈ principalUnits K d := by
    change Units.map (evZero K d).toMonoidHom u = 1
    apply Units.ext
    change evZero K d (u : Trunc K d) = 1
    rw [heu,evZero_mk]
    simp [p]
  refine ⟨⟨u,hm⟩,?_⟩
  change (polyRep K d (u : Trunc K d)).coeff 1 = t.toAdd
  rw [heu,coeff_classOf K d 1 (by omega)]
  simp [p,Polynomial.coeff_one]

variable [Fintype K] [DecidableEq K]

theorem exact_flag_count (d : ℕ) (c : K) :
    (Finset.univ.filter fun u : principalUnits K d =>
      (polyRep K d (u.1 : Trunc K d)).coeff 1=c).card * Fintype.card K =
      Fintype.card (principalUnits K d) := by
  classical
  let φ := firstJet K d
  let T := Finset.univ.filter fun u : principalUnits K d => φ u = Multiplicative.ofAdd c
  have hs (t : Multiplicative K) :
      Fintype.card {u : principalUnits K d // φ u=t} = T.card := by
    rw [Fintype.card_subtype]
    exact MonoidHom.card_fiber_eq_of_mem_range φ (firstJet_surjective K d t)
      (firstJet_surjective K d (Multiplicative.ofAdd c))
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv φ)
  rw [Fintype.card_sigma] at he
  simp_rw [hs] at he
  change T.card * Fintype.card K = _
  simpa [mul_comm] using he

theorem exact_flag_energy (d : ℕ) (w : ℕ → K) (ψ : AddChar K ℂ) (c : K) :
    (∑ u : principalUnits K d, ‖unitTest K d w ψ c u‖^2)*(Fintype.card K : ℝ) =
       Fintype.card (principalUnits K d) := by
  classical
  have h (u : principalUnits K d) : ‖unitTest K d w ψ c u‖^2 =
      if (polyRep K d (u.1 : Trunc K d)).coeff 1=c then (1:ℝ) else 0 := by
    unfold unitTest; dsimp only
    split_ifs <;> simp
  simp_rw [h]
  simp only [Finset.sum_boole]
  exact_mod_cast exact_flag_count K d c

/-- Normalized as in the proof: f remains unscaled, so the *squared* error after
    restricting to the first coefficient and two frequency layers saves q^3. -/
theorem squared_three_q_gain
    (G : Type*) [CommGroup G] [Fintype G] (d : ℕ)
    (w : ℕ → K) (ψ : AddChar K ℂ) (c : K) (v : G → ℂ) (hv : ∀x, ‖v x‖=1)
    (a : G × principalUnits K d → ℂ) (E : ℝ) (hE : 0≤E)
    (ha : ∀ χ : (G × principalUnits K d) →* ℂˣ, χ≠1 → ‖rayMoment a χ‖≤E) :
    let f := fun x : G × principalUnits K d => v x.1 * unitTest K d w ψ c x.2
    (Fintype.card K : ℝ)^3 * ‖centered a f‖^2 ≤ E^2 * Fintype.card (G × principalUnits K d) := by
  classical
  dsimp only
  let f := fun x : G × principalUnits K d => v x.1 * unitTest K d w ψ c x.2
  have hm : (∑ x, ‖f x‖^2) * (Fintype.card K : ℝ) = (Fintype.card (G × principalUnits K d) : ℝ) := by
    simp only [f,Fintype.sum_prod_type,norm_mul,hv,one_mul,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
    rw [mul_assoc, exact_flag_energy]
  have he := square_error_mixed_jet K G d w ψ c v a E hE ha
  simp only [Nat.card_eq_fintype_card] at he
  change (Fintype.card K : ℝ)^2 * ‖centered a f‖^2 ≤ E^2 * ∑ x, ‖f x‖^2 at he
  change (Fintype.card K : ℝ)^3 * ‖centered a f‖^2 ≤ _
  calc
    _ = ((Fintype.card K : ℝ)^2*‖centered a f‖^2)*(Fintype.card K : ℝ) := by ring
    _ ≤ (E^2 * ∑ x, ‖f x‖^2)*(Fintype.card K : ℝ) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [mul_assoc, hm]

end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open scoped BigOperators
variable (K : Type*) [Field K]

/-- The additive kernel is nilpotent of index at most the truncation exponent. -/
theorem zero_constant_nilpotent (d : ℕ) (r : Trunc K d) (hr : evZero K d r = 0) :
    IsNilpotent r := by
  have hc : (polyRep K d r).coeff 0=0 := (val_evZero K d r).symm.trans hr
  have hx := pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr hc) (d+4)
  use d+4
  calc
    r^(d+4) = classOf K d ((polyRep K d r)^(d+4)) := by rw [map_pow,class_polyRep]
    _ = 0 := AdjoinRoot.mk_eq_zero.mpr hx

noncomputable def unitOfZero (d : ℕ) (r : (evZero K d).toAddMonoidHom.ker) :
    principalUnits K d :=
  let h := (zero_constant_nilpotent K d r.1 r.2).isUnit_one_add
  ⟨h.unit, by
    change Units.map (evZero K d).toMonoidHom h.unit = 1
    apply Units.ext
    change evZero K d (h.unit : Trunc K d) = 1
    rw [h.unit_spec,map_add,map_one,show evZero K d r.1=0 from r.2,add_zero]⟩

theorem unitOfZero_val (d : ℕ) (r : (evZero K d).toAddMonoidHom.ker) :
    ((unitOfZero K d r).1 : Trunc K d) = 1+r.1 :=
  (zero_constant_nilpotent K d r.1 r.2).isUnit_one_add.unit_spec

/-- On underlying sets, u ↦ u−1 identifies true principal units with the additive kernel. -/
noncomputable def principalMinusOne (d : ℕ) :
    principalUnits K d ≃ (evZero K d).toAddMonoidHom.ker where
  toFun u := ⟨(u.1 : Trunc K d)-1,by
    change evZero K d ((u.1 : Trunc K d)-1)=0
    rw [map_sub,map_one,show evZero K d (u.1 : Trunc K d)=1 from congrArg Units.val u.2,sub_self]⟩
  invFun := unitOfZero K d
  left_inv u := by
    apply Subtype.ext
    apply Units.ext
    rw [unitOfZero_val]
    change 1+((u.1 : Trunc K d)-1) = _
    abel
  right_inv r := by
    apply Subtype.ext
    change ((unitOfZero K d r).1 : Trunc K d)-1 = _
    rw [unitOfZero_val]
    abel

theorem card_residue_eq (P : K[X]) (hP : P.Monic) :
    Nat.card (AdjoinRoot P) = (Nat.card K)^P.natDegree := by
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux' hP).equivFun.toEquiv]
  simp [Nat.card_fun]

theorem card_principal_units (d : ℕ) [Finite K] :
    Nat.card (principalUnits K d) = (Nat.card K)^(d+3) := by
  have hs : Function.Surjective (evZero K d).toAddMonoidHom := fun x =>
    ⟨classOf K d (C x),by change evZero K d (classOf K d (C x))=x; simp [evZero_mk]⟩
  have he := AddSubgroup.card_ker_mul_card_of_surjective
    (f := (evZero K d).toAddMonoidHom) hs
  rw [← Nat.card_congr (principalMinusOne K d)] at he
  change _ = Nat.card (AdjoinRoot ((X:K[X])^(d+4))) at he
  rw [card_residue_eq K _ (monic_X_pow _),natDegree_X_pow] at he
  have hpos : 0<Nat.card K := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  simpa only [show d+4=d+3+1 by omega,pow_succ] using he

theorem card_mixed_principal (P : K[X]) (hP : P.Monic) (d : ℕ) [Finite K] :
    Nat.card ((AdjoinRoot P)ˣ × principalUnits K d) ≤ (Nat.card K)^(P.natDegree+d+3) := by
  classical
  have : Finite (AdjoinRoot P) :=
    Finite.of_equiv (Fin P.natDegree → K) (AdjoinRoot.powerBasisAux' hP).equivFun.toEquiv.symm
  have hu := Nat.card_le_card_of_injective (fun x : (AdjoinRoot P)ˣ => (x:AdjoinRoot P))
    Units.val_injective
  rw [card_residue_eq K P hP] at hu
  rw [Nat.card_prod,card_principal_units]
  simpa only [Nat.add_assoc,pow_add] using Nat.mul_le_mul_right ((Nat.card K)^(d+3)) hu

end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open scoped BigOperators
variable (K : Type*) [Field K]

abbrev TruncAt (ℓ : ℕ) := AdjoinRoot ((X : K[X])^(ℓ+1))
noncomputable def classAt (ℓ : ℕ) : K[X] →+* TruncAt K ℓ := AdjoinRoot.mk _
noncomputable def repAt (ℓ : ℕ) (x : TruncAt K ℓ) : K[X] :=
  AdjoinRoot.modByMonicHom (monic_X_pow _) x
theorem class_repAt (ℓ : ℕ) (x : TruncAt K ℓ) : classAt K ℓ (repAt K ℓ x)=x :=
  AdjoinRoot.mk_leftInverse (monic_X_pow _) _
theorem coeff_classAt (ℓ i : ℕ) (hi : i≤ℓ) (p : K[X]) :
    (repAt K ℓ (classAt K ℓ p)).coeff i = p.coeff i := by
  have hd := AdjoinRoot.mk_eq_mk.mp (class_repAt K ℓ (classAt K ℓ p))
  simpa only [coeff_sub,sub_eq_zero] using Polynomial.X_pow_dvd_iff.mp hd i (by omega)
noncomputable def evalAtZero (ℓ : ℕ) : TruncAt K ℓ →+* K :=
  AdjoinRoot.lift (RingHom.id K) 0 (by simp)
theorem evalAtZero_mk (ℓ : ℕ) (p : K[X]) : evalAtZero K ℓ (classAt K ℓ p)=p.coeff 0 := by
  simp [evalAtZero,classAt]
noncomputable def unitsAt (ℓ : ℕ) : Subgroup (TruncAt K ℓ)ˣ :=
  (Units.map (evalAtZero K ℓ).toMonoidHom).ker
noncomputable instance finiteTruncAt (ℓ : ℕ) [Finite K] : Finite (TruncAt K ℓ) :=
  Finite.of_equiv _ (AdjoinRoot.powerBasisAux' (monic_X_pow (R:=K) (ℓ+1))).equivFun.symm.toEquiv
noncomputable instance fintypeUnitsAt (ℓ : ℕ) [Finite K] : Fintype (unitsAt K ℓ) := Fintype.ofFinite _

theorem rep_constAt (ℓ : ℕ) (x : unitsAt K ℓ) : (repAt K ℓ (x.1:TruncAt K ℓ)).coeff 0=1 := by
  rw [← evalAtZero_mk,class_repAt]
  exact congrArg Units.val x.2

/-- This includes the length-one jet and uses no characteristic restriction. -/
noncomputable def lastJetPoly (ℓ : ℕ) (v : K) : K[X] := 1 + C v * X^ℓ
theorem mul_lastJet_coeff (ℓ i : ℕ) (v : K) (p : K[X]) :
    (p * lastJetPoly K ℓ v).coeff i = p.coeff i +
      (if ℓ ≤ i then p.coeff (i-ℓ)*v else 0) := by
  simp only [lastJetPoly,mul_add,mul_one,←mul_assoc,coeff_add,coeff_mul_X_pow',coeff_mul_C]

theorem lastJet_low (ℓ i : ℕ) (h : i<ℓ) (v : K) :
    (lastJetPoly K ℓ v).coeff i=(1:K[X]).coeff i := by
  simpa [not_le.mpr h] using mul_lastJet_coeff K ℓ i v (1:K[X])
theorem lastJet_last (ℓ : ℕ) (h : 0<ℓ) (v : K) : (lastJetPoly K ℓ v).coeff ℓ=v := by
  simpa [Polynomial.coeff_one,h.ne'] using mul_lastJet_coeff K ℓ ℓ v (1:K[X])

noncomputable def lastRaw (ℓ : ℕ) (hℓ : 0<ℓ) : Multiplicative K →* TruncAt K ℓ where
  toFun v := classAt K ℓ (lastJetPoly K ℓ v.toAdd)
  map_one' := by simp [lastJetPoly]
  map_mul' v w := by
    rw [← map_mul (classAt K ℓ)]
    apply AdjoinRoot.mk_eq_mk.mpr
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi;rw [coeff_sub,sub_eq_zero]
    change (lastJetPoly K ℓ (v.toAdd+w.toAdd)).coeff i = _
    rw [mul_lastJet_coeff]
    rcases lt_or_eq_of_le (show i≤ℓ by omega) with h|rfl
    · simp only [lastJet_low K ℓ i h,not_le.mpr h,ite_false,add_zero]
    · simp [lastJet_last K i hℓ,lastJet_low K i 0 hℓ]

noncomputable def lastGroup (ℓ : ℕ) (hℓ : 0<ℓ) : Multiplicative K →* unitsAt K ℓ :=
  (lastRaw K ℓ hℓ).toHomUnits.codRestrict _ fun x => by
    change Units.map (evalAtZero K ℓ).toMonoidHom ((lastRaw K ℓ hℓ).toHomUnits x) = 1
    apply Units.ext
    change evalAtZero K ℓ (classAt K ℓ (lastJetPoly K ℓ x.toAdd))=1
    rw [evalAtZero_mk,lastJet_low K ℓ 0 hℓ];simp

theorem lastGroup_injective (ℓ : ℕ) (hℓ : 0<ℓ) : Function.Injective (lastGroup K ℓ hℓ) := by
  intro u v h
  have h' : classAt K ℓ (lastJetPoly K ℓ u.toAdd) = classAt K ℓ (lastJetPoly K ℓ v.toAdd) :=
    congrArg (fun z : unitsAt K ℓ => (z.1:TruncAt K ℓ)) h
  have c := congrArg (fun z => (repAt K ℓ z).coeff ℓ) h'
  simp only [coeff_classAt K ℓ ℓ le_rfl,lastJet_last K ℓ hℓ] at c
  exact Multiplicative.toAdd.injective c

noncomputable def phaseAt (ℓ : ℕ) (w : ℕ → K) (p : K[X]) : K :=
  ∑ i ∈ Finset.range (ℓ+1), w i*p.coeff i
theorem phaseAt_class (ℓ : ℕ) (w : ℕ → K) (p : K[X]) :
    phaseAt K ℓ w (repAt K ℓ (classAt K ℓ p))=phaseAt K ℓ w p := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_classAt K ℓ i (by have := Finset.mem_range.mp hi;omega)]

theorem phaseAt_last (ℓ : ℕ) (w : ℕ → K) (p : K[X]) (h0 : p.coeff 0=1) (v : K) :
    phaseAt K ℓ w (p * lastJetPoly K ℓ v)=phaseAt K ℓ w p+w ℓ*v := by
  unfold phaseAt
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  have hl : (∑ i ∈ Finset.range ℓ, w i*(p*lastJetPoly K ℓ v).coeff i)=
      ∑i∈Finset.range ℓ,w i*p.coeff i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [mul_lastJet_coeff,not_le.mpr (Finset.mem_range.mp hi)]
  rw [hl,mul_lastJet_coeff]
  simp [h0];ring

end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open scoped BigOperators

variable (K : Type*) [Field K]

theorem residue_isUnit (p g : K[X]) (hc : IsCoprime p g) :
    IsUnit (AdjoinRoot.mk g p) := by
  obtain ⟨a,b,hab⟩ := hc
  have h := congrArg (AdjoinRoot.mk g) hab
  have hz : AdjoinRoot.mk g g=0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  have h' : AdjoinRoot.mk g a * AdjoinRoot.mk g p=1 := by
    simpa only [map_add,map_mul,map_one,hz,mul_zero,add_zero] using h
  exact IsUnit.of_mul_eq_one_right _ h'

noncomputable def residueUnit (p g : K[X]) (hc : IsCoprime p g) : (AdjoinRoot g)ˣ :=
  (residue_isUnit K p g hc).unit

theorem residueUnit_val (p g : K[X]) (hc : IsCoprime p g) :
    (residueUnit K p g hc : AdjoinRoot g)=AdjoinRoot.mk g p :=
  (residue_isUnit K p g hc).unit_spec

noncomputable def reversePrincipal (d : ℕ) (p : K[X]) (hm : p.Monic) : principalUnits K d :=
  unitOfZero K d ⟨classOf K d p.reverse-1,by
    change evZero K d (classOf K d p.reverse-1)=0
    rw [map_sub,map_one,evZero_mk,coeff_zero_reverse,hm,sub_self]⟩

theorem reversePrincipal_val (d : ℕ) (p : K[X]) (hm : p.Monic) :
    ((reversePrincipal K d p hm).1 : Trunc K d)=classOf K d p.reverse := by
  unfold reversePrincipal
  rw [unitOfZero_val]
  dsimp only
  abel

theorem firstJet_reversePrincipal (d : ℕ) (p : K[X]) (hm : p.Monic) :
    firstJet K d (reversePrincipal K d p hm) = Multiplicative.ofAdd p.nextCoeff := by
  change (polyRep K d ((reversePrincipal K d p hm).1 : Trunc K d)).coeff 1=p.nextCoeff
  rw [reversePrincipal_val,coeff_classOf K d 1 (by omega),coeff_one_reverse]

theorem unitTest_reversePrincipal [DecidableEq K] (d : ℕ)
    (w : ℕ → K) (ψ : AddChar K ℂ) (c : K) (p : K[X]) (hm : p.Monic) :
    unitTest K d w ψ c (reversePrincipal K d p hm) =
      if p.nextCoeff=c then ψ (linearPhase w d p.reverse) else 0 := by
  rw [unitTest_of_class K d w ψ c _ p.reverse (reversePrincipal_val K d p hm).symm,
    coeff_one_reverse]

abbrev GoodPolynomial (g : K[X]) := {p : K[X] // p.Monic ∧ IsCoprime p g}

/-- The true finite residue and the true reciprocal truncation, for any monic p coprime to g. -/
noncomputable def polynomialRay (d : ℕ) (g : K[X]) (p : GoodPolynomial K g) :
    (AdjoinRoot g)ˣ × principalUnits K d :=
  (residueUnit K p.1 g p.2.2,reversePrincipal K d p.1 p.2.1)

theorem pushforward_testing {I H : Type*} [Fintype H] [DecidableEq H]
    (s : Finset I) (ρ : I → H) (α : I → ℂ) (f : H → ℂ) :
    (∑ h : H, (∑ i ∈ s, if ρ i=h then α i else 0)*f h) = ∑ i ∈ s, α i*f (ρ i) := by
  classical
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Apply the three-q estimate directly to the weighted sum over *actual input polynomials*.
    No finite-field prime count or L-bound is assumed here except the explicitly displayed
    mixed nonprincipal character estimates on these same polynomials. -/
theorem polynomial_square_three_gain [Fintype K] [DecidableEq K]
    (g : K[X]) [Fintype (AdjoinRoot g)ˣ] (d : ℕ)
    (s : Finset (GoodPolynomial K g)) (α : GoodPolynomial K g → ℂ)
    (w : ℕ → K) (ψ : AddChar K ℂ) (c : K)
    (v : (AdjoinRoot g)ˣ → ℂ) (hv : ∀x, ‖v x‖=1) (E : ℝ) (hE : 0≤E)
    (hχ : ∀ χ : ((AdjoinRoot g)ˣ × principalUnits K d) →* ℂˣ, χ≠1 →
      ‖∑ p ∈ s, α p * (χ (polynomialRay K d g p) : ℂ)‖ ≤ E) :
    let f := fun h : (AdjoinRoot g)ˣ × principalUnits K d => v h.1 * unitTest K d w ψ c h.2
    (Fintype.card K : ℝ)^3 *
     ‖(∑ p ∈ s, α p * (v (residueUnit K p.1 g p.2.2) *
        (if p.1.nextCoeff=c then ψ (linearPhase w d p.1.reverse) else 0))) -
       (∑ p ∈ s, α p) * (∑ h, f h) / (Fintype.card ((AdjoinRoot g)ˣ × principalUnits K d) : ℂ)‖^2
       ≤ E^2 * Fintype.card ((AdjoinRoot g)ˣ × principalUnits K d) := by
  classical
  dsimp only
  let H := (AdjoinRoot g)ˣ × principalUnits K d
  let ρ := polynomialRay K d g
  let a : H → ℂ := fun h => ∑ p ∈ s, if ρ p=h then α p else 0
  let f := fun h : H => v h.1 * unitTest K d w ψ c h.2
  have hm (χ : H →* ℂˣ) (hχ' : χ≠1) : ‖rayMoment a χ‖≤E := by
    unfold rayMoment
    change ‖(∑ h, (∑ p ∈ s, if ρ p=h then α p else 0)*(χ h:ℂ))‖≤E
    rw [pushforward_testing]
    exact hχ χ hχ'
  have ha := pushforward_testing s ρ α (fun _ => (1:ℂ))
  simp only [mul_one] at ha
  have hf (p : GoodPolynomial K g) : f (ρ p) = v (residueUnit K p.1 g p.2.2) *
      if p.1.nextCoeff=c then ψ (linearPhase w d p.1.reverse) else 0 := by
    change v _ * unitTest K d w ψ c (reversePrincipal K d p.1 p.2.1)=_
    rw [unitTest_reversePrincipal];rfl
  have pt := pushforward_testing s ρ α f
  simp_rw [hf] at pt
  have h := squared_three_q_gain K (AdjoinRoot g)ˣ d w ψ c v hv a E hE hm
  change (Fintype.card K : ℝ)^3*‖centered a f‖^2≤_ at h
  unfold centered at h
  change (Fintype.card K : ℝ)^3*‖(∑ h, (∑ p ∈ s, if ρ p=h then α p else 0)*f h) -
     (∑ h, ∑ p ∈ s, if ρ p=h then α p else 0)*(∑ h, f h)/_‖^2≤_ at h
  rw [pt,ha] at h
  exact h

end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open scoped BigOperators Classical
variable (K : Type*) [Field K]

noncomputable def allowedFlag (c : Option K) (p : K[X]) : Prop :=
  ∀x, c=some x → p.coeff 1=x

noncomputable def anyTest (ℓ : ℕ) (w : ℕ → K) (ψ : AddChar K ℂ) (c : Option K)
    (x : unitsAt K ℓ) : ℂ :=
  let p := repAt K ℓ (x.1:TruncAt K ℓ)
  if allowedFlag K c p then ψ (phaseAt K ℓ w p) else 0

theorem anyTest_of_class (ℓ : ℕ) (hℓ : 0<ℓ) (w : ℕ → K) (ψ : AddChar K ℂ) (c : Option K)
    (x : unitsAt K ℓ) (p : K[X]) (hp : classAt K ℓ p=(x.1:TruncAt K ℓ)) :
    anyTest K ℓ w ψ c x = (if allowedFlag K c p then ψ (phaseAt K ℓ w p) else 0) := by
  simp only [anyTest,← hp,allowedFlag,coeff_classAt K ℓ 1 (by omega),phaseAt_class]
  split_ifs with h
  · exact (ite_eq_left h).symm
  · exact (ite_eq_right h).symm

noncomputable def twistAt (ℓ : ℕ) (w : ℕ → K) (ψ : AddChar K ℂ) : Multiplicative K →* ℂˣ :=
  ({toFun := fun t => ψ (w ℓ*t.toAdd)
    map_one' := by simp
    map_mul' a b := by change ψ (w ℓ*(a.toAdd+b.toAdd)) = _;rw [mul_add,ψ.map_add_eq_mul]} :
      Multiplicative K →* ℂ).toHomUnits

theorem anyTest_translate (ℓ : ℕ) (hℓ : 0<ℓ) (w : ℕ → K) (ψ : AddChar K ℂ) (c : Option K)
    (hc : c=none ∨ 1<ℓ) (x : unitsAt K ℓ) (t : Multiplicative K) :
    anyTest K ℓ w ψ c (x*lastGroup K ℓ hℓ t) = anyTest K ℓ w ψ c x * (↑(twistAt K ℓ w ψ t):ℂ) := by
  let p := repAt K ℓ (x.1:TruncAt K ℓ)
  have hp : classAt K ℓ p=(x.1:TruncAt K ℓ) := class_repAt K ℓ _
  have hq : classAt K ℓ (p*lastJetPoly K ℓ t.toAdd) = ((x*lastGroup K ℓ hℓ t).1:TruncAt K ℓ) := by
    rw [map_mul,hp];rfl
  have hg : allowedFlag K c (p*lastJetPoly K ℓ t.toAdd) ↔ allowedFlag K c p := by
    rcases hc with rfl|h
    · simp [allowedFlag]
    · simp only [allowedFlag,mul_lastJet_coeff,not_le.mpr h,ite_false,add_zero]
  rw [anyTest_of_class K ℓ hℓ w ψ c _ _ hq,anyTest_of_class K ℓ hℓ w ψ c _ _ hp]
  simp only [hg]
  by_cases h : allowedFlag K c p
  · simp only [h,ite_true,phaseAt_last K ℓ w p (rep_constAt K ℓ x),ψ.map_add_eq_mul]
    rfl
  · simp [h]

noncomputable def lastMixed (G : Type*) [CommGroup G] (ℓ : ℕ) (hℓ : 0<ℓ) :
    Multiplicative K →* G × unitsAt K ℓ :=
  (1 : Multiplicative K →* G).prod (lastGroup K ℓ hℓ)

theorem one_layer_support (G : Type*) [CommGroup G] [Fintype G] [Finite K]
    (ℓ : ℕ) (hℓ : 0<ℓ) (w : ℕ → K) (ψ : AddChar K ℂ) (c : Option K)
    (hc : c=none ∨ 1<ℓ) (v : G → ℂ) :
    Nat.card {χ : (G × unitsAt K ℓ) →* ℂˣ //
      coefficient (fun h : G × unitsAt K ℓ => v h.1 * anyTest K ℓ w ψ c h.2) χ ≠ 0}
        * Nat.card K ≤ Nat.card (G × unitsAt K ℓ) := by
  classical
  let ρ := lastMixed K G ℓ hℓ
  have hi : Function.Injective ρ := fun _ _ eq => lastGroup_injective K ℓ hℓ (congrArg Prod.snd eq)
  let e := MonoidHom.ofInjective hi
  let θ := (twistAt K ℓ w ψ).comp e.symm.toMonoidHom
  let f := fun h : G × unitsAt K ℓ => v h.1 * anyTest K ℓ w ψ c h.2
  have hcov (x : G × unitsAt K ℓ) (h : ρ.range) :
      f (x * (h : G × unitsAt K ℓ)) = f x * (↑(θ h) : ℂ) := by
    let a := e.symm h
    have hh : ρ a = h.1 := MonoidHom.apply_ofInjective_symm hi h
    rw [← hh]
    change v (x.1 * 1) * anyTest K ℓ w ψ c (x.2 * lastGroup K ℓ hℓ a) =
      (v x.1 * anyTest K ℓ w ψ c x.2) * (↑(twistAt K ℓ w ψ a) : ℂ)
    rw [mul_one,anyTest_translate K ℓ hℓ w ψ c hc];ring
  have hs := card_support_le_quotient ρ.range f θ hcov
  have hr : Nat.card ρ.range=Nat.card K := by
    change Nat.card (Set.range ρ)=_
    rw [Nat.card_range_of_injective hi]
    rfl
  rw [← hr,ρ.range.card_eq_card_quotient_mul_card_subgroup]
  exact Nat.mul_le_mul_right _ hs

end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open FqMonicThree.TracePolynomial
open scoped BigOperators Classical

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- No arbitrary weighting or arbitrary index set: every coprime monic degree-n
polynomial is included, whether its von Mangoldt weight is zero or not. -/
noncomputable def goodDegree (g : K[X]) (n : ℕ) : Finset (GoodPolynomial K g) :=
  (monicDegreePolys K n).subtype (fun p => p.Monic ∧ IsCoprime p g)

theorem mem_goodDegree_iff (g : K[X]) (n : ℕ) (p : GoodPolynomial K g) :
    p ∈ goodDegree K g n ↔ p.1.natDegree=n := by
  simp only [goodDegree,Finset.mem_subtype,mem_monicDegreePolys_iff,p.property.1,true_and]

noncomputable def lambdaCharacter (g : K[X]) (d n : ℕ)
    (χ : ((AdjoinRoot g)ˣ × principalUnits K d) →* ℂˣ) : ℂ :=
  ∑ p ∈ goodDegree K g n, (polyMangoldt K p.1 : ℂ) * (χ (polynomialRay K d g p):ℂ)

noncomputable def flagLambdaDiff (g : K[X]) [Fintype (AdjoinRoot g)ˣ] (d n : ℕ)
    (w : ℕ → K) (ψ : AddChar K ℂ) (c : K) (v : (AdjoinRoot g)ˣ → ℂ) : ℂ :=
  (∑ p ∈ goodDegree K g n, (polyMangoldt K p.1 : ℂ) * (v (residueUnit K p.1 g p.2.2) *
      (if p.1.nextCoeff=c then ψ (linearPhase w d p.1.reverse) else 0))) -
   (∑ p ∈ goodDegree K g n, (polyMangoldt K p.1 : ℂ)) *
      (∑ h : (AdjoinRoot g)ˣ × principalUnits K d,
        v h.1 * unitTest K d w ψ c h.2) / (Fintype.card ((AdjoinRoot g)ˣ × principalUnits K d) : ℂ)

/-- The RH-to-Fourier implication with the true Λ, the true degree, the true finite ray,
true principal jets, explicit finite residue modulus, and exact power exponent. -/
theorem lambda_flag_budget
    (g : K[X]) (hg : g.Monic) [Fintype (AdjoinRoot g)ˣ] (d n : ℕ)
    (w : ℕ → K) (ψ : AddChar K ℂ) (c : K) (v : (AdjoinRoot g)ˣ → ℂ) (hv : ∀x, ‖v x‖=1)
    (hχ : ∀ χ : ((AdjoinRoot g)ˣ × principalUnits K d) →* ℂˣ, χ≠1 →
      ‖lambdaCharacter K g d n χ‖ ≤
        ((g.natDegree+d+2 : ℕ):ℝ) * Real.sqrt ((Fintype.card K:ℝ)^n)) :
    ‖flagLambdaDiff K g d n w ψ c v‖^2 ≤
      (((g.natDegree+d+2 : ℕ):ℝ))^2 * (Fintype.card K : ℝ)^(n+g.natDegree+d) := by
  classical
  let q : ℝ := Fintype.card K
  let B : ℝ := (g.natDegree+d+2 : ℕ)
  let E := B * Real.sqrt (q^n)
  have hq : 0<q := by dsimp [q];exact_mod_cast Fintype.card_pos
  have hE : 0≤E := by dsimp [E,B];positivity
  have raw := polynomial_square_three_gain K g d (goodDegree K g n)
    (fun p => (polyMangoldt K p.1 : ℂ)) w ψ c v hv E hE hχ
  change q^3*‖flagLambdaDiff K g d n w ψ c v‖^2 ≤ E^2 *
     (Fintype.card ((AdjoinRoot g)ˣ × principalUnits K d) : ℝ) at raw
  have hcard : (Fintype.card ((AdjoinRoot g)ˣ × principalUnits K d) : ℝ) ≤ q^(g.natDegree+d+3) := by
    have h := card_mixed_principal K g hg d
    simpa only [q, Nat.card_eq_fintype_card,Nat.cast_pow] using (Nat.cast_le (α:=ℝ)).mpr h
  have esq : E^2 = B^2*q^n := by dsimp only [E];rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h := raw.trans (mul_le_mul_of_nonneg_left hcard (sq_nonneg E))
  rw [esq] at h
  change ‖flagLambdaDiff K g d n w ψ c v‖^2 ≤ B^2*q^(n+g.natDegree+d)
  apply (mul_le_mul_iff_right₀ (pow_pos hq 3)).mp
  calc
    _ = q^3 * ‖flagLambdaDiff K g d n w ψ c v‖^2 := by ring
    _ ≤ (B^2*q^n)*q^(g.natDegree+d+3) := h
    _ = _ := by simp only [pow_add];ring

end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open scoped BigOperators Classical
variable (K : Type*) [Field K]

theorem evalAtZero_coeff (ℓ : ℕ) (x : TruncAt K ℓ) :
    evalAtZero K ℓ x = (repAt K ℓ x).coeff 0 := by
  rw [←evalAtZero_mk,class_repAt]

/-- The additive kernel is nilpotent of index at most the truncation exponent. -/
theorem zeroAt_nilpotent (d : ℕ) (r : TruncAt K d) (hr : evalAtZero K d r = 0) :
    IsNilpotent r := by
  have hc : (repAt K d r).coeff 0=0 := (evalAtZero_coeff K d r).symm.trans hr
  have hx := pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr hc) (d+1)
  use d+1
  calc
    r^(d+1) = classAt K d ((repAt K d r)^(d+1)) := by rw [map_pow,class_repAt]
    _ = 0 := AdjoinRoot.mk_eq_zero.mpr hx

noncomputable def zeroUnitAt (d : ℕ) (r : (evalAtZero K d).toAddMonoidHom.ker) :
    unitsAt K d :=
  let h := (zeroAt_nilpotent K d r.1 r.2).isUnit_one_add
  ⟨h.unit, by
    change Units.map (evalAtZero K d).toMonoidHom h.unit = 1
    apply Units.ext
    change evalAtZero K d (h.unit : TruncAt K d) = 1
    rw [h.unit_spec,map_add,map_one,show evalAtZero K d r.1=0 from r.2,add_zero]⟩

theorem zeroUnitAt_val (d : ℕ) (r : (evalAtZero K d).toAddMonoidHom.ker) :
    ((zeroUnitAt K d r).1 : TruncAt K d) = 1+r.1 :=
  (zeroAt_nilpotent K d r.1 r.2).isUnit_one_add.unit_spec

/-- On underlying sets, u ↦ u−1 identifies true principal units with the additive kernel. -/
noncomputable def minusOneAt (d : ℕ) :
    unitsAt K d ≃ (evalAtZero K d).toAddMonoidHom.ker where
  toFun u := ⟨(u.1 : TruncAt K d)-1,by
    change evalAtZero K d ((u.1 : TruncAt K d)-1)=0
    rw [map_sub,map_one,show evalAtZero K d (u.1 : TruncAt K d)=1 from congrArg Units.val u.2,sub_self]⟩
  invFun := zeroUnitAt K d
  left_inv u := by
    apply Subtype.ext
    apply Units.ext
    rw [zeroUnitAt_val]
    change 1+((u.1 : TruncAt K d)-1) = _
    abel
  right_inv r := by
    apply Subtype.ext
    change ((zeroUnitAt K d r).1 : TruncAt K d)-1 = _
    rw [zeroUnitAt_val]
    abel

theorem cardinalAt (d : ℕ) [Finite K] :
    Nat.card (unitsAt K d) = (Nat.card K)^(d) := by
  have hs : Function.Surjective (evalAtZero K d).toAddMonoidHom := fun x =>
    ⟨classAt K d (C x),by change evalAtZero K d (classAt K d (C x))=x; simp [evalAtZero_mk]⟩
  have he := AddSubgroup.card_ker_mul_card_of_surjective
    (f := (evalAtZero K d).toAddMonoidHom) hs
  rw [← Nat.card_congr (minusOneAt K d)] at he
  change _ = Nat.card (AdjoinRoot ((X:K[X])^(d+1))) at he
  rw [card_residue_eq K _ (monic_X_pow _),natDegree_X_pow] at he
  have hpos : 0<Nat.card K := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  simpa only [pow_succ] using he


/-- First nonconstant coefficient: a homomorphism into the additive group of the field. -/
noncomputable def positiveFirst (d : ℕ) : unitsAt K (d+1) →* Multiplicative K where
  toFun x := Multiplicative.ofAdd ((repAt K (d+1) (x.1 : TruncAt K (d+1))).coeff 1)
  map_one' := by
    change (repAt K (d+1) 1).coeff 1 = 0
    rw [← map_one (classAt K (d+1)), coeff_classAt K (d+1) 1 (by omega)]
    simp [Polynomial.coeff_one]
  map_mul' u v := by
    let p := repAt K (d+1) (u.1 : TruncAt K (d+1))
    let r := repAt K (d+1) (v.1 : TruncAt K (d+1))
    have hpr : classAt K (d+1) (p*r) = ((u*v).1 : TruncAt K (d+1)) := by
      rw [map_mul,class_repAt,class_repAt];rfl
    change (repAt K (d+1) ((u*v).1 : TruncAt K (d+1))).coeff 1 = p.coeff 1+r.coeff 1
    rw [← hpr,coeff_classAt K (d+1) 1 (by omega), Polynomial.mul_coeff_one]
    have hp : p.coeff 0=1 := rep_constAt K (d+1) u
    have hr : r.coeff 0=1 := rep_constAt K (d+1) v
    rw [hp,hr];ring

theorem positiveFirst_surjective (d : ℕ) : Function.Surjective (positiveFirst K d) := by
  intro t
  let p : K[X] := 1 + C t.toAdd * X
  have hz : IsNilpotent (classAt K (d+1) (C t.toAdd * X)) := by
    use d+2
    rw [← map_pow, mul_pow]
    apply AdjoinRoot.mk_eq_zero.mpr
    exact dvd_mul_left _ _
  have hu : IsUnit (classAt K (d+1) p) := by
    change IsUnit (classAt K (d+1) (1+C t.toAdd*X))
    rw [map_add,map_one]
    exact hz.isUnit_one_add
  let u := hu.unit
  have heu : (u : TruncAt K (d+1))= classAt K (d+1) p := hu.unit_spec
  have hm : u ∈ unitsAt K (d+1) := by
    change Units.map (evalAtZero K (d+1)).toMonoidHom u = 1
    apply Units.ext
    change evalAtZero K (d+1) (u : TruncAt K (d+1)) = 1
    rw [heu,evalAtZero_mk]
    simp [p]
  refine ⟨⟨u,hm⟩,?_⟩
  change (repAt K (d+1) (u : TruncAt K (d+1))).coeff 1 = t.toAdd
  rw [heu,coeff_classAt K (d+1) 1 (by omega)]
  simp [p,Polynomial.coeff_one]

variable [Fintype K] [DecidableEq K]

theorem countPositiveFirst (d : ℕ) (c : K) :
    (Finset.univ.filter fun u : unitsAt K (d+1) =>
      (repAt K (d+1) (u.1 : TruncAt K (d+1))).coeff 1=c).card * Fintype.card K =
      Fintype.card (unitsAt K (d+1)) := by
  classical
  let φ := positiveFirst K d
  let T := Finset.univ.filter fun u : unitsAt K (d+1) => φ u = Multiplicative.ofAdd c
  have hs (t : Multiplicative K) :
      Fintype.card {u : unitsAt K (d+1) // φ u=t} = T.card := by
    rw [Fintype.card_subtype]
    exact MonoidHom.card_fiber_eq_of_mem_range φ (positiveFirst_surjective K d t)
      (positiveFirst_surjective K d (Multiplicative.ofAdd c))
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv φ)
  rw [Fintype.card_sigma] at he
  simp_rw [hs] at he
  change T.card * Fintype.card K = _
  simpa [mul_comm] using he


theorem single_flag_energy (e : ℕ) (w : ℕ→K) (ψ : AddChar K ℂ) (c : K) :
    (∑u:unitsAt K (e+1), ‖anyTest K (e+1) w ψ (some c) u‖^2)*(Fintype.card K:ℝ) =
      Fintype.card (unitsAt K (e+1)) := by
  classical
  have h (u : unitsAt K (e+1)) : ‖anyTest K (e+1) w ψ (some c) u‖^2 =
      if (repAt K (e+1) (u.1 : TruncAt K (e+1))).coeff 1=c then (1:ℝ) else 0 := by
    unfold anyTest
    dsimp only
    simp only [allowedFlag,Option.some.injEq,forall_eq']
    split_ifs <;> simp
  simp_rw [h]
  simp only [Finset.sum_boole]
  exact_mod_cast countPositiveFirst K e c

omit [DecidableEq K] in
theorem single_full_energy (ℓ : ℕ) (w : ℕ→K) (ψ : AddChar K ℂ) :
    (∑u:unitsAt K ℓ, ‖anyTest K ℓ w ψ none u‖^2) = Fintype.card (unitsAt K ℓ) := by
  classical
  simp [anyTest,allowedFlag]

end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open FqMonicThree.TracePolynomial
open scoped BigOperators Classical

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- For fixed n, each irreducible divisor of the modulus accounts for at most one power. -/
theorem nonunit_lambda_mass (g : K[X]) (hg : g≠0) (n : ℕ) (hn : 0<n) :
    (∑ f ∈ (monicDegreePolys K n).filter (fun f => ¬ IsCoprime f g),polyMangoldt K f) ≤
       g.natDegree := by
  classical
  let T := (irreducibleBases K n hn).filter (fun p => p ∣ g)
  have hpow (p : K[X]) (hp : p∈irreducibleBases K n hn) :
      (¬IsCoprime (p^(n/p.natDegree)) g) ↔ p∣g := by
    obtain ⟨_,hi,hd⟩ := (mem_irreducibleBases_iff K n hn p).mp hp
    rw [IsCoprime.pow_left_iff (Nat.div_pos (Nat.le_of_dvd hn hd) hi.natDegree_pos),
      hi.coprime_iff_not_dvd,not_not]
  have hr := sum_mangoldt_smul_reindex K n hn (fun p => if ¬ IsCoprime p g then (1:ℕ) else 0)
  simp only [nsmul_eq_mul,Nat.cast_id,mul_ite,mul_one,mul_zero] at hr
  have hsum : (∑ f ∈ (monicDegreePolys K n).filter (fun f => ¬ IsCoprime f g),polyMangoldt K f) =
      ∑ p ∈ T,p.natDegree := by
    dsimp only [T]
    rw [Finset.sum_filter,Finset.sum_filter,hr]
    exact Finset.sum_congr rfl fun p hp => by simp only [hpow p hp]
  have hsub : T.val ≤ UniqueFactorizationMonoid.normalizedFactors g := by
    apply Finset.val_le_iff_val_subset.mpr
    intro p hp
    obtain ⟨hb,hd⟩ := Finset.mem_filter.mp (show p∈T from hp)
    obtain ⟨hm,hi,_⟩ := (mem_irreducibleBases_iff K n hn p).mp hb
    exact (Polynomial.mem_normalizedFactors_iff hg).mpr ⟨hi,hm,hd⟩
  obtain ⟨rest,he⟩ := exists_add_of_le hsub
  rw [hsum,← Polynomial.sum_natDegree_normalizedFactors g,he,Multiset.map_add,Multiset.sum_add]
  exact Nat.le_add_right _ _

/-- Leakage of *any* complex test bounded by one on the excluded polynomials. -/
theorem nonunit_lambda_norm (g : K[X]) (hg : g≠0) (n : ℕ) (hn : 0<n)
    (W : K[X] → ℂ) (hW : ∀ f, ‖W f‖≤1) :
    ‖∑ f ∈ (monicDegreePolys K n).filter (fun f => ¬ IsCoprime f g),
        (polyMangoldt K f : ℂ)*W f‖ ≤ g.natDegree := by
  classical
  calc
    _ ≤ ∑ f ∈ (monicDegreePolys K n).filter (fun f => ¬ IsCoprime f g),
        ‖(polyMangoldt K f : ℂ)*W f‖ := norm_sum_le _ _
    _ ≤ ∑ f ∈ (monicDegreePolys K n).filter (fun f => ¬ IsCoprime f g),(polyMangoldt K f : ℝ) := by
      refine Finset.sum_le_sum fun f _ => ?_
      rw [norm_mul,Complex.norm_natCast]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hW f) (Nat.cast_nonneg (α:=ℝ) _)
    _ ≤ _ := by exact_mod_cast nonunit_lambda_mass K g hg n hn

end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open scoped BigOperators Classical

def flagNumber {K : Type*} : Option K → ℕ
  | none => 0
  | some _ => 1

/-- k=0 is always available. k=1 requires a positive level and a preserved flag, so
for an unflagged phase it includes ℓ=1, and for a flagged phase it includes precisely ℓ≥2. -/
theorem single_spectral_saving (K G : Type*) [Field K] [Fintype K] [DecidableEq K]
    [CommGroup G] [Fintype G] (ℓ k : ℕ) (w : ℕ→K) (ψ : AddChar K ℂ) (c : Option K)
    (hc : c=none ∨ 0<ℓ) (hk : k=0 ∨ k=1 ∧ 0<ℓ ∧ (c=none ∨ 1<ℓ))
    (v : G→ℂ) (hv : ∀x, ‖v x‖=1) (a : G × unitsAt K ℓ→ℂ) (E : ℝ) (hE : 0≤E)
    (ha : ∀ χ : (G × unitsAt K ℓ) →* ℂˣ, χ≠1 → ‖rayMoment a χ‖≤E) :
    let f := fun h : G × unitsAt K ℓ => v h.1 * anyTest K ℓ w ψ c h.2
    (Fintype.card K:ℝ)^(k+flagNumber c) * ‖centered a f‖^2 ≤ E^2 * Fintype.card (G × unitsAt K ℓ) := by
  classical
  dsimp only
  let f := fun h : G × unitsAt K ℓ => v h.1 * anyTest K ℓ w ψ c h.2
  let q : ℝ := Fintype.card K
  let N : ℝ := Fintype.card (G × unitsAt K ℓ)
  let S : ℝ := Nat.card {χ : (G × unitsAt K ℓ) →* ℂˣ // coefficient f χ≠0}
  let T : ℝ := ∑ h, ‖f h‖^2
  have hn : 0<N := by dsimp [N];exact_mod_cast Fintype.card_pos
  have hs : S*q^k≤N := by
    have ht : Nat.card {χ : (G × unitsAt K ℓ) →* ℂˣ // coefficient f χ≠0} * Nat.card K ^k ≤
        Nat.card (G × unitsAt K ℓ) := by
      rcases hk with rfl|⟨rfl,hpos,hflag⟩
      · rw [pow_zero,mul_one]
        calc
          _ ≤ Nat.card ((G × unitsAt K ℓ)→*ℂˣ) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          _ = _ := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ ℂ
      · rw [pow_one]
        exact one_layer_support K G ℓ hpos w ψ c hflag v
    dsimp only [S,q,N]
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using ht)
  have ht : T*q^(flagNumber c)=N := by
    dsimp only [T,f,q,N]
    simp only [Fintype.sum_prod_type,norm_mul,hv,one_mul,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
    cases c with
    | none => simp [flagNumber,single_full_energy]
    | some c =>
      have hp : 0<ℓ := hc.resolve_left (by simp)
      obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [flagNumber,pow_one,mul_assoc,single_flag_energy]
  have he : N*‖centered a f‖^2≤E^2*S*T := centered_sq_le_analytic_energy a f E hE ha
  change q^(k+flagNumber c)*‖centered a f‖^2 ≤ E^2*N
  apply (mul_le_mul_iff_right₀ hn).mp
  calc
    _ = (N*‖centered a f‖^2)*(q^k*q^(flagNumber c)) := by rw [pow_add];ring
    _ ≤ (E^2*S*T)*(q^k*q^(flagNumber c)) :=
      mul_le_mul_of_nonneg_right he (by dsimp [q];positivity)
    _ = E^2*(S*q^k)*(T*q^(flagNumber c)) := by ring
    _ ≤ E^2*N*N := by rw [ht];gcongr
    _ = _ := mul_comm _ _

end FqMonicThree.Jet

end
