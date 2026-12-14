import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.FieldTheory.Fixed
import Mathlib.Analysis.Complex.Polynomial.Basic

section
section
open MvPolynomial

private abbrev GI (k : Type*) [Field k] := MvPolynomial (Fin 2) k

-- Chain rule as in PlaneCoordinate.derivative_bind.
private theorem gi_chain {k : Type*} [Field k] (F : Fin 2 → GI k) (P : GI k) (i : Fin 2) :
    pderiv i (bind₁ F P) = pderiv i (F 0) * bind₁ F (pderiv 0 P) +
      pderiv i (F 1) * bind₁ F (pderiv 1 P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp => fin_cases j <;> simp [hp] <;> ring

private theorem gi_drop {k : Type*} [Field k] {p : GI k} {i : Fin 2} (hn : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hb (s : Fin 2 →₀ ℕ) (hs : s ∈ (pderiv i p).support) : s.degree < p.totalDegree := by
    rw [mem_support_iff, coeff_pderiv] at hs
    have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hs))
    change (s + Finsupp.single i 1).degree ≤ p.totalDegree at h
    simp only [map_add, Finsupp.degree_single] at h
    omega
  obtain ⟨s, hs⟩ := support_nonempty.mpr hn
  exact (Finset.sup_lt_iff (Nat.zero_lt_of_lt (hb s hs))).mpr hb

private theorem gi_injective {k : Type*} [Field k] [CharZero k] (F : Fin 2 → GI k)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1))) :
    Function.Injective (bind₁ F) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro p h
  induction p using (measure (fun t : GI k => t.totalDegree)).wf.induction with
  | h p ih =>
    have hh (i : Fin 2) := gi_chain F p i
    simp only [h, map_zero] at hh
    have kh (i : Fin 2) : bind₁ F (pderiv i p) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hJ.ne_zero
      fin_cases i
      · change (_ - _) * bind₁ F (pderiv 0 p) = 0
        linear_combination pderiv 0 (F 1) * hh 1 - pderiv 1 (F 1) * hh 0
      · change (_ - _) * bind₁ F (pderiv 1 p) = 0
        linear_combination pderiv 1 (F 0) * hh 0 - pderiv 0 (F 0) * hh 1
    have hz (i : Fin 2) : pderiv i p = 0 := by
      by_contra hn
      exact hn (ih _ (gi_drop hn) (kh i))
    have he : p = C (p.coeff 0) := by
      ext s
      by_cases hs : s = 0
      · simp [hs]
      · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
        change s i ≠ 0 at hi
        have h := coeff_pderiv (i := i) p (s - Finsupp.single i 1)
        rw [hz, Finsupp.sub_add_single_one_cancel hi] at h
        change (0 : k) = _ at h
        have ha : (((s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : k) + 1 ≠ 0 := by
          rw [← Nat.cast_succ]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        simp [coeff_C, (mul_eq_zero.mp h.symm).resolve_right ha, Ne.symm hs]
    have hc := congrArg (bind₁ F) he
    have hzC : C (p.coeff 0) = (0 : GI k) := by simpa [h] using hc.symm
    exact he.trans hzC
end

section
open MvPolynomial Function

private theorem w2NoetherianInj {R : Type*} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hs : Surjective f) : Injective f := by
  let it : ℕ → R →+* R := Nat.rec (RingHom.id R) (fun _ g => f.comp g)
  have his (n : ℕ) : Surjective (it n) := by
    induction n with
    | zero => exact surjective_id
    | succ n h => exact hs.comp h
  let chain : ℕ →o Ideal R := ⟨fun n => RingHom.ker (it n), monotone_nat_of_le_succ (by
    intro n x hx
    change f (it n x) = 0
    rw [show it n x = 0 from hx, map_zero])⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) chain
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, hy⟩ := his n x
  have h1 : y ∈ chain (n+1) := by change f (it n y) = 0; rw [hy]; exact hx
  rw [← hn (n+1) (by omega)] at h1
  change x = 0
  rw [← hy]
  exact h1

private theorem w2GalSurj {k : Type*} [Field k] (F : Fin 2 → MvPolynomial (Fin 2) k)
    (hc : ∀ i, X i ∈ Algebra.adjoin k (Set.range F)) :
    ∃ G : Fin 2 → MvPolynomial (Fin 2) k,
      (fun i => bind₁ F (G i)) = X ∧ (fun i => bind₁ G (F i)) = X := by
  classical
  have hr : (bind₁ F).range = ⊤ := by
    rw [← aeval_eq_bind₁, aeval_range, eq_top_iff, ← adjoin_range_X]
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact hc i
  have hs : Surjective (bind₁ F) := fun x => show x ∈ (bind₁ F).range from (by rw [hr]; trivial)
  have hi := w2NoetherianInj (bind₁ F).toRingHom hs
  choose G hG using fun i : Fin 2 => hs (X i)
  refine ⟨G, funext hG, ?_⟩
  funext i
  apply hi
  change bind₁ F (bind₁ G (F i)) = bind₁ F (X i)
  rw [bind₁_bind₁, funext hG, bind₁_X_left, AlgHom.id_apply, bind₁_X_right]
end

section
open MvPolynomial

private theorem w2GalFiber {k : Type*} [Field k] (P Q : MvPolynomial (Fin 2) k)
    (a b : k) (hJ : IsUnit (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q)) :
    IsRelPrime (P - C a) (Q - C b) := by
  intro h hp hq
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  have eP : P = h * u + C a := sub_eq_iff_eq_add.mp hu
  have eQ : Q = h * v + C b := sub_eq_iff_eq_add.mp hv
  apply isUnit_of_dvd_unit _ hJ
  refine ⟨h * (pderiv 0 u * pderiv 1 v - pderiv 1 u * pderiv 0 v) +
    pderiv 0 h * (u * pderiv 1 v - v * pderiv 1 u) +
    pderiv 1 h * (v * pderiv 0 u - u * pderiv 0 v), ?_⟩
  rw [eP, eQ]
  simp only [map_add, pderiv_mul, pderiv_C, add_zero]
  ring
end

section
open MvPolynomial

private theorem w2_gal_eval_rel {k : Type*} [Field k] [IsAlgClosed k]
    (p : Polynomial k) (hp : p ≠ 0) (f z : MvPolynomial (Fin 2) k)
    (h : ∀ a : k, IsRelPrime (f - C a) z) :
    IsRelPrime (Polynomial.aeval f p) z := by
  classical
  have hu : IsUnit ((algebraMap k (MvPolynomial (Fin 2) k)) p.leadingCoeff) :=
    (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)).map _
  have hprod (s : Multiset k) :
      IsRelPrime ((s.map fun a => f - C a).prod) z := by
    induction s using Multiset.induction_on with
    | empty => simpa using (isRelPrime_one_left (x := z))
    | cons a s ih => simpa using (h a).mul_left ih
  have he := congrArg (Polynomial.aeval f) (IsAlgClosed.splits p).eq_prod_roots
  simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map,
    Function.comp_def, map_sub, Polynomial.aeval_X, algebraMap_eq] at he
  rw [he]
  exact hu.isRelPrime_left.mul_left (hprod _)

private theorem w2_gal_pullback_rel {k : Type*} [Field k] [IsAlgClosed k]
    (F : Fin 2 → MvPolynomial (Fin 2) k) (P Q : MvPolynomial (Fin 2) k)
    (hf : ∀ a b : k, IsRelPrime (F 0 - C a) (F 1 - C b))
    (elim : ∀ i : Fin 2, ∃ p : Polynomial k, p ≠ 0 ∧
        Polynomial.aeval (X i) p ∈ Ideal.span ({P,Q} : Set (MvPolynomial (Fin 2) k))) :
    IsRelPrime (bind₁ F P) (bind₁ F Q) := by
  classical
  obtain ⟨p,hp,hm⟩ := elim 0
  obtain ⟨q,hq,hn⟩ := elim 1
  have hpq := w2_gal_eval_rel p hp (F 0) (Polynomial.aeval (F 1) q)
    (fun a => (w2_gal_eval_rel q hq (F 1) (F 0 - C a) (fun b => (hf a b).symm)).symm)
  intro t ht hs
  have divides (i : Fin 2) (r : Polynomial k) (mem : Polynomial.aeval (X i) r ∈ Ideal.span ({P,Q} : Set (MvPolynomial (Fin 2) k))) :
      t ∣ Polynomial.aeval (F i) r := by
    obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp mem
    have eq := congrArg (bind₁ F) e
    simp only [map_add, map_mul, ← Polynomial.aeval_algHom_apply, bind₁_X_right] at eq
    rw [← eq]
    exact dvd_add (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right hs _)
  exact hpq (divides 0 p hm) (divides 1 q hn)
end

section
open Polynomial IsLocalization
open scoped nonZeroDivisors

private theorem w2ElimPoly {R : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    (P Q : R[X]) (hp : P ≠ 0) (h : IsRelPrime P Q) :
    ∃ (a : R) (A B : R[X]), a ≠ 0 ∧ C a = A * P + B * Q := by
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
    have hc' : IsUnit (C (f c)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (fun hh => nonZeroDivisors.ne_zero hc (hf (by simpa using hh))))
    have hh : (D.primPart.map f) ∣ t := by
      have e : D.map f = C (f c) * t := he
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
  refine ⟨u*v, C v * integerNormalization R⁰ a, C u * integerNormalization R⁰ b,
    mul_ne_zero (nonZeroDivisors.ne_zero hu) (nonZeroDivisors.ne_zero hv), ?_⟩
  apply Polynomial.map_injective f hf
  simp only [Polynomial.map_C, Polynomial.map_add, Polynomial.map_mul]
  change _ = C (f v) * _ * P.map f + C (f u) * _ * Q.map f
  rw [e1, e2, map_mul, map_mul]
  linear_combination -(C (f u) * C (f v)) * hab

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
      have hTC : T.symm (C x) = MvPolynomial.C x := by
        change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X default) (C x) = _
        simp
      have hTX : T.symm Polynomial.X = MvPolynomial.X 0 := by
        change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X default) Polynomial.X = _
        simp
      rw [hTC, hTX, E.commutes]
      rfl
  simpa only [AlgEquiv.symm_apply_apply] using hh (T c)
end

section
open MvPolynomial

private theorem gb_birational {k : Type*} [Field k] (F : Fin 2 → MvPolynomial (Fin 2) k)
    (hinj : Function.Injective (bind₁ F))
    (hrp : ∀ p q, IsRelPrime p q → IsRelPrime (bind₁ F p) (bind₁ F q))
    (htop : IntermediateField.adjoin k (Set.range (fun i : Fin 2 =>
      algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) (F i))) = ⊤)
    (i : Fin 2) : X i ∈ (bind₁ F).range := by
  classical
  let A := MvPolynomial (Fin 2) k
  let L := FractionRing A
  let f := bind₁ F
  let j := algebraMap A L
  have hj : Function.Injective j := IsFractionRing.injective A L
  let g : A →ₐ[k] L := (IsScalarTower.toAlgHom k A L).comp f
  have hg : Function.Injective g := hj.comp hinj
  let t : L →ₐ[k] L := IsFractionRing.liftAlgHom hg
  have tj (p : A) : t (j p) = j (f p) := IsFractionRing.lift_algebraMap hg p
  have hle : IntermediateField.adjoin k (Set.range (fun z => j (F z))) ≤ t.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨z, rfl⟩
    refine ⟨j (X z), ?_⟩
    change t (j (X z)) = j (F z)
    simpa only [f, bind₁_X_right] using tj (X z)
  rw [show IntermediateField.adjoin k (Set.range (fun z => j (F z))) = ⊤ from htop] at hle
  obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.mp (hle (show j (X i) ∈ (⊤ : IntermediateField k L) by trivial))
  let p := IsFractionRing.num A x
  let q : A := IsFractionRing.den A x
  have hr : IsRelPrime p q := IsFractionRing.num_den_reduced A x
  have hm : x * j q = j p := IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl
  have hm' := congrArg t hm
  rw [map_mul, hx, tj, tj, ← map_mul] at hm'
  have hp : X i * f q = f p := hj hm'
  have hunit : IsUnit (f q) := hrp p q hr (show f q ∣ f p from ⟨X i, hp.symm.trans (mul_comm _ _)⟩) dvd_rfl
  obtain ⟨c,hc,he⟩ := isUnit_iff_eq_C_of_isReduced.mp hunit
  use p * C c⁻¹
  change f (p * C c⁻¹) = X i
  rw [map_mul, ← hp, he, mul_assoc]
  have H : f (C c⁻¹) = C c⁻¹ := by simp [f]
  rw [H, ← map_mul, mul_inv_cancel₀ hc.ne_zero, map_one, mul_one]
end

open MvPolynomial

private theorem w2_coprime_stable {k : Type*} [Field k] [IsAlgClosed k]
    (F : Fin 2 → MvPolynomial (Fin 2) k)
    (hJ : IsUnit (pderiv 0 (F 0)*pderiv 1 (F 1) - pderiv 1 (F 0)*pderiv 0 (F 1)))
    (P Q : MvPolynomial (Fin 2) k) (hr : IsRelPrime P Q) :
    IsRelPrime (bind₁ F P) (bind₁ F Q) := by
  by_cases hp : P = 0
  · subst P
    exact ((isRelPrime_zero_left.mp hr).map (bind₁ F)).isRelPrime_right
  apply w2_gal_pullback_rel F P Q (fun a b => w2GalFiber _ _ a b hJ)
  intro i
  obtain ⟨p,A,B,hp0,e⟩ := w2GalElim P Q hp hr i
  exact ⟨p,hp0,Ideal.mem_span_pair.mpr ⟨A,B,e.symm⟩⟩

private theorem w2_birational_keller {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (F : Fin 2 → MvPolynomial (Fin 2) k)
    (hJ : IsUnit (pderiv 0 (F 0)*pderiv 1 (F 1) - pderiv 1 (F 0)*pderiv 0 (F 1)))
    (htop : IntermediateField.adjoin k (Set.range (fun i : Fin 2 =>
      algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) (F i))) = ⊤) :
    ∃ G : Fin 2 → MvPolynomial (Fin 2) k,
      (fun i => bind₁ F (G i)) = X ∧ (fun i => bind₁ G (F i)) = X := by
  apply w2GalSurj
  intro i
  rw [← aeval_range, aeval_eq_bind₁]
  exact gb_birational F (gi_injective F hJ) (w2_coprime_stable F hJ) htop i
end

section
open MvPolynomial

private theorem w2_plane_finite_galois {k : Type*} [Field k]
    (B : IntermediateField k (FractionRing (MvPolynomial (Fin 2) k)))
    [IsGalois B (FractionRing (MvPolynomial (Fin 2) k))] :
    FiniteDimensional B (FractionRing (MvPolynomial (Fin 2) k)) := by
  classical
  let A := MvPolynomial (Fin 2) k
  let L := FractionRing A
  let xs (i : Fin 2) := algebraMap A L (X i)
  let T : IntermediateField B L := IntermediateField.adjoin B (Set.range xs)
  have poly (p : A) : algebraMap A L p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have e : algebraMap A L (C a) = algebraMap B L (algebraMap k B a) := by
        change algebraMap A L (algebraMap k A a) = _
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      rw [e]
      exact T.algebraMap_mem _
    | add p q hp hq => simpa only [map_add] using T.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact T.mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩)
  have ht : T = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A x
    exact T.div_mem (poly a) (poly b)
  have finiteT : FiniteDimensional B T :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  rw [ht] at finiteT
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
end

section
section

section

private theorem gsl_mem_of_iterate_zero {k A : Type*} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] (D : Derivation k A A) (t : A) (ht : D t = 1)
    (S : Subalgebra k A) (htS : t ∈ S) (hker : ∀ a : A, D a = 0 → a ∈ S)
    {n : ℕ} {z : A} (hz : D^[n] z = 0) : z ∈ S := by
  have hsm (r : k) (n : ℕ) (x : A) : D^[n] (r • x) = r • D^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, D.map_smul, ih, Function.iterate_succ_apply]
  have hp (n : ℕ) : D^[n] (t ^ n) = (n.factorial : k) • (1 : A) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, D.leibniz_pow, ht]
      simp only [Nat.add_one_sub_one, smul_eq_mul, mul_one, nsmul_eq_mul]
      rw [show ((n.succ : ℕ) : A) * t^n = ((n.succ : ℕ) : k) • t^n by
        simp [Algebra.smul_def], hsm, ih, smul_smul, Nat.factorial_succ, Nat.cast_mul]
  have hm (c : A) (hc : D c = 0) (n : ℕ) (x : A) :
      D^[n] (c * x) = c * D^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, D.leibniz, hc, smul_zero, add_zero,
        smul_eq_mul, ih, Function.iterate_succ_apply]
  have hs (n : ℕ) (x y : A) : D^[n] (x - y) = D^[n] x - D^[n] y := by
    induction n generalizing x y with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, map_sub, ih,
        Function.iterate_succ_apply, Function.iterate_succ_apply]
  induction n generalizing z with
  | zero =>
    change z = 0 at hz
    exact hz ▸ S.zero_mem
  | succ n ih =>
    let c := D^[n] z
    have hc : D c = 0 := by simpa only [Function.iterate_succ_apply'] using hz
    let y := (n.factorial : k)⁻¹ • (c * t^n)
    have hy : y ∈ S := S.smul_mem (S.mul_mem (hker c hc) (S.pow_mem htS n)) _
    have hfact : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hdy : D^[n] y = c := by
      dsimp only [y]
      rw [hsm, hm c hc, hp]
      rw [mul_smul_comm, smul_smul, inv_mul_cancel₀ hfact, one_smul, mul_one]
    have hzy : D^[n] (z-y) = 0 := by rw [hs, hdy]; exact sub_self _
    simpa only [sub_add_cancel] using S.add_mem (ih hzy) hy
end

private noncomputable def w2_deriv_restrict {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (T : Subalgebra k A) (hT : ∀ x ∈ T, D x ∈ T) :
    Derivation k T T where
  toFun x := ⟨D x, hT _ x.2⟩
  map_add' x y := Subtype.ext (map_add D _ _)
  map_smul' r x := Subtype.ext (D.map_smul r x.val)
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' x y := Subtype.ext (D.leibniz x.val y.val)

private theorem w2_double_slice {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    (R : Subalgebra k A) (D E : Derivation k A A) (hc : Function.Commute D E)
    (s t : A) (hs : s ∈ R) (ht : t ∈ R)
    (hDs : D s = 1) (hDt : D t = 0) (hEt : E t = 1)
    (hker : ∀ x, D x = 0 → E x = 0 → x ∈ R)
    (hD : ∀ x, ∃ n : ℕ, D^[n] x = 0) (hE : ∀ x, ∃ n : ℕ, E^[n] x = 0) :
    ∀ x : A, x ∈ R := by
  let T : Subalgebra k A := {
    __ := D.toLinearMap.ker.toAddSubmonoid
    mul_mem' := by
      intro x y hx hy
      change D x = 0 at hx
      change D y = 0 at hy
      change D (x * y) = 0
      rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
    algebraMap_mem' := fun c => D.map_algebraMap c
  }
  have stable (x : A) (hx : x ∈ T) : E x ∈ T := by
    change D (E x) = 0
    rw [hc.eq, show D x = 0 from hx, map_zero]
  let d := w2_deriv_restrict E T stable
  have hiter (n : ℕ) (x : T) : ((d^[n] x : T) : A) = E^[n] (x : A) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl
  have hT (x : A) (hx : D x = 0) : x ∈ R := by
    let z : T := ⟨x,hx⟩
    let u : T := ⟨t,hDt⟩
    let R' := R.comap T.val
    obtain ⟨n,hn⟩ := hE x
    have hz : d^[n] z = 0 := Subtype.ext ((hiter n z).trans hn)
    exact gsl_mem_of_iterate_zero d u (Subtype.ext hEt) R' ht
      (fun a ha => hker a a.2 (congrArg Subtype.val ha)) hz
  intro x
  obtain ⟨n,hn⟩ := hD x
  exact gsl_mem_of_iterate_zero D s hDs R hs hT hn


end

section

section

open Finset

private theorem w2_ode_coeff_bound (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (d : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (rec : ∀ n : ℕ, (n + 1 : ℝ) * a (n + 1) ≤ c * ∑ j ∈ range (min n d + 1), a (n - j))
    (r : ℝ) (hr : 0 < r) : ∃ K : ℝ, ∀ n, a n * r^n ≤ K := by
  let R := max 1 r
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  let M := c * (d + 1 : ℝ) * R^(d+1)
  obtain ⟨N,hN⟩ := exists_nat_gt M
  let K := ∑ j ∈ range (N+1), a j * r^j
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (pow_nonneg hr.le _))
  refine ⟨K, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n ≤ N
    · exact Finset.single_le_sum (f := fun j => a j * r^j)
        (fun j _ => mul_nonneg (ha j) (pow_nonneg hr.le _)) (Finset.mem_range.mpr (by omega))
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have term (j : ℕ) (hj : j ∈ range (min n d + 1)) :
        a (n-j) * r^(n+1) ≤ K * R^(d+1) := by
      have hle := mem_range.mp hj
      have hdiv : n+1 = (n-j)+(j+1) := by omega
      have hpow : r^(j+1) ≤ R^(d+1) :=
        (pow_le_pow_left₀ hr.le (le_max_right 1 r) _).trans
          (pow_le_pow_right₀ hR (by omega))
      rw [hdiv, pow_add, ← mul_assoc]
      exact mul_le_mul (ih _ (by omega)) hpow (pow_nonneg hr.le _) hK
    have bound := mul_le_mul_of_nonneg_right (rec n) (pow_nonneg hr.le (n+1))
    rw [mul_assoc, mul_assoc, Finset.sum_mul] at bound
    have hsum := Finset.sum_le_sum term
    have hcard : ((range (min n d + 1)).card : ℝ) ≤ (d + 1 : ℝ) := by
      rw [card_range]
      exact_mod_cast (show min n d + 1 ≤ d + 1 by omega)
    have hsum' : (∑ j ∈ range (min n d + 1), a (n-j) * r^(n+1)) ≤
        (d+1 : ℝ) * (K * R^(d+1)) := by
      refine hsum.trans ?_
      simpa only [sum_const, nsmul_eq_mul] using
        (mul_le_mul_of_nonneg_right hcard (mul_nonneg hK (pow_nonneg hR0 _)))
    have hbound := bound.trans (mul_le_mul_of_nonneg_left hsum' hc)
    have hbig : M ≤ (n+1 : ℝ) := hN.le.trans (by exact_mod_cast (show N ≤ n+1 by omega))
    have h := mul_le_mul_of_nonneg_right hbig hK
    apply le_of_mul_le_mul_left (a := (n+1 : ℝ)) _ (by positivity)
    calc
      _ ≤ _ := hbound
      _ = M * K := by dsimp only [M]; ring
      _ ≤ _ := h

open PowerSeries

private theorem w2_ode_entire {ι : Type*} [Fintype ι] (y : ι → PowerSeries ℂ)
    (M : ι → ι → Polynomial ℂ) (ode : ∀ i, derivative (y i) = ∑ j, (M i j : PowerSeries ℂ) * y j)
    (r : ℝ) (hr : 0 < r) : ∃ K : ℝ, ∀ i n, ‖coeff n (y i)‖ * r^n ≤ K := by
  classical
  let d := Finset.univ.sup fun i => Finset.univ.sup fun j => (M i j).natDegree
  have deg (i j) : (M i j).natDegree ≤ d := le_trans
    (Finset.le_sup (f := fun j => (M i j).natDegree) (Finset.mem_univ j))
    (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (M i j).natDegree) (Finset.mem_univ i))
  let a (n : ℕ) := ∑ i, ‖coeff n (y i)‖
  have ha (n) : 0 ≤ a n := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hle (i n) : ‖coeff n (y i)‖ ≤ a n :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  let c := ∑ i, ∑ j, ∑ k ∈ range (d+1), ‖(M i j).coeff k‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have cmax (i j k) (hk : k ≤ d) : ‖(M i j).coeff k‖ ≤ c := by
    calc
      _ ≤ ∑ k ∈ range (d+1), ‖(M i j).coeff k‖ :=
        single_le_sum (fun _ _ => norm_nonneg _) (mem_range.mpr (by omega))
      _ ≤ ∑ j, ∑ k ∈ range (d+1), ‖(M i j).coeff k‖ :=
        single_le_sum (f := fun j => ∑ k ∈ range (d+1), ‖(M i j).coeff k‖) (fun _ _ => by positivity) (mem_univ j)
      _ ≤ c := single_le_sum (f := fun i => ∑ j, ∑ k ∈ range (d+1), ‖(M i j).coeff k‖) (fun _ _ => by positivity) (mem_univ i)
  have he (i n) : coeff (n+1) (y i) * (n+1 : ℂ) =
      ∑ j, ∑ k ∈ range (min n d + 1), (M i j).coeff k * coeff (n-k) (y j) := by
    rw [← coeff_derivative, ode, map_sum]
    apply sum_congr rfl
    intro j _
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe]
    symm
    apply sum_subset (range_mono (by omega))
    intro k hk hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (deg i j) (by
      simp only [mem_range] at hk hn
      omega)), zero_mul]
  let s := (Fintype.card ι : ℝ)
  have s0 : 0 ≤ s := by dsimp [s]; positivity
  have recurrence (n : ℕ) : (n + 1 : ℝ) * a (n+1) ≤ (s*(s*c)) *
      ∑ k ∈ range (min n d + 1), a (n-k) := by
    dsimp only [a]
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i : ι, ∑ j : ι, ∑ k ∈ range (min n d + 1), c * a (n-k) := by
        apply sum_le_sum
        intro i _
        have heq := congrArg norm (he i n)
        have hn : ‖(n+1 : ℂ)‖ = n+1 := by exact_mod_cast Complex.norm_natCast (n+1)
        rw [norm_mul, hn, mul_comm] at heq
        rw [heq]
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_sum_le _ _).trans ?_)
        apply sum_le_sum
        intro k hk
        rw [norm_mul]
        exact mul_le_mul (cmax i j k (by have := mem_range.mp hk; omega))
          (hle j (n-k)) (norm_nonneg _) hc
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum, s, a]; ring
  obtain ⟨K,hK⟩ := w2_ode_coeff_bound a ha d _ (mul_nonneg s0 (mul_nonneg s0 hc)) recurrence r hr
  exact ⟨K,fun i n => (mul_le_mul_of_nonneg_right (hle i n) (pow_nonneg hr.le _)).trans (hK n)⟩

end

section

open Finset PowerSeries

private theorem gt_leibniz {k S : Type*} [Field k] [CommRing S] [Algebra k S]
    (D : Derivation k S S) (n : ℕ) (a b : S) :
    D^[n] (a*b) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (D^[ij.1] a * D^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := S) (fun i j => D^[i] a * D^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, D.leibniz,
      smul_eq_mul, smul_add, sum_add_distrib, add_right_inj]
    refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm]
    rw [mul_comm]

private noncomputable def gt_series {k S : Type*} [Field k] [CharZero k]
    [CommRing S] [Algebra k S] (D : Derivation k S S) (e : S →ₐ[k] k) (x : S) : PowerSeries k :=
  PowerSeries.mk fun n => e (D^[n] x) / (n.factorial : k)

private theorem gt_scalar {k S : Type*} [Field k] [CharZero k] [CommRing S] [Algebra k S]
    (D : Derivation k S S) (e : S →ₐ[k] k) (a : k) :
    gt_series D e (algebraMap k S a) = PowerSeries.C a := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [gt_series, coeff_C]
  | succ n => simp [gt_series, Function.iterate_succ_apply, D.map_algebraMap,
      iterate_map_zero D]

private noncomputable def gt_taylor {k S : Type*} [Field k] [CharZero k]
    [CommRing S] [Algebra k S] (D : Derivation k S S) (e : S →ₐ[k] k) :
    S →ₐ[k] PowerSeries k where
  toFun := gt_series D e
  map_zero' := by simpa using gt_scalar D e 0
  map_one' := by simpa using gt_scalar D e 1
  commutes' := gt_scalar D e
  map_add' a b := by
    ext n
    simp [gt_series, iterate_map_add D, add_div]
  map_mul' a b := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul]
    simp only [gt_series, coeff_mk, gt_leibniz, map_sum, map_natCast, nsmul_eq_mul,
      map_mul, Finset.sum_div]
    refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
    have he := mem_antidiagonal.mp hij
    change i+j = n at he
    subst n
    have H : (((i+j).choose i : ℕ) : k) * (i.factorial : k) * (j.factorial : k) =
        ((i+j).factorial : k) := by
      exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (n := i+j) (k := i) (by omega))
    have hn (s : ℕ) : (s.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    dsimp only
    field_simp [hn]
    linear_combination (e (D^[i] a) * e (D^[j] b)) * H

private theorem gt_slice {k S : Type*} [Field k] [CharZero k] [CommRing S] [Algebra k S]
    (D : Derivation k S S) (e : S →ₐ[k] k) (t : S) (ht : D t = 1) :
    gt_taylor D e t = PowerSeries.C (e t) + PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  change coeff n (gt_series D e t) = _
  rcases n with _ | _ | n
  · simp [gt_series]
  · simp [gt_series, ht, coeff_X]
  · simp [gt_series, coeff_X, Function.iterate_succ_apply, ht,
      D.map_one_eq_zero, iterate_map_zero D]



private theorem gt_derivative {k S : Type*} [Field k] [CharZero k] [CommRing S] [Algebra k S]
    (D : Derivation k S S) (e : S →ₐ[k] k) (x : S) :
    PowerSeries.derivative (gt_taylor D e x) = gt_taylor D e (D x) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative]
  change coeff (n+1) (gt_series D e x) * (n+1) = coeff n (gt_series D e (D x))
  simp only [gt_series, coeff_mk, Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have h : (n : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [h, Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private theorem gt_system {k S ι : Type*} [Field k] [CharZero k] [CommRing S] [Algebra k S]
    [Fintype ι] (D : Derivation k S S) (e : S →ₐ[k] k) (y : ι → S)
    (B : ι → ι → S) (M : ι → ι → Polynomial k)
    (hy : ∀ i, D (y i) = ∑ j, B i j * y j)
    (hB : ∀ i j, gt_taylor D e (B i j) = (M i j : PowerSeries k)) (i : ι) :
    PowerSeries.derivative (gt_taylor D e (y i)) =
      ∑ j, (M i j : PowerSeries k) * gt_taylor D e (y j) := by
  rw [gt_derivative, hy, map_sum]
  simp only [map_mul, hB]

private theorem gt_integral {k S R : Type*} [Field k] [CharZero k] [CommRing S] [CommRing R]
    [Algebra k S] [Algebra R S] (D : Derivation k S S) (e : S →ₐ[k] k)
    (hR : ∀ r : R, ∃ p : Polynomial k, (p : PowerSeries k) = gt_taylor D e (algebraMap R S r))
    {y : S} (hy : IsIntegral R y) : IsIntegral (Polynomial k) (gt_taylor D e y) := by
  classical
  choose f hf using hR
  let φ : R →+* Polynomial k :=
    { toFun := f
      map_zero' := Polynomial.coe_injective k (by simp [hf])
      map_one' := Polynomial.coe_injective k (by simp [hf])
      map_add' := fun x y => Polynomial.coe_injective k (by simp [hf])
      map_mul' := fun x y => Polynomial.coe_injective k (by simp [hf]) }
  apply IsIntegral.map_of_comp_eq φ (gt_taylor D e).toRingHom _ hy
  apply RingHom.ext
  intro r
  change algebraMap (Polynomial k) (PowerSeries k) (f r) = gt_taylor D e (algebraMap R S r)
  simpa [PowerSeries.algebraMap_apply'] using hf r

end

open PowerSeries

private theorem w2_finite_taylor_bound {S R : Type*} [CommRing R] [CommRing S] [Algebra ℂ S]
    [Algebra R S] [Module.Finite R S]
    (D : Derivation ℂ S S) (e : S →ₐ[ℂ] ℂ)
    (hR : ∀ a : R, ∃ p : Polynomial ℂ, gt_taylor D e (algebraMap R S a) = (p : PowerSeries ℂ))
    (x : S) (r : ℝ) (hr : 0 < r) :
    ∃ K : ℝ, ∀ n, ‖coeff n (gt_taylor D e x)‖ * r^n ≤ K := by
  classical
  obtain ⟨m,u,hu⟩ := Module.Finite.exists_fin (R := R) (M := S)
  let y : Fin (m+1) → S := Fin.cons x u
  have span : Submodule.span R (Set.range y) = ⊤ := by
    apply top_unique
    rw [← hu]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ, by simp [y]⟩
  have mem (i : Fin (m+1)) : D (y i) ∈ Submodule.span R (Set.range y) := by rw [span]; trivial
  choose B hB using fun i => (Submodule.mem_span_range_iff_exists_fun R).mp (mem i)
  choose M hM using fun i j => hR (B i j)
  have sys := gt_system D e y (fun i j => algebraMap R S (B i j)) M (fun i => by
    simpa only [Algebra.smul_def] using (hB i).symm) hM
  obtain ⟨K,hK⟩ := w2_ode_entire _ M sys r hr
  exact ⟨K,by simpa only [y, Fin.cons_zero] using hK 0⟩


private theorem gu_bound {k : Type*} [Field k] (p : MvPolynomial (Fin 2) k) :
    ∃ d : ℕ, ∀ v : Fin 2 → Polynomial k, (∀ i, (v i).natDegree ≤ 1) →
      (MvPolynomial.aeval v p).natDegree ≤ d := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, fun v _ => by simp [Polynomial.algebraMap_eq]⟩
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max d b, fun v hv => ?_⟩
    rw [map_add]
    exact (Polynomial.natDegree_add_le ..).trans
        (max_le_max (hd v hv) (hb v hv))
  | mul_X p i hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1, fun v hv => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X]
    exact (Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (hd v hv) (hv i))

private theorem gu_coeff_bound {k : Type*} [Field k]
    (P : Polynomial (MvPolynomial (Fin 2) k)) :
    ∃ d : ℕ, ∀ v : Fin 2 → Polynomial k, (∀ i, (v i).natDegree ≤ 1) →
      ∀ i, ((P.map (MvPolynomial.aeval v).toRingHom).coeff i).natDegree ≤ d := by
  classical
  choose b hb using fun i => gu_bound (P.coeff i)
  refine ⟨P.support.sup b, fun v hv i => ?_⟩
  rw [Polynomial.coeff_map]
  by_cases h : i ∈ P.support
  · exact (hb i v hv).trans (Finset.le_sup h)
  · simp [Polynomial.notMem_support_iff.mp h]

private theorem gu_affine {k S : Type*} [Field k] [CharZero k] [CommRing S] [Algebra k S]
    (D : Derivation k S S) (e : S →ₐ[k] k) (x : S) (b : k) (hb : D x = algebraMap k S b) :
    gt_taylor D e x = ((Polynomial.C (e x) + Polynomial.C b * Polynomial.X : Polynomial k) : PowerSeries k) := by
  apply PowerSeries.ext
  intro n
  change coeff n (gt_series D e x) = _
  rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  rcases n with _ | _ | n
  · simp [gt_series]
  · simp [gt_series, hb]
  · simp [gt_series, Function.iterate_succ_apply, hb, D.map_algebraMap, iterate_map_zero D]

private theorem gu_specialize {k S : Type*} [Field k] [CharZero k] [CommRing S] [Algebra k S]
    (D : Derivation k S S) (j : MvPolynomial (Fin 2) k →ₐ[k] S)
    (b : Fin 2 → k) (hb : ∀ i, D (j (MvPolynomial.X i)) = algebraMap k S (b i))
    (P : Polynomial (MvPolynomial (Fin 2) k)) (hP : P.Monic) (y : S)
    (hy : P.eval₂ j.toRingHom y = 0) :
    ∃ d : ℕ, ∀ e : S →ₐ[k] k, ∃ Q : Polynomial (Polynomial k), Q.Monic ∧
      (∀ i, (Q.coeff i).natDegree ≤ d) ∧
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom (gt_taylor D e y) = 0 := by
  obtain ⟨d,hd⟩ := gu_coeff_bound P
  refine ⟨d, fun e => ?_⟩
  let v (i : Fin 2) := Polynomial.C (e (j (MvPolynomial.X i))) + Polynomial.C (b i) * Polynomial.X
  let f := MvPolynomial.aeval (R := k) v
  have hdv (i) : (v i).natDegree ≤ 1 := by
    exact (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
      ((Polynomial.natDegree_mul_le ..).trans (by simp)))
  refine ⟨P.map f.toRingHom, hP.map _, hd _ hdv, ?_⟩
  rw [Polynomial.eval₂_map]
  have heq : (Polynomial.coeToPowerSeries.ringHom.comp f.toRingHom) =
      (gt_taylor D e).toRingHom.comp j.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [f, Polynomial.algebraMap_eq]
    · intro i
      change ((f (MvPolynomial.X i) : Polynomial k) : PowerSeries k) = gt_taylor D e (j (MvPolynomial.X i))
      rw [show f (MvPolynomial.X i) = v i from MvPolynomial.aeval_X ..]
      exact (gu_affine D e _ _ (hb i)).symm
  rw [heq]
  exact (Polynomial.hom_eval₂ P j.toRingHom (gt_taylor D e).toRingHom y).symm.trans (by rw [hy, map_zero])

private theorem gu_pointwise {k S : Type*} [Field k] [CharZero k] [Infinite k] [CommRing S] [Algebra k S]
    (D : Derivation k S S) (j : S →ₐ[k] MvPolynomial (Fin 2) k) (hj : Function.Injective j)
    (y : S) (N : ℕ) (h : ∀ u : Fin 2 → k,
       coeff N (gt_taylor D ((MvPolynomial.aeval u).comp j) y) = 0) : D^[N] y = 0 := by
  apply hj
  rw [map_zero]
  apply MvPolynomial.funext
  intro u
  have hh := h u
  change coeff N (gt_series D _ y) = 0 at hh
  rw [gt_series, coeff_mk, div_eq_zero_iff] at hh
  simpa [MvPolynomial.aeval_eq_eval] using hh.resolve_right (Nat.cast_ne_zero.mpr N.factorial_ne_zero)


section

open Asymptotics Bornology Filter Function Polynomial
open scoped NNReal

private theorem w2EntireIntegral (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    (D : ℕ) (hD : ∀ i, (P.coeff i).natDegree ≤ D)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (he : ∀ z, (P.map (Polynomial.evalRingHom z)).IsRoot (f z)) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧ f = p.eval := by
  let J := Finset.range P.natDegree
  have bound (z : ℂ) : ‖f z‖ ≤ (∑ i ∈ J, ‖(P.coeff i).eval z‖) + 1 := by
    let q := P.map (evalRingHom z)
    have hq : q.Monic := hP.map _
    have hr := (he z).norm_lt_cauchyBound hq.ne_zero
    have hn := hP.natDegree_map (evalRingHom z)
    have ht : ‖f z‖₊ ≤ (∑ i ∈ J, ‖(P.coeff i).eval z‖₊) + 1 := by
      apply hr.le.trans
      rw [cauchyBound, hq.leadingCoeff, nnNorm_one, div_one, hn]
      apply add_le_add_left
      apply Finset.sup_le
      intro i hi
      simpa [q,Polynomial.coeff_map,J] using
        (Finset.single_le_sum (f := fun j => ‖(P.coeff j).eval z‖₊) (fun _ _ => zero_le) hi)
    simpa using (NNReal.coe_le_coe.mpr ht)
  have hb (s : Finset ℕ) : (fun z : ℂ => ∑ i ∈ s, ‖(P.coeff i).eval z‖) =O[cobounded ℂ] (· ^ D) := by
    induction s using Finset.induction_on with
    | empty => apply isBigO_of_le; simp
    | insert i s hi ih =>
      simpa [Finset.sum_insert,hi] using
        ((P.coeff i).isBigO_cobounded_pow_natDegree.trans (isBigO_pow_pow_cobounded_of_le (hD i))).norm_left.add ih
  have h1 : (fun _ : ℂ => (1 : ℝ)) =O[cobounded ℂ] (· ^ D) := by
    simpa using ((isBigO_const_one ℂ (1:ℝ) (cobounded ℂ)).trans
      (by simpa using isBigO_pow_pow_cobounded_of_le (R := ℂ) (Nat.zero_le D)))
  apply hf.exists_eq_polynomial_eval_of_isBigO_pow
  apply (isBigO_of_le _ (g := fun z : ℂ => (∑ i ∈ J, ‖(P.coeff i).eval z‖) + 1) ?_).trans ((hb J).add h1)
  intro z
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (∑ i ∈ J, ‖(P.coeff i).eval z‖) + 1)] using bound z

private def w2Rep (z : ℂ) (s : PowerSeries ℂ) (c : ℂ) :=
  HasSum (fun n => PowerSeries.coeff n s * z^n) c

private theorem w2Rep_poly (z : ℂ) (p : Polynomial ℂ) : w2Rep z p (p.eval z) := by
  unfold w2Rep
  simp only [Polynomial.coeff_coe]
  rw [Polynomial.eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hi; omega), zero_mul]

private theorem w2Rep_mul {z a b : ℂ} {s t : PowerSeries ℂ}
    (hs : w2Rep z s a) (ht : w2Rep z t b) : w2Rep z (s*t) (a*b) := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hs.summable.norm ht.summable.norm
  have e := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs.summable.norm ht.summable.norm
  rw [hs.tsum_eq, ht.tsum_eq] at e
  rw [e]
  apply h.of_norm.hasSum.congr_fun
  intro n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

private theorem w2Rep_eval {z a : ℂ} {s : PowerSeries ℂ}
    (hs : w2Rep z s a) (P : Polynomial (Polynomial ℂ)) :
    w2Rep z (P.eval₂ Polynomial.coeToPowerSeries.ringHom s) ((P.map (Polynomial.evalRingHom z)).eval a) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval₂_add, Polynomial.map_add, Polynomial.eval_add]
    apply (hP.add hQ).congr_fun
    intro n
    simp [add_mul]
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, Polynomial.map_monomial, Polynomial.eval_monomial,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_evalRingHom]
    apply w2Rep_mul (w2Rep_poly z c)
    induction n with
    | zero => simpa using w2Rep_poly z 1
    | succ n ih => simpa only [pow_succ] using w2Rep_mul ih hs

private theorem w2EntireSeries (s : PowerSeries ℂ) (P : Polynomial (Polynomial ℂ))
    (hP : P.Monic) (D : ℕ) (hD : ∀ i, (P.coeff i).natDegree ≤ D)
    (hR : ∀ r : ℝ, 0 < r → ∃ M, ∀ n, ‖PowerSeries.coeff n s‖ * r^n ≤ M)
    (he : P.eval₂ Polynomial.coeToPowerSeries.ringHom s = 0) :
    ∀ n, D < n → PowerSeries.coeff n s = 0 := by
  let c (n : ℕ) := PowerSeries.coeff n s
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hr : p.radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    by_cases hz : r = 0
    · simp [hz]
    obtain ⟨M,hM⟩ := hR (r : ℝ) (by exact_mod_cast pos_of_ne_zero hz)
    exact p.le_radius_of_bound M fun n => by simpa only [p, FormalMultilinearSeries.ofScalars_norm] using hM n
  have hfp := p.hasFPowerSeriesOnBall (show 0 < p.radius by rw [hr]; simp)
  have hm (z : ℂ) : z ∈ Metric.eball (0 : ℂ) p.radius := by simp [hr]
  have hrep (z : ℂ) : w2Rep z s (p.sum z) := by
    simpa only [w2Rep, c, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
      using hfp.hasSum (hm z)
  have hroot (z : ℂ) : (P.map (evalRingHom z)).IsRoot (p.sum z) := by
    have h := w2Rep_eval (hrep z) P
    rw [he] at h
    exact h.unique (by simp)
  obtain ⟨q, hq, heq⟩ := w2EntireIntegral P hP D hD _ (fun z => (hfp.analyticAt_of_mem (hm z)).differentiableAt) hroot
  have hqfp : HasFPowerSeriesAt q.eval (FormalMultilinearSeries.ofScalars ℂ q.coeff) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    apply Filter.Eventually.of_forall
    intro z
    simpa [w2Rep, mul_comm] using w2Rep_poly z q
  have eq := hfp.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hqfp
    (Filter.Eventually.of_forall (congrFun heq))
  have hc := (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ c q.coeff).mp eq
  intro n hn
  exact (congrFun hc n).trans (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

end

private theorem gu_nilpotent {S : Type*} [CommRing S] [Algebra ℂ S]
    [Algebra (MvPolynomial (Fin 2) ℂ) S] [IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) S]
    [Module.Finite (MvPolynomial (Fin 2) ℂ) S]
    (D : Derivation ℂ S S) (embed : S →ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (hinj : Function.Injective embed) (b : Fin 2 → ℂ)
    (hb : ∀ i, D (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) = algebraMap ℂ S (b i))
    (y : S) : ∃ N : ℕ, D^[N] y = 0 := by
  let R := MvPolynomial (Fin 2) ℂ
  let j := IsScalarTower.toAlgHom ℂ R S
  have hy : IsIntegral R y := IsIntegral.of_finite R y
  obtain ⟨P,hP,hrel⟩ := hy
  obtain ⟨d,hd⟩ := gu_specialize D j b hb P hP y hrel
  refine ⟨d+1, gu_pointwise D embed hinj y (d+1) (fun u => ?_)⟩
  let e := (MvPolynomial.aeval u).comp embed
  obtain ⟨Q,hQ,hdeg,heq⟩ := hd e
  apply w2EntireSeries (gt_taylor D e y) Q hQ d hdeg _ heq (d+1) (Nat.lt_succ_self _)
  intro r hr
  apply w2_finite_taylor_bound (R := R) D e _ y r hr
  intro a
  let v (i : Fin 2) := Polynomial.C (e (j (MvPolynomial.X i))) + Polynomial.C (b i) * Polynomial.X
  let f := MvPolynomial.aeval (R := ℂ) v
  refine ⟨f a, ?_⟩
  have hh : (gt_taylor D e).toRingHom.comp j.toRingHom =
      Polynomial.coeToPowerSeries.ringHom.comp f.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change gt_taylor D e (j (algebraMap ℂ R c)) = ((f (MvPolynomial.C c) : Polynomial ℂ) : PowerSeries ℂ)
      rw [j.commutes, (gt_taylor D e).commutes]
      simp [f, Polynomial.algebraMap_eq]
    · intro i
      change gt_taylor D e (j (MvPolynomial.X i)) = ((f (MvPolynomial.X i) : Polynomial ℂ) : PowerSeries ℂ)
      rw [show f (MvPolynomial.X i) = v i from MvPolynomial.aeval_X ..]
      exact gu_affine D e _ _ (hb i)
  exact DFunLike.congr_fun hh a


end

section

namespace GalJacDer
open MvPolynomial
abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
variable {k : Type*} [Field k] (P Q : A k)

noncomputable abbrev jac := pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

noncomputable def d₀ (h : IsUnit (jac P Q)) : Derivation k (A k) (A k) :=
  (↑h.unit⁻¹ : A k) • (pderiv 1 Q • pderiv 0 - pderiv 0 Q • pderiv 1)
noncomputable def d₁ (h : IsUnit (jac P Q)) : Derivation k (A k) (A k) :=
  (↑h.unit⁻¹ : A k) • (pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0)

theorem d₀_apply (h : IsUnit (jac P Q)) (x : A k) :
    d₀ P Q h x = (↑h.unit⁻¹ : A k) * (pderiv 1 Q * pderiv 0 x - pderiv 0 Q * pderiv 1 x) := rfl
theorem d₁_apply (h : IsUnit (jac P Q)) (x : A k) :
    d₁ P Q h x = (↑h.unit⁻¹ : A k) * (pderiv 0 P * pderiv 1 x - pderiv 1 P * pderiv 0 x) := rfl

theorem d_values (h : IsUnit (jac P Q)) :
    d₀ P Q h P = 1 ∧ d₀ P Q h Q = 0 ∧ d₁ P Q h P = 0 ∧ d₁ P Q h Q = 1 := by
  have hmul : (↑h.unit⁻¹ : A k) * jac P Q = 1 := by
    conv_lhs => rhs; rw [← h.unit_spec]
    exact h.unit.inv_mul
  simp only [d₀_apply, d₁_apply]
  dsimp only [jac] at hmul
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hmul
  · ring
  · ring
  · linear_combination hmul

theorem const_of_d [CharZero k] (h : IsUnit (jac P Q)) (p : A k)
    (h0 : d₀ P Q h p = 0) (h1 : d₁ P Q h p = 0) : p = C (p.coeff 0) := by
  have hz (i : Fin 2) : pderiv i p = 0 := by
    rw [d₀_apply] at h0
    rw [d₁_apply] at h1
    have e0 := (mul_eq_zero.mp h0).resolve_left h.unit⁻¹.ne_zero
    have e1 := (mul_eq_zero.mp h1).resolve_left h.unit⁻¹.ne_zero
    suffices hv : jac P Q * pderiv i p = 0 from (mul_eq_zero.mp hv).resolve_left h.ne_zero
    fin_cases i
    · change jac P Q * pderiv 0 p = 0
      dsimp only [jac]
      linear_combination pderiv 0 P * e0 + pderiv 0 Q * e1
    · change jac P Q * pderiv 1 p = 0
      dsimp only [jac]
      linear_combination pderiv 1 P * e0 + pderiv 1 Q * e1
  classical
  ext s
  by_cases hs : s = 0
  · simp [hs]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
    change s i ≠ 0 at hi
    have hc := coeff_pderiv (i := i) p (s - Finsupp.single i 1)
    rw [hz, Finsupp.sub_add_single_one_cancel hi] at hc
    change (0 : k) = _ at hc
    have aux (t : ℕ) : (t : k) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
    simp [coeff_C, (mul_eq_zero.mp hc.symm).resolve_right (aux _), Ne.symm hs]

theorem eq_zero_of_kills (h : IsUnit (jac P Q)) (d : Derivation k (A k) (A k))
    (hp : d P = 0) (hq : d Q = 0) : d = 0 := by
  classical
  have eqD : d = d (X 0) • pderiv 0 + d (X 1) • pderiv 1 := by
    apply MvPolynomial.derivation_ext
    intro i
    change d (X i) = d (X 0) * pderiv 0 (X i) + d (X 1) * pderiv 1 (X i)
    fin_cases i <;> simp [pderiv_X]
  have eval (x : A k) : d x = d (X 0) * pderiv 0 x + d (X 1) * pderiv 1 x :=
    congrArg (fun e : Derivation k (A k) (A k) => e x) eqD
  rw [eval P] at hp
  rw [eval Q] at hq
  apply MvPolynomial.derivation_ext
  intro i
  change d (X i) = 0
  suffices hv : jac P Q * d (X i) = 0 from (mul_eq_zero.mp hv).resolve_left h.ne_zero
  fin_cases i
  · change jac P Q * d (X 0) = 0
    dsimp only [jac]
    linear_combination pderiv 1 Q * hp - pderiv 1 P * hq
  · change jac P Q * d (X 1) = 0
    dsimp only [jac]
    linear_combination pderiv 0 P * hq - pderiv 0 Q * hp

theorem commute_d (h : IsUnit (jac P Q)) : Function.Commute (d₀ P Q h) (d₁ P Q h) := by
  obtain ⟨e00,e01,e10,e11⟩ := d_values P Q h
  have hb : ⁅d₀ P Q h, d₁ P Q h⁆ = 0 := by
    apply eq_zero_of_kills P Q h
    · simp [Derivation.commutator_apply, e00, e10]
    · simp [Derivation.commutator_apply, e01, e11]
  intro x
  exact sub_eq_zero.mp (congrArg (fun e : Derivation k (A k) (A k) => e x) hb)

theorem extendFrac {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    (d : Derivation R S S) : ∃ e : Derivation R (FractionRing S) (FractionRing S),
      ∀ x : S, e (algebraMap S (FractionRing S) x) = algebraMap S (FractionRing S) (d x) := by
  let L := FractionRing S
  have : Algebra.FormallyEtale S L := Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors S)
  let h := KaehlerDifferential.isBaseChange_of_formallyEtale R S L
  let f := (Algebra.linearMap S L).comp d.liftKaehlerDifferential
  refine ⟨(h.lift f).compDer (KaehlerDifferential.D R L), ?_⟩
  intro x
  change h.lift f (KaehlerDifferential.D R L (algebraMap S L x)) = _
  rw [← KaehlerDifferential.map_D R R S L, h.lift_eq]
  simp [f, L, Derivation.liftKaehlerDifferential_comp_D]

theorem frac_ext {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    {e f : Derivation R (FractionRing S) (FractionRing S)}
    (h : ∀ x : S, e (algebraMap S (FractionRing S) x) = f (algebraMap S (FractionRing S) x)) :
    e = f := by
  apply Derivation.ext
  intro x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective S x
  simp only [Derivation.leibniz_div, h]

theorem commute_frac {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    {d t : Derivation R S S} (h : Function.Commute d t)
    {e f : Derivation R (FractionRing S) (FractionRing S)}
    (he : ∀ x : S, e (algebraMap S (FractionRing S) x) = algebraMap S (FractionRing S) (d x))
    (hf : ∀ x : S, f (algebraMap S (FractionRing S) x) = algebraMap S (FractionRing S) (t x)) :
    Function.Commute e f := by
  have hb : ⁅e,f⁆ = 0 := by
    apply frac_ext
    intro x
    rw [Derivation.commutator_apply, hf, he, he, hf, h x, sub_self]
    rfl
  intro x
  exact sub_eq_zero.mp (congrArg (fun δ : Derivation R (FractionRing S) (FractionRing S) => δ x) hb)

end GalJacDer
end

open MvPolynomial

set_option maxHeartbeats 2000000 in
private theorem w2_closed_eq_range (F : Fin 2 → MvPolynomial (Fin 2) ℂ)
    (h : IsUnit (GalJacDer.jac (F 0) (F 1)))
    (T : Subalgebra ℂ (MvPolynomial (Fin 2) ℂ))
    (j : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] T) (hj : j.Finite)
    (comp : ∀ p, (j p : MvPolynomial (Fin 2) ℂ) = bind₁ F p)
    (h₀ : ∀ x ∈ T, GalJacDer.d₀ (F 0) (F 1) h x ∈ T)
    (h₁ : ∀ x ∈ T, GalJacDer.d₁ (F 0) (F 1) h x ∈ T) :
    ∀ z : T, (z : MvPolynomial (Fin 2) ℂ) ∈ (bind₁ F).range := by
  classical
  let A := MvPolynomial (Fin 2) ℂ
  let D := w2_deriv_restrict _ T h₀
  let E := w2_deriv_restrict _ T h₁
  let : Algebra A T := j.toRingHom.toAlgebra
  let : IsScalarTower ℂ A T := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  let : Module.Finite A T := hj
  let i₀ := j (X 0)
  let i₁ := j (X 1)
  have valX (i : Fin 2) : (j (X i) : A) = F i := (comp _).trans (bind₁_X_right _ _)
  obtain ⟨h00,h01,h10,h11⟩ := GalJacDer.d_values (F 0) (F 1) h
  have d₀₀ : D i₀ = 1 := Subtype.ext ((congrArg (GalJacDer.d₀ (F 0) (F 1) h) (valX 0)).trans h00)
  have d₀₁ : D i₁ = 0 := Subtype.ext ((congrArg (GalJacDer.d₀ (F 0) (F 1) h) (valX 1)).trans h01)
  have d₁₀ : E i₀ = 0 := Subtype.ext ((congrArg (GalJacDer.d₁ (F 0) (F 1) h) (valX 0)).trans h10)
  have d₁₁ : E i₁ = 1 := Subtype.ext ((congrArg (GalJacDer.d₁ (F 0) (F 1) h) (valX 1)).trans h11)
  have nilD := gu_nilpotent D T.val Subtype.val_injective ![1,0] (by
    intro i
    fin_cases i
    · change D i₀ = algebraMap ℂ T 1
      exact d₀₀.trans (map_one _).symm
    · change D i₁ = algebraMap ℂ T 0
      exact d₀₁.trans (map_zero _).symm)
  have nilE := gu_nilpotent E T.val Subtype.val_injective ![0,1] (by
    intro i
    fin_cases i
    · change E i₀ = algebraMap ℂ T 0
      exact d₁₀.trans (map_zero _).symm
    · change E i₁ = algebraMap ℂ T 1
      exact d₁₁.trans (map_one _).symm)
  have comm : Function.Commute D E := fun x => Subtype.ext (GalJacDer.commute_d _ _ h (x : A))
  let R := (bind₁ F).range.comap T.val
  have mem (i : Fin 2) : j (X i) ∈ R := ⟨X i, (comp _).symm⟩
  apply w2_double_slice R D E comm i₀ i₁ (mem 0) (mem 1) d₀₀ d₀₁ d₁₁ _ nilD nilE
  intro x hx hy
  have hx' := GalJacDer.const_of_d _ _ h (x : A) (congrArg Subtype.val hx) (congrArg Subtype.val hy)
  exact ⟨C ((x:A).coeff 0), (bind₁_C_right _ _).trans hx'.symm⟩
end

section
open MvPolynomial

private theorem w2GalFieldRange {k : Type*} [Field k] (F : Fin 2 → MvPolynomial (Fin 2) k)
    (t : FractionRing (MvPolynomial (Fin 2) k) →ₐ[k] FractionRing (MvPolynomial (Fin 2) k))
    (tj : ∀ p, t (algebraMap _ _ p) = algebraMap _ _ (bind₁ F p)) :
    t.fieldRange = IntermediateField.adjoin k (Set.range (fun i : Fin 2 =>
      algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) (F i))) := by
  classical
  let A := MvPolynomial (Fin 2) k
  let L := FractionRing A
  let j := algebraMap A L
  let B := IntermediateField.adjoin k (Set.range (fun z => j (F z)))
  change t.fieldRange = B
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    have hp (p : A) : t (j p) ∈ B := by
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [show j (C c) = algebraMap k L c from (IsScalarTower.algebraMap_apply k A L c).symm,
          t.commutes]
        exact B.algebraMap_mem c
      | add p q hp hq => simpa only [map_add] using B.add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        apply B.mul_mem hp
        change t (algebraMap A L (X i)) ∈ B
        rw [tj, bind₁_X_right]
        exact IntermediateField.subset_adjoin k _ ⟨i,rfl⟩
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A y
    simpa only [map_div₀] using B.div_mem (hp a) (hp b)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨z, rfl⟩
    exact ⟨j (X z), by simpa [j] using tj (X z)⟩

private theorem w2GalNormalization {k : Type*} [Field k] [CharZero k] (F : Fin 2 → MvPolynomial (Fin 2) k)
    (hinj : Function.Injective (bind₁ F)) :
    let A := MvPolynomial (Fin 2) k
    let L := FractionRing A
    let B := (bind₁ F).range
    let K := IntermediateField.adjoin k (Set.range (fun i => algebraMap A L (F i)))
    let S := integralClosure B A
    FiniteDimensional K L → Module.Finite B S ∧
      ∀ x : L, ∃ a b : S, x = algebraMap A L (a : A) / algebraMap A L (b : A) := by
  classical
  intro A L B K S hfin
  let j := algebraMap A L
  let f := bind₁ F
  have hj : Function.Injective j := IsFractionRing.injective A L
  let g : A →ₐ[k] L := (IsScalarTower.toAlgHom k A L).comp f
  have hg : Function.Injective g := hj.comp hinj
  let t : L →ₐ[k] L := IsFractionRing.liftAlgHom hg
  have tj (p : A) : t (j p) = j (f p) := IsFractionRing.lift_algebraMap hg p
  have he : t.fieldRange = K := w2GalFieldRange F t tj
  have hb (b : B) : j b.val ∈ K := by
    obtain ⟨p,hp⟩ := b.property
    rw [← he]
    exact ⟨j p, (tj p).trans (congrArg j hp)⟩
  let e : B →+* K := (j.comp B.val.toRingHom).codRestrict K.toSubring hb
  let : Algebra B K := e.toAlgebra
  have : IsScalarTower B K L := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).mpr
    (fun x y h => Subtype.ext (hj (congrArg Subtype.val h)))
  have : IsFractionRing B K := by
    apply IsFractionRing.of_field
    intro x
    have hx : x.val ∈ t.fieldRange := he.ge x.property
    obtain ⟨z,hz⟩ := AlgHom.mem_fieldRange.mp hx
    obtain ⟨p,q,_,ez⟩ := IsFractionRing.div_surjective A z
    refine ⟨f.rangeRestrict p,f.rangeRestrict q,Subtype.ext ?_⟩
    change x.val = j (f p) / j (f q)
    rw [← hz, ← ez, map_div₀, tj, tj]
  let bEq : A ≃ₐ[k] B := AlgEquiv.ofInjective f hinj
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A bEq.toRingEquiv
  have : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv bEq.toRingEquiv
  letI : Algebra B S := Subalgebra.algebra S
  letI : SMul B S := (Subalgebra.algebra S).toSMul
  have : IsScalarTower B S L := .of_algebraMap_eq (fun _ => rfl)
  have : IsIntegralClosure S B L :=
    IsIntegralClosure.of_isIntegralClosure_of_isIntegrallyClosedIn B S A L
  have : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension B K L S
  refine ⟨IsIntegralClosure.finite B K L S, ?_⟩
  intro x
  obtain ⟨a,b,_,hx⟩ := IsFractionRing.div_surjective S x
  exact ⟨a,b,hx.symm⟩

private theorem w2GalTopOfNormalization {k : Type*} [Field k] [CharZero k] (F : Fin 2 → MvPolynomial (Fin 2) k)
    (hinj : Function.Injective (bind₁ F)) :
    let A := MvPolynomial (Fin 2) k
    let L := FractionRing A
    let B := (bind₁ F).range
    let K := IntermediateField.adjoin k (Set.range (fun i => algebraMap A L (F i)))
    let S := integralClosure B A
    FiniteDimensional K L → (∀ a : S, (a : A) ∈ B) → K = ⊤ := by
  classical
  intro A L B K S hfin hS
  let j := algebraMap A L
  have hF (p : A) : j (bind₁ F p) ∈ K := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [bind₁_C_right, show j (C c) = algebraMap k L c from (IsScalarTower.algebraMap_apply k A L c).symm]
      exact K.algebraMap_mem c
    | add p q hp hq => simpa only [map_add] using K.add_mem hp hq
    | mul_X p i hp =>
      simp only [map_mul, bind₁_X_right]
      exact K.mul_mem hp (IntermediateField.subset_adjoin k _ ⟨i,rfl⟩)
  have hs (s : S) : j (s : A) ∈ K := by
    obtain ⟨p,hp⟩ := hS s
    exact hp ▸ hF p
  apply top_unique
  intro x _
  obtain ⟨a,b,hx⟩ := (w2GalNormalization F hinj hfin).2 x
  exact hx ▸ K.div_mem (hs a) (hs b)
end

section
open MvPolynomial

private theorem w2GalNormalizationMaps {k : Type*} [Field k] (F : Fin 2 → MvPolynomial (Fin 2) k) :
    let A := MvPolynomial (Fin 2) k
    let B := (bind₁ F).range
    let S := integralClosure B A
    Module.Finite B S → ∃ (j : A →ₐ[k] S) (incl : S →ₐ[k] A),
      j.Finite ∧ (∀ s, incl s = (s : A)) ∧ incl.comp j = bind₁ F := by
  intro A B S hfin
  let f := (bind₁ F).rangeRestrict
  let j := (IsScalarTower.toAlgHom k B S).comp f
  let incl : S →ₐ[k] A := S.val.restrictScalars k
  refine ⟨j, incl, ?_, fun _ => rfl, rfl⟩
  apply AlgHom.Finite.comp
  · exact RingHom.finite_algebraMap.mpr hfin
  · exact AlgHom.Finite.of_surjective _ (bind₁ F).rangeRestrict_surjective
end

section
open MvPolynomial

private theorem w2GalIntersection {k : Type*} [Field k] (F : Fin 2 → MvPolynomial (Fin 2) k)
    (hinj : Function.Injective (bind₁ F))
    (hrp : ∀ p q, IsRelPrime p q → IsRelPrime (bind₁ F p) (bind₁ F q))
    (y : MvPolynomial (Fin 2) k) (hy : algebraMap _ (FractionRing (MvPolynomial (Fin 2) k)) y ∈ IntermediateField.adjoin k (Set.range (fun i : Fin 2 =>
      algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) (F i)))) : y ∈ (bind₁ F).range := by
  classical
  let A := MvPolynomial (Fin 2) k
  let L := FractionRing A
  let f := bind₁ F
  let j := algebraMap A L
  have hj : Function.Injective j := IsFractionRing.injective A L
  let g : A →ₐ[k] L := (IsScalarTower.toAlgHom k A L).comp f
  have hg : Function.Injective g := hj.comp hinj
  let t : L →ₐ[k] L := IsFractionRing.liftAlgHom hg
  have tj (p : A) : t (j p) = j (f p) := IsFractionRing.lift_algebraMap hg p
  obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.mp ((w2GalFieldRange F t tj).symm ▸ hy)
  let p := IsFractionRing.num A x
  let q : A := IsFractionRing.den A x
  have hr : IsRelPrime p q := IsFractionRing.num_den_reduced A x
  have hm : x * j q = j p := IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl
  have hm' := congrArg t hm
  rw [map_mul, hx, tj, tj, ← map_mul] at hm'
  have hp : y * f q = f p := hj hm'
  have hunit : IsUnit (f q) := hrp p q hr (show f q ∣ f p from ⟨y, hp.symm.trans (mul_comm _ _)⟩) dvd_rfl
  obtain ⟨c,hc,he⟩ := isUnit_iff_eq_C_of_isReduced.mp hunit
  use p * C c⁻¹
  change f (p * C c⁻¹) = y
  rw [map_mul, ← hp, he, mul_assoc]
  have H : f (C c⁻¹) = C c⁻¹ := by simp [f]
  rw [H, ← map_mul, mul_inv_cancel₀ hc.ne_zero, map_one, mul_one]
end

section
open MvPolynomial

private theorem w2GalFieldDerInputs {k : Type*} [Field k]
    (F : Fin 2 → MvPolynomial (Fin 2) k) :
    let A := MvPolynomial (Fin 2) k
    let L := FractionRing A
    let j := algebraMap A L
    let B := (bind₁ F).range
    let K := IntermediateField.adjoin k (Set.range (fun i => j (F i)))
    (∀ b : B, j b.val ∈ K) ∧
      ∀ (d : Derivation k A A) (D : Derivation k L L),
      (∀ a : A, D (j a) = j (d a)) → (∀ i, d (F i) ∈ B) →
        ∀ x ∈ K, D x ∈ K := by
  intro A L j B K
  have hBK (b : B) : j b.val ∈ K := by
    obtain ⟨p, hp⟩ := b.property
    rw [← hp]
    clear hp
    change j (bind₁ F p) ∈ K
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [bind₁_C_right, show j (C c) = algebraMap k L c from (IsScalarTower.algebraMap_apply k A L c).symm]
      exact K.algebraMap_mem c
    | add p q hp hq => simpa only [map_add] using K.add_mem hp hq
    | mul_X p i hp =>
      simp only [map_mul,bind₁_X_right]
      exact K.mul_mem hp (IntermediateField.subset_adjoin k _ ⟨i,rfl⟩)
  refine ⟨hBK,?_⟩
  intro d D hD hd x hx
  apply IntermediateField.adjoin_induction k (motive := fun x _ => D x ∈ K)
    (s := Set.range (fun i => j (F i))) _ _ _ _ _ hx
  · rintro _ ⟨i,rfl⟩
    rw [hD]
    exact hBK ⟨_,hd i⟩
  · intro c
    rw [D.map_algebraMap]
    exact K.zero_mem
  · intro a b _ _ ha hb
    simpa using K.add_mem ha hb
  · intro a ha hDa
    rw [D.leibniz_inv,smul_eq_mul]
    exact K.mul_mem (K.neg_mem (pow_mem (K.inv_mem ha) 2)) hDa
  · intro a b ha hb hDa hDb
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact K.add_mem (K.mul_mem ha hDb) (K.mul_mem hb hDa)
end

section
open Polynomial MulAction

private theorem w2_orbit_integral {G L : Type*} [Group G] [Fintype G] [Field L]
    [MulSemiringAction G L] (A B : Subring L)
    (fixed_mem : ∀ z ∈ A, (∀ g : G, g • z = z) → z ∈ B)
    (x : L) (hx : ∀ g : G, g • x ∈ A) : IsIntegral B x := by
  classical
  let M := G ⧸ stabilizer G x
  have horb (t : M) : ofQuotientStabilizer G x t ∈ A := by
    obtain ⟨g,hg⟩ := ofQuotientStabilizer_mem_orbit G x t
    rw [← hg]
    exact hx g
  let f : Polynomial A := ∏ t : M, (X - C (⟨_, horb t⟩ : A))
  let p := prodXSubSMul G L x
  have hf : f.map A.subtype = p := by
    simp [f, p, prodXSubSMul, Polynomial.map_prod, M]
  have hcoeff (n : ℕ) : p.coeff n ∈ B := by
    apply fixed_mem
    · rw [← hf, Polynomial.coeff_map]
      exact (f.coeff n).property
    · exact fun g => prodXSubSMul.coeff G L x g n
  have hcoeff' : (p.coeffs : Set L) ⊆ (B : Set L) := by
    intro c hc
    obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    exact hcoeff n
  refine ⟨p.toSubring B hcoeff', ?_, ?_⟩
  · rw [Polynomial.monic_toSubring]
    exact prodXSubSMul.monic G L x
  · change Polynomial.eval₂ B.subtype x _ = 0
    rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_toSubring]
    exact prodXSubSMul.eval G L x

open MvPolynomial

private theorem w2GalStable {k : Type*} [Field k] {A : Type*} [CommRing A]
    [IsDomain A] [IsIntegrallyClosed A] [Algebra k A]
    (B : Subalgebra k A) (K : IntermediateField k (FractionRing A))
    [FiniteDimensional K (FractionRing A)] [IsGalois K (FractionRing A)]
    (hBK : ∀ b : B, algebraMap A (FractionRing A) b.val ∈ K)
    (hinter : ∀ a : A, algebraMap A (FractionRing A) a ∈ K → a ∈ B)
    (d : A → A) (D : FractionRing A → FractionRing A)
    (hcomm : ∀ (σ : (FractionRing A) ≃ₐ[K] (FractionRing A)) z, σ (D z) = D (σ z))
    (hD : ∀ a : A, D (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (d a))
    (x : A) (hx : IsIntegral B x) : IsIntegral B (d x) := by
  classical
  let L := FractionRing A
  let j := algebraMap A L
  let b := j.comp B.val.toRingHom
  have hb : Function.Injective b := (IsFractionRing.injective A L).comp Subtype.val_injective
  let _ : Algebra B L := b.toAlgebra
  let jj : A →ₐ[B] L := ⟨j, fun _ => rfl⟩
  have horb (σ : L ≃ₐ[K] L) : σ (j x) ∈ j.range := by
    have hmap : j.comp B.val.toRingHom = (σ.toRingHom.comp j).comp (algebraMap B A) := by
      ext1 t
      exact (σ.commutes (⟨_, hBK t⟩ : K)).symm
    have hi : IsIntegral A (σ (j x)) := IsIntegral.map_of_comp_eq B.val.toRingHom (σ.toRingHom.comp j) hmap hx
    exact IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have hdo (σ : L ≃ₐ[K] L) : σ (j (d x)) ∈ j.range := by
    rw [← hD, hcomm]
    obtain ⟨a,ha⟩ := horb σ
    exact ⟨d a, (hD a).symm.trans (congrArg D ha)⟩
  have hfix (z : L) (hz : z ∈ j.range) (hσ : ∀ σ : L ≃ₐ[K] L, σ • z = z) : z ∈ b.range := by
    obtain ⟨a,rfl⟩ := hz
    obtain ⟨t,ht⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) _).mpr hσ
    have ha : j a ∈ K := ht ▸ t.property
    exact ⟨⟨a, hinter a ha⟩, rfl⟩
  have hi : IsIntegral b.range (j (d x)) := w2_orbit_integral (G := L ≃ₐ[K] L)
    j.range b.range hfix _ hdo
  let e := RingEquiv.ofBijective b.rangeRestrict
    ⟨fun _ _ h => hb (congrArg Subtype.val h), b.rangeRestrict_surjective⟩
  have he : (algebraMap b.range L).comp e.toRingHom = algebraMap B L := rfl
  have hi' := (e.isIntegral_iff he (j (d x))).mpr hi
  exact (isIntegral_algHom_iff jj (IsFractionRing.injective A L)).mp hi'

private theorem w2GalCommuteStable {k L : Type*} [Field k] [Field L] [Algebra k L]
    (K : IntermediateField k L) [Algebra.IsSeparable K L] (D : Derivation k L L)
    (hK : ∀ x ∈ K, D x ∈ K) (σ : L ≃ₐ[K] L) (x : L) : σ (D x) = D (σ x) := by
  let d : Derivation k K K :=
    { toLinearMap := (D.toLinearMap.comp K.val.toLinearMap).codRestrict K.toSubalgebra.toSubmodule
        (fun a => hK _ a.property)
      map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
      leibniz' := fun a b => Subtype.ext (D.leibniz a.val b.val) }
  let : Differential K := ⟨d.restrictScalars ℤ⟩
  let : Differential L := ⟨D.restrictScalars ℤ⟩
  let : DifferentialAlgebra K L := ⟨fun _ => rfl⟩
  exact Differential.algEquiv_deriv' σ x
end

open MvPolynomial

theorem Conjectures.PlanarJacobian.GaloisCase : (by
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
    let L := FractionRing A
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) →
    let B : IntermediateField k L := IntermediateField.adjoin k
      (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
    IsGalois B L → Inv F) := by
  classical
  dsimp only
  intro F hJ hGal
  let A := MvPolynomial (Fin 2) ℂ
  let L := FractionRing A
  let K := IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
  let B := (bind₁ F).range
  let S := integralClosure B A
  let T : Subalgebra ℂ A := S.restrictScalars ℂ
  letI : IsGalois K L := hGal
  letI : FiniteDimensional K L := w2_plane_finite_galois K
  have hi := gi_injective F hJ
  have hr := w2_coprime_stable F hJ
  apply w2_birational_keller F hJ
  apply w2GalTopOfNormalization F hi (inferInstance : FiniteDimensional K L)
  have hfin := (w2GalNormalization F hi (inferInstance : FiniteDimensional K L)).1
  obtain ⟨j, incl, hj, hincl, hcomp⟩ := w2GalNormalizationMaps F hfin
  have comp (p : A) : (j p : A) = bind₁ F p := (hincl _).symm.trans (DFunLike.congr_fun hcomp p)
  have hin (a : A) (ha : algebraMap A L a ∈ K) : a ∈ B :=
    w2GalIntersection F hi hr a ha
  obtain ⟨hBK,hKder⟩ := w2GalFieldDerInputs F
  have stable (d : Derivation ℂ A A) (hd : ∀ i : Fin 2, d (F i) ∈ B) (x : A) (hx : x ∈ T) : d x ∈ T := by
    obtain ⟨D,hD⟩ := GalJacDer.extendFrac d
    have hkeep := hKder d D hD hd
    exact w2GalStable B K hBK hin d D (w2GalCommuteStable K D hkeep) hD x hx
  obtain ⟨h00,h01,h10,h11⟩ := GalJacDer.d_values (F 0) (F 1) hJ
  apply w2_closed_eq_range F hJ T j hj comp
  · apply stable
    rw [Fin.forall_fin_two]
    exact ⟨h00.symm ▸ B.one_mem, h01.symm ▸ B.zero_mem⟩
  · apply stable
    rw [Fin.forall_fin_two]
    exact ⟨h10.symm ▸ B.zero_mem, h11.symm ▸ B.one_mem⟩
