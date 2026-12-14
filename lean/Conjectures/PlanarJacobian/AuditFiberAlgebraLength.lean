import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

-- We use the differential criterion twice, on the geometric fiber and on
-- the generic extension. A differential argument also controls specialization.
namespace PJLength

noncomputable section
open MvPolynomial
open scoped KaehlerDifferential

variable {k : Type*} [Field k]
abbrev Plane (k : Type*) [Field k] := MvPolynomial (Fin 2) k
abbrev Fr (k : Type*) [Field k] := FractionRing (Plane k)
abbrev incl (k : Type*) [Field k] := algebraMap (Plane k) (Fr k)
abbrev fieldGen (F : Fin 2 → Plane k) :=
  IntermediateField.adjoin k (Set.range (fun i => incl k (F i)))
def jac (F : Fin 2 → Plane k) :=
  pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)
abbrev fib (F : Fin 2 → Plane k) (w : Fin 2 → k) :=
  Ideal.span (Set.range (fun i => F i - C (w i)))

section
variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

lemma dTrivial (h : ∀ a : B, KaehlerDifferential.D R B a = 0) :
    Algebra.FormallyUnramified R B := by
  constructor
  suffices (⊤ : Submodule B Ω[B⁄R]) ≤ ⊥ from
    (subsingleton_iff_forall_eq 0).mpr fun y => this trivial
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact h x

lemma dVanish (F : Fin 2 → Plane k) (hu : IsUnit (jac F))
    (f : Plane k →+* B)
    (hc : ∀ a : k, KaehlerDifferential.D R B (f (C a)) = 0)
    (hf : ∀ i, KaehlerDifferential.D R B (f (F i)) = 0) :
    ∀ p, KaehlerDifferential.D R B (f p) = 0 := by
  let d := KaehlerDifferential.D R B
  let x := d (f (X 0))
  let y := d (f (X 1))
  have chain (p : Plane k) : d (f p) =
      f (pderiv 0 p) • x + f (pderiv 1 p) • y := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [d, hc]
    | add p q hp hq => rw [map_add, map_add, hp, hq]; simp only [map_add]; module
    | mul_X p j hp =>
      rw [map_mul, Derivation.leibniz, hp]
      fin_cases j <;> simp [x, y, Derivation.leibniz] <;> module
  have h0 := chain (F 0)
  have h1 := chain (F 1)
  rw [show d (f (F 0)) = 0 from hf _] at h0
  rw [show d (f (F 1)) = 0 from hf _] at h1
  have kill (z : Ω[B⁄R]) (hz : f (jac F) • z = 0) : z = 0 := by
    obtain ⟨u, he⟩ := hu.map f
    rw [← he] at hz
    simpa [← mul_smul] using congrArg (fun t : Ω[B⁄R] => (↑(u⁻¹) : B) • t) hz
  have hx : x = 0 := by
    apply kill
    simp only [jac, map_sub, map_mul]
    calc
      _ = f (pderiv 1 (F 1)) • (f (pderiv 0 (F 0)) • x + f (pderiv 1 (F 0)) • y) -
          f (pderiv 1 (F 0)) • (f (pderiv 0 (F 1)) • x + f (pderiv 1 (F 1)) • y) := by module
      _ = 0 := by rw [← h0, ← h1]; simp
  have hy : y = 0 := by
    apply kill
    simp only [jac, map_sub, map_mul]
    calc
      _ = f (pderiv 0 (F 0)) • (f (pderiv 0 (F 1)) • x + f (pderiv 1 (F 1)) • y) -
          f (pderiv 0 (F 1)) • (f (pderiv 0 (F 0)) • x + f (pderiv 1 (F 0)) • y) := by module
      _ = 0 := by rw [← h0, ← h1]; simp
  intro p
  exact (chain p).trans (by simp [hx, hy])
end

lemma genericFinite (F : Fin 2 → Plane k) (hu : IsUnit (jac F)) :
    FiniteDimensional (fieldGen F) (Fr k) := by
  let K := fieldGen F
  let d := KaehlerDifferential.D K (Fr k)
  have hK (z : Fr k) (hz : z ∈ K) : d z = 0 :=
    d.map_algebraMap (⟨z,hz⟩ : K)
  have hc (c : k) : d (incl k (C c)) = 0 :=
    hK _ (K.algebraMap_mem c)
  have hf (i : Fin 2) : d (incl k (F i)) = 0 :=
    hK _ (IntermediateField.subset_adjoin k _ (Set.mem_range_self i))
  have hd := dVanish (R := K) F hu (incl k) hc hf
  have hUn : Algebra.FormallyUnramified K (Fr k) := by
    apply dTrivial
    intro z
    obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective (Plane k) z
    have hy' : incl k y ≠ 0 :=
      (IsLocalization.map_units (Fr k) (⟨y,hy⟩ : nonZeroDivisors (Plane k))).ne_zero
    have h₁ := congrArg d ((div_eq_iff hy').mp he)
    rw [Derivation.leibniz, show d (incl k x) = 0 from hd x,
      show d (incl k y) = 0 from hd y, smul_zero, zero_add] at h₁
    exact (isUnit_iff_ne_zero.mpr hy').smul_eq_zero.mp h₁.symm
  have he : Algebra.EssFiniteType K (Fr k) := Algebra.EssFiniteType.of_comp k K (Fr k)
  exact Algebra.FormallyUnramified.finite_of_free K (Fr k)

lemma atFiber (F : Fin 2 → Plane k) (w : Fin 2 → k) (i : Fin 2) :
    Ideal.Quotient.mk (fib F w) (F i) =
      Ideal.Quotient.mk (fib F w) (C (w i)) := by
  apply Ideal.Quotient.eq.mpr
  exact Ideal.subset_span (Set.mem_range_self i)

lemma unramFiber (F : Fin 2 → Plane k) (hu : IsUnit (jac F)) (w : Fin 2 → k) :
    Algebra.FormallyUnramified k (Plane k ⧸ fib F w) := by
  let f := Ideal.Quotient.mk (fib F w)
  let d := KaehlerDifferential.D k (Plane k ⧸ fib F w)
  have hc (c : k) : d (f (C c)) = 0 := d.map_algebraMap c
  have hf (i : Fin 2) : d (f (F i)) = 0 := by
    rw [show f (F i) = f (C (w i)) from atFiber F w i]
    exact hc _
  apply dTrivial
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact dVanish (R := k) F hu f hc hf p

lemma geometric [IsAlgClosed k] (I : Ideal (Plane k))
    [Algebra.FormallyUnramified k (Plane k ⧸ I)] :
    (zeroLocus k I).Finite ∧ Module.finrank k (Plane k ⧸ I) = (zeroLocus k I).ncard := by
  classical
  let B := Plane k ⧸ I
  have hf : Module.Finite k B := Algebra.FormallyUnramified.finite_of_free k B
  let S := zeroLocus k I
  let e : S → B →ₐ[k] k := fun a =>
    Ideal.Quotient.liftₐ I (aeval a.val) (mem_zeroLocus_iff.mp a.property)
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    funext i
    have hh := DFunLike.congr_fun h (Ideal.Quotient.mk I (X i))
    change aeval a.val (X i) = aeval b.val (X i) at hh
    simpa using hh
  have fs : Finite S := Finite.of_injective e he
  let := Fintype.ofFinite S
  refine ⟨Set.toFinite S, le_antisymm ?_ ?_⟩
  · let T : B →ₗ[k] (S → k) := LinearMap.pi fun a => (e a).toLinearMap
    have ht : Function.Injective T := by
      apply (injective_iff_map_eq_zero T).mpr
      intro x hx
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hr : I.IsRadical := (Ideal.isRadical_iff_quotient_reduced I).mpr
        (Algebra.FormallyUnramified.isReduced_of_field k B)
      rw [← hr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := k)]
      apply mem_vanishingIdeal_iff.mpr
      intro a ha
      exact congrFun hx ⟨a,ha⟩
    have h := LinearMap.finrank_le_finrank_of_injective ht
    rw [Module.finrank_pi] at h
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact h
  · have h := (Nat.card_le_card_of_injective e he).trans (card_algHom_le_finrank k B k)
    simpa only [Nat.card_coe_set_eq] using h

lemma fiberPoints (F : Fin 2 → Plane k) (w : Fin 2 → k) :
    zeroLocus k (fib F w) = {a : Fin 2 → k | (fun i => eval a (F i)) = w} := by
  ext a
  rw [mem_zeroLocus_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    funext i
    have h' := h (F i - C (w i)) (Ideal.subset_span (Set.mem_range_self i))
    simpa [aeval_eq_eval, sub_eq_zero] using h'
  · intro h p hp
    have hle : fib F w ≤ RingHom.ker (eval a) := by
      rw [fib, Ideal.span_le]
      rintro _ ⟨i,rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, eval_C, sub_eq_zero]
      exact congrFun h i
    rw [aeval_eq_eval]
    exact hle hp

lemma fiberSubst (F : Fin 2 → Plane k) (w : Fin 2 → k) (p : Plane k) :
    Ideal.Quotient.mk (fib F w) (bind₁ F p) =
    Ideal.Quotient.mk (fib F w) (C (eval w p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [hp, atFiber]

-- The chain rule and total degree argument are adapted from the verified
-- PlanarJacobian.RedLinearProjectionSeparatesSheets.FieldBase.
theorem gi_chain (F : Fin 2 → Plane k) (P : Plane k) (i : Fin 2) :
    pderiv i (bind₁ F P) = pderiv i (F 0) * bind₁ F (pderiv 0 P) +
      pderiv i (F 1) * bind₁ F (pderiv 1 P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp => fin_cases j <;> simp [hp] <;> ring

private lemma gi_drop {p : Plane k} {i : Fin 2} (hn : pderiv i p ≠ 0) :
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

def jet : List (Fin 2) → Plane k → Plane k
  | [], p => p
  | j :: t, p => jet t (pderiv j p)

lemma zero_of_jets [CharZero k] (w : Fin 2 → k) (p : Plane k)
    (h : ∀ t, eval w (jet t p) = 0) : p = 0 := by
  classical
  induction p using (measure (fun t : Plane k => t.totalDegree)).wf.induction with
  | h p ih =>
    have hz (i : Fin 2) : pderiv i p = 0 := by
      by_contra hn
      exact hn (ih _ (gi_drop hn) fun t => h (i :: t))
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
    have h0 : eval w p = 0 := h []
    rw [he, eval_C] at h0
    exact he.trans (by rw [h0, map_zero])

-- Inverse Jacobian vector fields lift the coordinate derivations.
def liftD (F : Fin 2 → Plane k) (r : Plane k) (j : Fin 2) : Plane k →+ Plane k where
  toFun p := if j = 0 then
    r * (pderiv 1 (F 1) * pderiv 0 p - pderiv 0 (F 1) * pderiv 1 p)
    else r * (pderiv 0 (F 0) * pderiv 1 p - pderiv 1 (F 0) * pderiv 0 p)
  map_zero' := by simp
  map_add' := by intros; split <;> simp only [map_add] <;> ring

lemma liftD_mul (F : Fin 2 → Plane k) (r : Plane k) (j : Fin 2) (p q : Plane k) :
    liftD F r j (p * q) = liftD F r j p * q + p * liftD F r j q := by
  fin_cases j <;> simp [liftD] <;> ring

lemma liftD_bind (F : Fin 2 → Plane k) (r : Plane k) (hr : r * jac F = 1)
    (j : Fin 2) (p : Plane k) :
    liftD F r j (bind₁ F p) = bind₁ F (pderiv j p) := by
  unfold jac at hr
  fin_cases j <;> simp [liftD, gi_chain]
  · linear_combination bind₁ F (pderiv 0 p) * hr
  · linear_combination bind₁ F (pderiv 1 p) * hr

def iterateD (F : Fin 2 → Plane k) (r : Plane k) :
    List (Fin 2) → Plane k →+ Plane k
  | [] => AddMonoidHom.id _
  | j :: t => (iterateD F r t).comp (liftD F r j)

-- In the product rule all terms differentiating b disappear on the fiber,
-- provided the lower order derivatives of p vanish there.
lemma leadingTerm (F : Fin 2 → Plane k) (r : Plane k) (hr : r * jac F = 1)
    (w : Fin 2 → k) (l : List (Fin 2)) (p b : Plane k)
    (h : ∀ t : List (Fin 2), t.length < l.length → eval w (jet t p) = 0) :
    Ideal.Quotient.mk (fib F w) (iterateD F r l (bind₁ F p * b)) =
    eval w (jet l p) • Ideal.Quotient.mk (fib F w) b := by
  induction l generalizing p b with
  | nil =>
    rw [iterateD, AddMonoidHom.id_apply, map_mul, fiberSubst, jet]
    exact (Algebra.smul_def (eval w p) (Ideal.Quotient.mk (fib F w) b)).symm
  | cons j l ih =>
    have h₁ (t : List (Fin 2)) (ht : t.length < l.length) :
        eval w (jet t (pderiv j p)) = 0 :=
      h (j :: t) (Nat.succ_lt_succ ht)
    have h₂ (t : List (Fin 2)) (ht : t.length < l.length) :
        eval w (jet t p) = 0 := h t (Nat.lt_succ_of_lt ht)
    rw [iterateD, AddMonoidHom.comp_apply, liftD_mul, liftD_bind F r hr, map_add, map_add,
      ih _ _ h₁, ih _ _ h₂, h l (Nat.lt_succ_self _), zero_smul, add_zero, jet]

variable {ι : Type*} [Fintype ι]

lemma noPolyRelation [CharZero k] (F : Fin 2 → Plane k) (hu : IsUnit (jac F))
    (w : Fin 2 → k) (b : ι → Plane k)
    (hb : LinearIndependent k (fun i => Ideal.Quotient.mk (fib F w) (b i)))
    (P : ι → Plane k) (h : ∑ i, bind₁ F (P i) * b i = 0) : ∀ i, P i = 0 := by
  classical
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv'.mp hu
  have vanish (n : ℕ) : ∀ l : List (Fin 2), l.length = n →
      ∀ i, eval w (jet l (P i)) = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l hl
      apply Fintype.linearIndependent_iff.mp hb (fun i => eval w (jet l (P i)))
      have ht := congrArg (iterateD F r l) h
      have ht' := congrArg (Ideal.Quotient.mk (fib F w)) ht
      simp only [map_sum, map_zero] at ht'
      refine Eq.trans (Finset.sum_congr rfl ?_) ht'
      intro i _
      apply (leadingTerm F r hr w l (P i) (b i) ?_).symm
      intro t hlt
      exact ih t.length (hl ▸ hlt) t rfl i
  exact fun i => zero_of_jets w (P i) fun l => vanish l.length l rfl i

lemma asFraction (F : Fin 2 → Plane k) (c : fieldGen F) :
    ∃ a b : Plane k, incl k (bind₁ F b) ≠ 0 ∧
      incl k (bind₁ F a) = (c : Fr k) * incl k (bind₁ F b) := by
  have he (p : Plane k) :
      aeval (fun i => incl k (F i)) p = incl k (bind₁ F p) := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C, bind₁_C_right]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp [hp]
  obtain ⟨a,b,h⟩ :=
    (IntermediateField.mem_adjoin_range_iff k (fun i => incl k (F i)) c.val).mp c.property
  rw [he, he] at h
  by_cases hb : incl k (bind₁ F b) = 0
  · rw [hb, div_zero] at h
    exact ⟨0,1,by simp,by simp [h]⟩
  exact ⟨a,b,hb,((eq_div_iff hb).mp h).symm⟩

lemma clearDenominators (F : Fin 2 → Plane k) (c : ι → fieldGen F) :
    ∃ (d : Fr k) (P : ι → Plane k), d ≠ 0 ∧
      ∀ i, incl k (bind₁ F (P i)) = (c i : Fr k) * d := by
  classical
  choose a b hb ha using fun i => asFraction F (c i)
  refine ⟨∏ i, incl k (bind₁ F (b i)), fun i => a i * ∏ j ∈ Finset.univ.erase i, b j,
    Finset.prod_ne_zero_iff.mpr (fun i _ => hb i), ?_⟩
  intro i
  rw [map_mul, map_mul, ha, mul_assoc, map_prod, map_prod,
    Finset.mul_prod_erase _ (fun i => incl k (bind₁ F (b i))) (Finset.mem_univ i)]

lemma liftedIndependent [CharZero k] (F : Fin 2 → Plane k) (hu : IsUnit (jac F))
    (w : Fin 2 → k) (b : ι → Plane k)
    (hb : LinearIndependent k (fun i => Ideal.Quotient.mk (fib F w) (b i))) :
    LinearIndependent (fieldGen F) (fun i => incl k (b i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨d,P,hd,hP⟩ := clearDenominators F c
  have h : ∑ i, bind₁ F (P i) * b i = 0 := by
    apply IsFractionRing.injective (Plane k) (Fr k)
    rw [map_sum, map_zero]
    calc
      _ = d * ∑ i, c i • incl k (b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hP]
        change (c i : Fr k) * d * incl k (b i) = d * ((c i : Fr k) * incl k (b i))
        ring
      _ = 0 := by rw [hc, mul_zero]
  intro i
  have hz := hP i
  rw [noPolyRelation F hu w b hb P h i, map_zero, map_zero] at hz
  exact Subtype.ext ((mul_eq_zero.mp hz.symm).resolve_right hd)

lemma rankBound [CharZero k] (F : Fin 2 → Plane k) (hu : IsUnit (jac F))
    (w : Fin 2 → k) [FiniteDimensional k (Plane k ⧸ fib F w)] :
    Module.finrank k (Plane k ⧸ fib F w) ≤ Module.finrank (fieldGen F) (Fr k) := by
  classical
  have hf := genericFinite F hu
  let v := Module.finBasis k (Plane k ⧸ fib F w)
  choose b hb using fun i => Ideal.Quotient.mk_surjective (v i)
  have h : LinearIndependent k (fun i => Ideal.Quotient.mk (fib F w) (b i)) := by
    simp only [hb]
    exact v.linearIndependent
  simpa only [Fintype.card_fin] using (liftedIndependent F hu w b h).fintype_card_le_finrank

end
end PJLength

theorem Conjectures.PlanarJacobian.AuditFiberAlgebraLength : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k] [IsAlgClosed k],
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
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) → ∀ w : Fin 2 → k,
    let I : Ideal A := Ideal.span (Set.range (fun i => F i - MvPolynomial.C (w i)))
    let S := {a : Fin 2 → k | Ev F a = w}
    FiniteDimensional (fieldOf F) L ∧ FiniteDimensional k (A ⧸ I) ∧ S.Finite ∧
      Module.finrank k (A ⧸ I) = S.ncard ∧ S.ncard ≤ Module.finrank (fieldOf F) L) := by
  classical
  intro k _ _ _ A X J Inv Ev L fieldOf F hu w I S
  have hU := PJLength.unramFiber F hu w
  have hB : FiniteDimensional k (PJLength.Plane k ⧸ PJLength.fib F w) :=
    Algebra.FormallyUnramified.finite_of_free k _
  obtain ⟨hs, he⟩ := PJLength.geometric (PJLength.fib F w)
  rw [PJLength.fiberPoints] at hs he
  refine ⟨PJLength.genericFinite F hu, hB, hs, he, ?_⟩
  exact le_trans he.ge (PJLength.rankBound F hu w)
