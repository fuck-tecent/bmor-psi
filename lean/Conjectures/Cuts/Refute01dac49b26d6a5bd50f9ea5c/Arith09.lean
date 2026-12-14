import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith01
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior029
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior030
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior101
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior106
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Valuation.ValuationSubring
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith04
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith06
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith08
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior013

-- Section Jac63
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Module Filter OAI.NumberTheory.Transcendence.Arith
def BoundedDegreeJacobianBound : Prop :=
  ∀ {ι K : Type} {F : ι → Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {eval : K → ∀ i, F i} (_heval : IsEval u eval)
    (_hdeg : ∃ r, ∀ i, Module.finrank ℚ (F i) ≤ r)
    {H : ι → ℝ} (_hlim : Tendsto H u atTop)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height (eval x i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I] (b : Basis I K Ω[K⁄ℚ])
    {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (F i) → A,
    (∑ᶠ v : Place (F i), v.weight *
      (Real.log (v.abv (eval (J (sel v)) i)) -
        penalty v (fun j => eval (f (sel v) j) i))) ≤
      Real.log |NumberField.discr (F i)| / Module.finrank ℚ (F i) + ε * H i

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

end
-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.MarkedPrimes
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Module

variable {K : Type} [Field K] [NumberField K]
variable {I : Type}

def Marks (r : ℕ) (x : I → K) : Prop :=
  ∀ v : FinPlace K,
    (v.abv r = 1 ∧ ∀ i, x i ≠ 0 → v.abv (x i) = 1) ∨
    v.abv r = (v.resPrime.val : ℝ)⁻¹

private lemma abv_one (v : FinPlace K) {n : ℕ} (h : ¬ v.resPrime.val ∣ n) :
    v.abv n = 1 := by
  refine le_antisymm (v.isNonarchimedean.apply_natCast_le_one (map_zero_le v.abv 1) (map_one v.abv))
    (le_of_not_gt fun hv => h ?_)
  rw [← v.natCast_mem, ← v.abv_lt_one_iff, NumberField.RingOfIntegers.coe_eq_algebraMap,
    map_natCast]
  exact hv

private lemma marks_of_denom {x : I → K} {D : ℕ} (hd : 0 < D)
    (h : ∀ j, IsIntegral ℤ (D * Sum.elim x (fun i => (x i)⁻¹) j)) :
    Marks (∏ p ∈ D.primeFactors, p) x := by
  intro v
  by_cases hv : v.resPrime.val ∣ D
  · right
    rw [Nat.cast_prod, map_prod]
    rw [Finset.prod_eq_single_of_mem _ (Nat.mem_primeFactors.mpr
      ⟨v.resPrime.property, hv, hd.ne'⟩)]
    · exact v.abv_resPrime
    · intro q hq hne
      exact abv_one v fun e => hne ((Nat.prime_dvd_prime_iff_eq v.resPrime.property
        (Nat.prime_of_mem_primeFactors hq)).mp e).symm
  left
  refine ⟨abv_one v (fun e => hv (dvd_trans e (Nat.prod_primeFactors_dvd D))), ?_⟩
  intro i hi
  have h' j := (FinPlace.isIntegral_iff _).mp (h j) v
  simp only [map_mul, abv_one v hv, one_mul] at h'
  refine le_antisymm (h' (.inl i)) ?_
  have h'' : v.abv ((x i)⁻¹) ≤ 1 := h' (.inr i)
  rwa [map_inv₀, inv_le_one_iff₀, or_iff_right (v.abv.pos hi).not_ge] at h''

lemma exists_marker [Fintype I] (x : I → K) :
    ∃ r, 0 < r ∧ Marks r x ∧
      height (r : K) ≤ finrank ℚ K * (2 * ∑ i, height (x i)) := by
  let y := Sum.elim x (fun i => (x i)⁻¹)
  obtain ⟨D, hd, hd₁, hd₂⟩ := Place.exists_denominator y (Set.finite_range _)
  let r := ∏ p ∈ D.primeFactors, p
  have hr : 0 < r := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd D) hd
  refine ⟨r, hr, marks_of_denom hd hd₂, ?_⟩
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
  have hr₂ : (r : ℝ) ≤ D :=
    Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd D))
  rw [← Int.cast_natCast r, height_intCast, Int.norm_natCast, max_eq_right hr₁]
  refine ((Real.log_le_iff_le_exp (zero_lt_one.trans_le hr₁)).mpr (hr₂.trans hd₁)).trans ?_
  rw [← div_le_iff₀' (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := K))),
    ← affineHeight_eq (Set.finite_range _)]
  refine (affineHeight_le_sum y).trans_eq ?_
  rw [Fintype.sum_sum_type, two_mul]
  simp only [y, Sum.elim_inl, Sum.elim_inr, height_inv]

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateSequences
section
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Filter

def tests {G I K : Type} [Sub K] (x : G → I → K) :
    G × I ⊕ G × G × I → K
  | .inl (g, j) => x g j
  | .inr (g, h, j) => x g j - x h j

variable {ι K : Type} [Field K] {F : ι → Type} [∀ i, Field (F i)]

structure Witness (u : Ultrafilter ι) (eval : K → ∀ i, F i) (H : ι → ℝ)
    {I : Type} (x : I → K) where
  N : ι → Type
  [fieldN : ∀ i, Field (N i)]
  [nfN : ∀ i, NumberField (N i)]
  G : Type
  [group : Group G]
  [fin : Fintype G]
  emb : G → ∀ i, F i →+* N i
  r : ι → ℕ
  r_pos (i) : 0 < r i
  marks (i) : Marks (r i) (tests (fun g j => emb g i (eval (x j) i)))
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  φ : E →+* Ultrafield u N
  small (z : E) : ∃ C, ∀ᶠ i in u, height ((φ z).rep i) ≤ C * H i
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  rep_θ (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = φ (θ g z)
  rel_inv (g z) : (∀ h : G, (∀ y, h • θ g y = θ g y) → h • z = z) →
    ∃ a : ∀ i, F i, Ultrafield.mk (fun i => emb g i (a i)) = φ z
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)
  rat (z : L) : ∃ q : ι → ℚ, Ultrafield.mk (fun i => (q i : N i)) = φ (algebraMap L E z)
  t : L
  marker : Ultrafield.mk (fun i => (r i : N i)) = φ (algebraMap L E t)

namespace Witness
instance {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {I : Type} {x : I → K} (w : Witness u eval H x) : ∀ i, Field (w.N i) := w.fieldN
instance {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {I : Type} {x : I → K} (w : Witness u eval H x) : ∀ i, NumberField (w.N i) := w.nfN
instance {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {I : Type} {x : I → K} (w : Witness u eval H x) : Group w.G := w.group
instance {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {I : Type} {x : I → K} (w : Witness u eval H x) : Fintype w.G := w.fin
instance {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {I : Type} {x : I → K} (w : Witness u eval H x) : Field w.E := w.fieldE
instance {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {I : Type} {x : I → K} (w : Witness u eval H x) : CharZero w.E := w.charE
instance {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {I : Type} {x : I → K} (w : Witness u eval H x) : Algebra.EssFiniteType ℚ w.E := w.fgE
instance {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {I : Type} {x : I → K} (w : Witness u eval H x) : MulSemiringAction w.G w.E := w.act
instance {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {I : Type} {x : I → K} (w : Witness u eval H x) : Field w.L := w.fieldL
instance {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {I : Type} {x : I → K} (w : Witness u eval H x) : CharZero w.L := w.charL
instance {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {I : Type} {x : I → K} (w : Witness u eval H x) : Algebra w.L w.E := w.alg
instance {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {I : Type} {x : I → K} (w : Witness u eval H x) : FiniteDimensional w.L w.E := w.finite

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Module

section Closure

open IntermediateField

variable (F : Type) [Field F] [NumberField F]

private lemma bound_closure :
    finrank ℚ (normalClosure ℚ F ℂ) ≤ finrank ℚ F ^ finrank ℚ F := by
  have hr (σ : F →ₐ[ℚ] ℂ) : finrank ℚ σ.fieldRange = finrank ℚ F :=
    (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finrank_eq.symm
  have hi : normalClosure ℚ F ℂ =
      ⨆ σ ∈ Finset.univ, (σ : F →ₐ[ℚ] ℂ).fieldRange := by
    simp [normalClosure]
  rw [hi]
  simpa only [hr, Finset.prod_const, Finset.card_univ, AlgHom.card] using
    OAI.NumberTheory.Transcendence.Arith.finrank_iSup_le Finset.univ (fun σ : F →ₐ[ℚ] ℂ => σ.fieldRange)

structure Closure where
  N : Type
  [field : Field N]
  [nf : NumberField N]
  [galois : IsGalois ℚ N]
  emb : F →+* N
  bound : finrank ℚ N ≤ finrank ℚ F ^ finrank ℚ F

instance {A : Type} [Field A] [NumberField A] (w : Closure A) : Field w.N := w.field
instance {A : Type} [Field A] [NumberField A] (w : Closure A) : NumberField w.N := w.nf
instance {A : Type} [Field A] [NumberField A] (w : Closure A) : IsGalois ℚ w.N := w.galois

lemma exists_closure : Nonempty (Closure F) := by
  let N := normalClosure ℚ F ℂ
  let σ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : IsNormalClosure ℚ F N :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have hn : Normal ℚ N := IsNormalClosure.normal (K := F)
  have := NumberField.of_module_finite ℚ (↥N)
  exact ⟨{
    N := N
    galois := { to_normal := hn }
    emb :=
      (σ.codRestrict N.toSubalgebra (fun x => σ.fieldRange_le_normalClosure ⟨x, rfl⟩)).toRingHom
    bound := bound_closure F
  }⟩

end Closure

variable {ι : Type} (u : Ultrafilter ι) (N : ι → Type)
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]

structure Symmetry where
  G : Type
  [group : Group G]
  [fin : Fintype G]
  [act : MulSemiringAction G (Ultrafield u N)]
  rep : G → ∀ i, N i →+* N i
  smul_mk (g : G) (x) : g • (Ultrafield.mk x : (Ultrafield u N)) = Ultrafield.mk (fun i => rep g i (x i))
  inv {F : ι → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)] (e : ∀ i, F i →+* N i)
    (x : (Ultrafield u N)) :
    (∀ g : G, (∀ a : Ultrafield u F, g • Ultrafield.map e a = Ultrafield.map e a) → g • x = x) →
    x ∈ Set.range (Ultrafield.map e)

instance {u : Ultrafilter ι} {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)] (w : Symmetry u N) : Group w.G := w.group
instance {u : Ultrafilter ι} {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)] (w : Symmetry u N) : Fintype w.G := w.fin
instance {u : Ultrafilter ι} {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)] (w : Symmetry u N) : MulSemiringAction w.G (Ultrafield u N) := w.act

noncomputable section

private abbrev galPi := ∀ i, N i ≃ₐ[ℚ] N i

private def pointwise (f : (galPi N)) : (Ultrafield u N) →+* (Ultrafield u N) :=
  Ultrafield.map fun i => (f i).toAlgHom.toRingHom

private def hom : (galPi N) →* ((Ultrafield u N) ≃+* (Ultrafield u N)) :=
  letI : MulSemiringAction (galPi N) (Ultrafield u N) := {
    smul := fun f => pointwise u N f
    one_smul := by
      rintro x
      obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
      change pointwise _ _ 1 _ = _
      rw [pointwise, Ultrafield.map_mk]
      rfl
    mul_smul := by
      intro f g x
      obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
      change pointwise u N _ _ = pointwise u N f (pointwise u N g _)
      simp only [pointwise, Ultrafield.map_mk]
      rfl
    smul_zero := fun f => map_zero (pointwise u N f)
    smul_add := fun f => map_add (pointwise u N f)
    smul_one := fun f => map_one (pointwise u N f)
    smul_mul := fun f => map_mul (pointwise u N f)
  }
  MulSemiringAction.toRingAut (galPi N) _

private lemma hom_apply (f : (galPi N)) (x) :
    hom u N f (Ultrafield.mk x) = Ultrafield.mk (fun i => f i (x i)) :=
  Ultrafield.map_mk _ _

private lemma hom_congr {f g : (galPi N)} (h : ∀ᶠ i in u, f i = g i) :
    hom u N f = hom u N g := by
  ext x
  obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
  rw [hom_apply, hom_apply]
  exact Ultrafield.mk_eq_mk.mpr (h.mono fun i hi => by rw [hi])

variable [∀ i, IsGalois ℚ (N i)]

private lemma finite_range {r : ℕ} (hr : ∀ i, finrank ℚ (N i) ≤ r) : Finite (MonoidHom.range (hom u N)) := by
  by_contra! h
  let a (k : Fin (r + 1)) : (MonoidHom.range (hom u N)) := Infinite.natEmbedding _ k
  choose f hf using fun k => (a k).property
  have : ∀ᶠ i in u, Function.Injective (fun k => f k i) := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    by_cases he : k = l
    · exact .of_forall fun _ _ => he
    have hn : ¬ ∀ᶠ i in u, f k i = f l i := by
      intro h
      have hm := hom_congr u N h
      rw [hf, hf] at hm
      exact he (Fin.ext ((Infinite.natEmbedding _).injective (Subtype.ext hm)))
    rw [not_eventually, Ultrafilter.frequently_iff_eventually] at hn
    exact hn.mono fun _ h e => False.elim (h e)
  obtain ⟨i, hi⟩ := this.exists
  have h := Nat.card_le_card_of_injective _ hi
  rw [IsGalois.card_aut_eq_finrank, Nat.card_fin] at h
  exact (Nat.not_succ_le_self _ (h.trans (hr i)))

private lemma test_fixing {K F : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field F] [CharZero F] (e : F →+* K) (x : K) :
    ∃ σ : K ≃ₐ[ℚ] K, ∃ y, (∀ z, σ (e z) = e z) ∧ (σ x = x → e y = x) := by
  let T := e.toRatAlgHom.fieldRange
  by_cases hx : x ∈ T
  · obtain ⟨y, hy⟩ := hx
    exact ⟨1, y, fun _ => rfl, fun _ => hy⟩
  rw [← IsGalois.fixedField_fixingSubgroup T] at hx
  change ¬ ∀ σ : T.fixingSubgroup, σ.val x = x at hx
  obtain ⟨σ, hσ⟩ := not_forall.mp hx
  exact ⟨σ, 0, fun z => (T.mem_fixingSubgroup_iff _).mp σ.property _ ⟨z, rfl⟩,
    fun h => False.elim (hσ h)⟩

lemma exists_symmetry {r : ℕ} (hr : ∀ i, finrank ℚ (N i) ≤ r) :
    Nonempty (Symmetry u N) := by
  have := finite_range u N hr
  choose f hf using fun g : (MonoidHom.range (hom u N)) => g.property
  refine ⟨{
    G := (MonoidHom.range (hom u N))
    fin := Fintype.ofFinite _
    rep := fun g i => (f g i).toAlgHom.toRingHom
    smul_mk := ?_
    inv := ?_
  }⟩
  · intro g x
    change g.val _ = _
    rw [← hf, hom_apply]
    rfl
  · intro F _ _ e x h
    obtain ⟨x, rfl⟩ := Ultrafield.mk_surjective x
    choose σ y hσ hy using fun i => test_fixing (e i) (x i)
    have hx : hom u N σ (Ultrafield.mk x) = Ultrafield.mk x := by
      refine h ⟨hom u N σ, σ, rfl⟩ (fun a => ?_)
      change hom u N σ _ = _
      obtain ⟨a, rfl⟩ := Ultrafield.mk_surjective a
      simp only [Ultrafield.map_mk, hom_apply, hσ]
    rw [hom_apply, Ultrafield.mk_eq_mk] at hx
    refine ⟨Ultrafield.mk y, ?_⟩
    rw [Ultrafield.map_mk, Ultrafield.mk_eq_mk]
    exact hx.mono hy

end

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Ultrafield

open Filter OAI.NumberTheory.Transcendence.Arith

variable {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, CharZero (F i)]

private def cheap (H : ι → ℝ) (x : Ultrafield u F) : Prop :=
  ∃ C, ∀ᶠ i in u, height (x.rep i) ≤ C * H i

variable {H : ι → ℝ}

private lemma cheap_mk (a : ∀ i, F i) :
    cheap H (mk (u := u) a) ↔ ∃ C, ∀ᶠ i in u, height (a i) ≤ C * H i :=
  exists_congr fun _ => eventually_congr ((eventually_rep_mk u a).mono fun _ h => by rw [h])

variable [∀ i, Algebra.IsAlgebraic ℚ (F i)]

section

def bddHeight (h : Tendsto H u atTop) : Subfield (Ultrafield u F) :=
  { add_mem' := by
      rintro a b ⟨C, ha⟩ ⟨D, hb⟩
      rw [← mk_rep a, ← mk_rep b, ← map_add]
      refine (cheap_mk _).mpr ⟨1 + (C + D), ?_⟩
      filter_upwards [ha, hb, h.eventually (eventually_ge_atTop (Real.log 2))] with i hai hbi hi
      rw [add_mul, one_mul, add_mul]
      exact (height_add_le ..).trans (add_le_add hi (add_le_add hai hbi))
    carrier := {x | cheap H x}
    zero_mem' := by
      rw [← map_zero mk]
      exact (cheap_mk _).mpr ⟨0, .of_forall fun _ => by simp⟩
    one_mem' := by
      rw [← map_one mk]
      exact (cheap_mk _).mpr ⟨0, .of_forall fun _ => by simp⟩
    neg_mem' := by
      rintro a ⟨C, ha⟩
      rw [← mk_rep a, ← map_neg]
      exact (cheap_mk _).mpr ⟨C, by simpa only [Pi.neg_apply, height_neg]⟩
    inv_mem' := by
      rintro a ⟨C, ha⟩
      rw [← mk_rep a, ← mk_inv]
      exact (cheap_mk _).mpr ⟨C, by simpa only [Pi.inv_apply, height_inv]⟩
    mul_mem' := by
      rintro a b ⟨C, ha⟩ ⟨D, hb⟩
      rw [← mk_rep a, ← mk_rep b, ← map_mul]
      refine (cheap_mk _).mpr ⟨C + D, ?_⟩
      filter_upwards [ha, hb] with i hai hbi
      rw [add_mul]
      exact (height_mul_le ..).trans (add_le_add hai hbi) }

lemma mem_bddHeight {h : Tendsto H u atTop} {x : Ultrafield u F} :
    x ∈ bddHeight h ↔ ∃ C, ∀ᶠ i in u, height (x.rep i) ≤ C * H i :=
  Iff.rfl

lemma mk_mem_bddHeight {h : Tendsto H u atTop} {a : ∀ i, F i} :
    mk a ∈ bddHeight h ↔ ∃ C, ∀ᶠ i in u, height (a i) ≤ C * H i :=
  cheap_mk _

end

end OAI.NumberTheory.Vojta.Geometry.Ultrafield
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.WitnessExistence
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

section Stable

open IntermediateField

private lemma stable {U G : Type} [Field U] [CharZero U] [Group G] [Finite G]
    [MulSemiringAction G U] (θ : G → K →+* U)
    (hθ : ∀ g h x, g • θ h x = θ (g * h) x)
    (r : U) (hr : ∀ g : G, g • r = r)
    (B : Subfield U) (hθB : ∀ g x, θ g x ∈ B) (hrB : r ∈ B) :
    ∃ E : Subfield U, Algebra.EssFiniteType ℚ E ∧ IsInvariantSubfield G E ∧
      (∀ g x, θ g x ∈ E) ∧ r ∈ E ∧ E ≤ B := by
  let σ g := (θ g).toRatAlgHom
  let F := (⨆ g, (σ g).fieldRange) ⊔ adjoin ℚ {r}
  have hfg : F.FG := by
    refine fg_sup (fg_iSup fun g => ?_) (fg_adjoin_of_finite (Set.finite_singleton r))
    rw [← essFiniteType_iff]
    let e : K ≃ₐ[ℚ] (σ g).fieldRange := AlgEquiv.ofInjectiveField (σ g)
    exact Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective
  let E := F.toSubfield
  have hθE g x : θ g x ∈ E := by
    have : (σ g).fieldRange ≤ F := (le_iSup (fun g => (σ g).fieldRange) g).trans le_sup_left
    exact this ⟨x, rfl⟩
  have hrE : r ∈ E := by
    have : adjoin ℚ {r} ≤ F := le_sup_right
    exact this (subset_adjoin _ _ rfl)
  have least (C : Subfield U) (h : ∀ g x, θ g x ∈ C) (hc : r ∈ C) : E ≤ C := by
    have hq (q : ℚ) : algebraMap ℚ U q ∈ C := by
      change (q : U) ∈ C
      rw [← map_ratCast C.subtype]
      exact (q : C).property
    change F ≤ C.toIntermediateField hq
    refine sup_le (iSup_le fun g => ?_)
      (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hc))
    rintro _ ⟨x, rfl⟩
    exact h _ _
  refine ⟨E, essFiniteType_iff.mpr hfg, ⟨?_⟩, hθE, hrE, least B hθB hrB⟩
  intro g y hy
  refine least (E.comap (MulSemiringAction.toRingHom G U g)) ?_ ?_ hy
  · intro h x
    change g • θ h x ∈ E
    rw [hθ]
    apply hθE
  · change g • r ∈ E
    rw [hr]
    exact hrE

end Stable

variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} {N : ι → Type}
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]

private lemma marking {G : Type} [Finite G] [Finite I] (x : ∀ i, G → I → N i)
    {h : Tendsto H u atTop}
    (hx : ∀ g j, Ultrafield.mk (fun i => x i g j) ∈ Ultrafield.bddHeight h)
    {d : ℕ} (hd : ∀ i, Module.finrank ℚ (N i) ≤ d) :
    ∃ r : ι → ℕ, (∀ i, 0 < r i) ∧ (∀ i, Marks (r i) (tests (x i))) ∧
      Ultrafield.mk (fun i => (r i : N i)) ∈ Ultrafield.bddHeight h := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite I
  have hb a : Ultrafield.mk (fun i => tests (x i) a) ∈ Ultrafield.bddHeight h := by
    rcases a with (⟨g, j⟩ | ⟨g, g', j⟩)
    · exact hx g j
    · change Ultrafield.mk ((fun i => x i g j) - fun i => x i g' j) ∈ _
      rw [map_sub]
      exact sub_mem (hx _ _) (hx _ _)
  choose C hC using fun a => Ultrafield.mk_mem_bddHeight.mp (hb a)
  choose r hr hm hh using fun i => exists_marker (tests (x i))
  refine ⟨r, hr, hm, Ultrafield.mk_mem_bddHeight.mpr ⟨d * (2 * ∑ a, C a), ?_⟩⟩
  filter_upwards [eventually_all.mpr hC] with i hi
  refine (hh i).trans ?_
  rw [mul_assoc, mul_assoc, Finset.sum_mul]
  refine mul_le_mul (Nat.cast_le.mpr (hd i))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hi a) (by norm_num))
    ?_ (Nat.cast_nonneg _)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => height_nonneg _)

variable {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {eval : K → ∀ i, F i}

private noncomputable def ultrahom (heval : IsEval u eval) : K →+* Ultrafield u F where
  toFun x := Ultrafield.mk (eval x)
  map_one' := (Ultrafield.mk_eq_mk (y := 1) |>.mpr heval.one).trans (map_one _)
  map_zero' := Ultrafield.mk_eq_zero.mpr heval.zero
  map_add' x y :=
    (Ultrafield.mk_eq_mk (y := eval x + eval y) |>.mpr (heval.add x y)).trans (map_add ..)
  map_mul' x y :=
    (Ultrafield.mk_eq_mk (y := eval x * eval y) |>.mpr (heval.mul x y)).trans (map_mul ..)

variable (eval H)

private lemma of_data (x : I → K)
    (S : Symmetry u N) (h : Tendsto H u atTop)
    (θ : S.G → K →+* (Ultrafield u N)) (hθ : ∀ g h z, g • θ h z = θ (g * h) z)
    (hB : ∀ g z, θ g z ∈ Ultrafield.bddHeight h)
    (emb : S.G → ∀ i, F i →+* N i)
    (rep : ∀ g z, Ultrafield.mk (fun i => emb g i (eval z i)) = θ g z)
    (r : ι → ℕ) (r_pos : ∀ i, 0 < r i)
    (marks : ∀ i, Marks (r i) (tests (fun g j => emb g i (eval (x j) i))))
    (hrB : Ultrafield.mk (fun i => (r i : N i)) ∈ Ultrafield.bddHeight h) :
    Nonempty (Witness u eval H x) := by
  let t : (Ultrafield u N) := Ultrafield.mk (fun i => (r i : N i))
  have ht (g : S.G) : g • t = t := by simp only [t, S.smul_mk, map_natCast]
  obtain ⟨E, hfg, hact, hθE, htE, hE⟩ := stable θ hθ t ht _ hB hrB
  let L := FixedPoints.subfield S.G (↥E)
  refine ⟨{
    N := N
    G := S.G
    emb := emb
    r := r
    r_pos := r_pos
    marks := marks
    E := E
    φ := E.subtype
    small z := Ultrafield.mem_bddHeight.mp (hE z.property)
    θ g := (θ g).codRestrict E (hθE g)
    smul_θ g h z := Subtype.ext (hθ g h z)
    rep_θ := rep
    rel_inv := ?_
    L := L
    fixed z := ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
    rat := ?_
    t := ⟨⟨t, htE⟩, fun g => Subtype.ext (ht g)⟩
    marker := rfl
  }⟩
  · intro g z hz
    have hi (h : S.G) (hh : ∀ a : Ultrafield u F,
        h • Ultrafield.map (emb g) a = Ultrafield.map (emb g) a) : h • z.val = z.val := by
      refine congrArg Subtype.val (hz h fun y => Subtype.ext ?_)
      change h • θ g y = θ g y
      simpa only [Ultrafield.map_mk, rep] using hh (Ultrafield.mk (eval y))
    obtain ⟨a, ha⟩ := S.inv (emb g) z.val hi
    obtain ⟨b, rfl⟩ := Ultrafield.mk_surjective a
    exact ⟨b, (Ultrafield.map_mk _ _).symm.trans ha⟩
  · intro z
    obtain ⟨a, ha⟩ := S.inv (fun i => Rat.castHom (N i)) z.val.val
      (fun g _ => congrArg Subtype.val (z.property g))
    obtain ⟨q, rfl⟩ := Ultrafield.mk_surjective a
    exact ⟨q, (Ultrafield.map_mk _ _).symm.trans ha⟩

variable {eval H} [Finite I]

private lemma of_closure [∀ i, IsGalois ℚ (N i)] (e : ∀ i, F i →+* N i)
    {d : ℕ} (hd : ∀ i, Module.finrank ℚ (N i) ≤ d) (heval : IsEval u eval)
    (h : Tendsto H u atTop) (hb : ∀ z, ∃ C, ∀ᶠ i in u, height (eval z i) ≤ C * H i)
    (x : I → K) : Nonempty (Witness u eval H x) := by
  obtain ⟨S⟩ := exists_symmetry u N hd
  let θ₀ := (Ultrafield.map e).comp (ultrahom heval)
  let θ g := (MulSemiringAction.toRingHom S.G (Ultrafield u N) g).comp θ₀
  let emb g i := (S.rep g i).comp (e i)
  have rep (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = θ g z := by
    change _ = g • Ultrafield.map e (Ultrafield.mk (eval z))
    rw [Ultrafield.map_mk, S.smul_mk]
    rfl
  have hB (g z) : θ g z ∈ Ultrafield.bddHeight h := by
    simpa only [← rep, Ultrafield.mk_mem_bddHeight, height_map] using hb z
  obtain ⟨r, hr, hm, hrB⟩ := marking (fun i g j => emb g i (eval (x j) i))
    (fun g j => (rep g (x j)).symm ▸ hB g (x j)) hd
  exact of_data _ _ x S h θ (fun g k z => (mul_smul g k (θ₀ z)).symm)
    hB emb rep r hr hm hrB

lemma exists_witness (heval : IsEval u eval)
    (hd : ∃ d, ∀ i, Module.finrank ℚ (F i) ≤ d)
    (h : Tendsto H u atTop) (hb : ∀ z, ∃ C, ∀ᶠ i in u, height (eval z i) ≤ C * H i)
    (x : I → K) : Nonempty (Witness u eval H x) := by
  obtain ⟨d, hd⟩ := hd
  let c i := (exists_closure (F i)).some
  refine of_closure (fun i => (c i).emb) (d := d ^ d) (fun i => ?_) heval h hb x
  exact (c i).bound.trans <| (Nat.pow_le_pow_left (hd i) _).trans
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le (hd i)) (hd i))

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- Section Jac68
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GlobalCost
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Module Function OAI.NumberTheory.Transcendence.Arith

section Stage

variable {K I A : Type} [Field K] [NumberField K]

def price (v : Place K) (r : ℕ) (x : I → K) : ℝ :=
  min (ram v + penalty v x) |Real.log (v.abv r)|

lemma price_nonneg (v : Place K) (r : ℕ) (x : I → K) : 0 ≤ price v r x :=
  le_min (add_nonneg (ram_nonneg _) (penalty_nonneg _ _)) (abs_nonneg _)

private lemma price_support (r : ℕ) (x : Place K → I → K) :
    HasFiniteSupport (fun v => price v r (x v)) :=
  eventually_cofinite.mp <| (Place.eventually_log (r : K)).mono fun v hv =>
    le_antisymm ((min_le_right _ _).trans_eq (by rw [hv, abs_zero])) (price_nonneg _ _ _)

def income (f : A → I → K) (J : A → K) (sel : Place K → A) : ℝ :=
  ∑ᶠ v : Place K, v.weight * (Real.log (v.abv (J (sel v))) - penalty v (f (sel v)))

private def cost (r : ℕ) (f : A → I → K) (J : A → K) (sel : Place K → A) (v : Place K) : ℝ :=
  price v r (f (sel v)) - Real.log (v.abv (J (sel v)))

private lemma cost_le [Finite A] [Finite I] {N : Type} [Field N] [NumberField N]
    (e : K →+* N) (r : ℕ) (f : A → I → K) (hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (sel : Place K → A) :
    (∑ᶠ v : Place N, v.weight * cost r f J sel (v.comap e)) + income f J sel ≤
      Real.log |NumberField.discr K| / finrank ℚ K := by
  have hs : HasFiniteSupport (cost r f J sel) :=
    (price_support r (fun v => f (sel v))).sub (finiteSupport_log J sel)
  have hc : HasFiniteSupport (fun v : Place K => v.weight * cost r f J sel v) :=
    hs.mul_right _
  have hi : HasFiniteSupport (fun v : Place K =>
      v.weight * (Real.log (v.abv (J (sel v))) - penalty v (f (sel v)))) :=
    ((finiteSupport_log J sel).sub (finiteSupport_penalty hf sel)).mul_right _
  rw [Place.weighted_comap e hs, income, ← finsum_add_distrib hc hi]
  refine le_trans ?_ ram_sum_le
  refine finsum_le_finsum (hc.add hi) (finiteSupport_ram.mul_right _) ?_
  intro v
  dsimp only
  rw [← mul_add, cost, sub_add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (min_le_left _ _)) v.weight_pos.le

end Stage

namespace Witness

open MeasureTheory Topology
open ArithmeticLimit (Controlled)

variable {ι K I A : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)

abbrev Site := Σ i, Place (W.N i)

include W in
lemma eventual_eval_ne {y : K} (hy : y ≠ 0) :
    ∀ᶠ i in u, eval y i ≠ 0 := by
  have h : W.φ (W.θ 1 y) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr hy)
  rw [← W.rep_θ, Ultrafield.mk_ne_zero] at h
  exact h.mono fun _ hi => (map_ne_zero _).mp hi

variable [∀ i, NumberField (F i)]

def base (g : W.G) (z : W.Site) : Place (F z.1) :=
  z.2.comap (W.emb g z.1)

lemma abv_base (g : W.G) (z : W.Site) (y : F z.1) :
    (W.base g z).abv y = z.2.abv (W.emb g z.1 y) :=
  Place.abv_comap ..

variable {D : Type} (ℓ : ArithmeticLimit u H W.N W.φ)

def Pays (v : ℓ.V) (g : W.G) (y : D → K) (p : ℝ) : Prop :=
  Tendsto (fun z : W.Site =>
    price (W.base g z) (W.r z.1) (fun j => eval (y j) z.1) / ℓ.scl z)
    (ℓ.spot v) (𝓝 p)

variable (f : A → D → K) (J : A → K) (sel : ∀ i, Place (F i) → A)
  (g : W.G)

private def charge (z : W.Site) : ℝ :=
  cost (W.r z.1) (fun a j => eval (f a j) z.1)
    (fun a => eval (J a) z.1) (sel z.1) (W.base g z)

private lemma control [Fintype A] : Controlled u ℓ.ρ (W.charge f J sel g) := by
  unfold charge cost
  apply Controlled.sub
  · apply (ℓ.ctrl W.marker).mono
    refine .of_forall fun i v => ?_
    rw [abs_of_nonneg (price_nonneg _ _ _)]
    refine (min_le_right _ _).trans_eq ?_
    rw [abv_base, map_natCast]
  · simp_rw [abv_base]
    exact Controlled.select (fun a => ℓ.ctrl (W.rep_θ g (J a)))
      (fun z => sel z.1 (W.base g z))

private lemma charge_lim [Finite A] (v : ℓ.V) {c : ℝ}
    (hc : Tendsto (fun z => W.charge f J sel g z / ℓ.scl z) (ℓ.spot v) (𝓝 c)) :
    ∃ a, W.Pays ℓ v g (f a) (c + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
  have ha : ∃ a, ∀ᶠ z : W.Site in ℓ.spot v, sel z.1 (W.base g z) = a :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨a, ha⟩ := ha
  refine ⟨a, (hc.add (ℓ.val_lim v (W.rep_θ g (J a)))).congr' ?_⟩
  filter_upwards [ha] with z hz
  rw [charge, cost, hz, abv_base, sub_div, sub_add_cancel]

variable [Fintype A] [Finite D]

lemma negative (hf : ∀ a j, f a j ≠ 0)
    (h : Tendsto H u atTop) {ε : ℝ} (hε : 0 < ε)
    (bad : ∀ᶠ i in u, Real.log |NumberField.discr (F i)| / finrank ℚ (F i) + ε * H i <
      income (fun a j => eval (f a j) i) (fun a => eval (J a) i) (sel i)) :
    ∃ C, Integrable C ℓ.G.μ ∧ (∫ v, C v ∂ℓ.G.μ) < 0 ∧
      ∀ v, ∃ a, W.Pays ℓ v g (f a) (C v + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
  obtain ⟨C, hint, hspot, hglobal⟩ := ℓ.integral (W.control ℓ f J sel g)
  refine ⟨C, hint, ?_, fun v => W.charge_lim ℓ f J sel g v (hspot v)⟩
  have hne : ∀ᶠ i in u, ∀ a j, eval (f a j) i ≠ 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun j => W.eventual_eval_ne (hf a j)
  refine lt_of_le_of_lt ?_ (neg_lt_zero.mpr hε)
  apply le_of_tendsto hglobal
  filter_upwards [hne, bad, h.eventually (eventually_gt_atTop 0)] with i hi hb hpos
  rw [div_le_iff₀ hpos, neg_mul]
  have hcost := cost_le (W.emb g i) (W.r i) (fun a j => eval (f a j) i)
    hi (fun a => eval (J a) i) (sel i)
  exact (le_sub_iff_add_le.mpr hcost).trans <| by linarith only [hb]

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.LogDifferential.TangentExtension
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

variable (k K N : Type*) [Field k] [Field K] [Field N]
    [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]
    [Algebra.IsAlgebraic K N] [CharZero N]

lemma dual_ext {M : Type*} [AddCommGroup M] [Module N M] {f g : Ω[N⁄k] →ₗ[N] M}
    (h : ∀ x, f (dlog k (algebraMap K N x)) = g (dlog k (algebraMap K N x))) :
    f = g := by
  apply LinearMap.ext_on (span_dlog_of_algebraic k K N)
  rintro _ ⟨x, rfl⟩
  exact h x

open Module
omit [Algebra.IsAlgebraic K N] in
private theorem exists_dual (f : Dual K Ω[K⁄k]) :
    ∃ g : Dual N Ω[N⁄k], ∀ x, g (dlog k (algebraMap K N x)) =
      algebraMap K N (f (dlog k x)) := by
  obtain ⟨g, hg⟩ := exists_extend_dual N ((Algebra.linearMap K N).comp f)
  exact ⟨g, fun x => by rw [← map_dlog, hg]; rfl⟩

def extendDual : Dual K Ω[K⁄k] →ₗ[K] Dual N Ω[N⁄k] where
  toFun f := (exists_dual k K N f).choose
  map_add' f g := by
    apply dual_ext k K N
    intro x
    rw [(exists_dual k K N _).choose_spec]
    simp [LinearMap.add_apply, (exists_dual k K N _).choose_spec]
  map_smul' r f := by
    apply dual_ext k K N
    intro x
    rw [(exists_dual k K N _).choose_spec]
    simp [LinearMap.smul_apply, (exists_dual k K N _).choose_spec, Algebra.smul_def]

lemma extendDual_dlog (f : Dual K Ω[K⁄k]) (x : K) :
    extendDual k K N f (dlog k (algebraMap K N x)) = algebraMap K N (f (dlog k x)) :=
  (exists_dual k K N f).choose_spec x

lemma extendDual_D (f : Dual K Ω[K⁄k]) (x : K) :
    extendDual k K N f (KaehlerDifferential.D k N (algebraMap K N x)) =
      algebraMap K N (f (KaehlerDifferential.D k K x)) := by
  simp only [← self_smul_dlog, map_smul, extendDual_dlog, smul_eq_mul, map_mul]

variable {k K N} {L : Type*} [Field L] [CharZero L]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L]

lemma extendDual_natural (σ : N →ₐ[K] L) (f : Dual K Ω[K⁄k]) (x : N) :
    extendDual k K L f (dlog k (σ x)) = σ (extendDual k K N f (dlog k x)) := by
  let : Algebra N L := σ.toRingHom.toAlgebra
  have : IsScalarTower K N L := .of_algebraMap_eq fun x => (σ.commutes x).symm
  have : IsScalarTower k N L := .of_algebraMap_eq fun y => by
    rw [IsScalarTower.algebraMap_apply k K N, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
  have h : ((extendDual k K L f).restrictScalars N).comp (KaehlerDifferential.map k k N L) =
      (Algebra.linearMap N L).comp (extendDual k K N f) := by
    apply dual_ext k K N
    intro y
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Algebra.linearMap_apply,
      map_dlog, ← IsScalarTower.algebraMap_apply, extendDual_dlog]
  change extendDual k K L f (dlog k (algebraMap N L x)) = _
  rw [← map_dlog]
  exact DFunLike.congr_fun h (dlog k x)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateTensor
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module

variable {L E I : Type} [Field L] [CharZero L] [Field E] [CharZero E]
  [Algebra L E] [FiniteDimensional L E] [Fintype I] [DecidableEq I]

section
open KaehlerDifferential

variable (E)

def extend : (Derivation ℚ L L) →ₗ[L] Dual E Ω[E⁄ℚ] :=
  (extendDual ℚ L E).comp (linearMapEquivDerivation ℚ L).symm.toLinearMap

lemma extend_D (d : (Derivation ℚ L L)) (x : L) :
    extend E d (D ℚ E (algebraMap L E x)) = algebraMap L E (d x) := by
  refine (extendDual_D ℚ _ _ d.liftKaehlerDifferential x).trans ?_
  rw [Derivation.liftKaehlerDifferential_comp_D]

lemma extend_dlog (d : (Derivation ℚ L L)) (x : L) :
    extend E d (dlog ℚ (algebraMap L E x)) = algebraMap L E (d x / x) := by
  rw [dlog, map_smul, smul_eq_mul, extend_D, div_eq_inv_mul, map_mul, map_inv₀]

variable {E}

def logdet (d : I → (Derivation ℚ L L)) (x : I → E) : E :=
  (Matrix.of fun i j => extend E (d i) (dlog ℚ (x j))).det

lemma logdet_map (σ : E →ₐ[L] E) (d : I → (Derivation ℚ L L)) (x : I → E) :
    σ (logdet d x) = logdet d (fun j => σ (x j)) := by
  rw [logdet, σ.map_det, logdet]
  apply congrArg Matrix.det
  ext i j
  exact (extendDual_natural σ (d i).liftKaehlerDifferential (x j)).symm

end

section Determinant

variable {K : Type} [Field K] [CharZero K]

private lemma dual_expand {J : Type} [Fintype J] (b : Basis J L E) (f : Dual E Ω[E⁄ℚ]) :
    ∃ d : J → (Derivation ℚ L L), (∑ j, b j • extend E (d j)) = f := by
  let u := KaehlerDifferential.map ℚ ℚ L E
  let g (j : J) : Dual L Ω[L⁄ℚ] :=
    (b.coord j).comp ((f.restrictScalars L).comp u)
  let D := KaehlerDifferential.linearMapEquivDerivation ℚ L (M := L)
  refine ⟨fun j => D (g j), dual_ext ℚ L E fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (b.sum_repr _)
  rw [LinearMap.smul_apply]
  change b j * (extendDual ℚ L E (D.symm (D (g j)))) _ = _
  rw [D.symm_apply_apply, extendDual_dlog]
  rw [Algebra.smul_def, mul_comm _ (b j)]
  rw [← map_dlog]
  rfl

private lemma detect (m : MultilinearMap (RingHom.id E) (fun _ : I => Dual E Ω[E⁄ℚ]) E)
    (f : I → Dual E Ω[E⁄ℚ]) (hf : m f ≠ 0) :
    ∃ d : I → (Derivation ℚ L L), m (fun i => extend E (d i)) ≠ 0 := by
  by_contra! h
  let b := Module.finBasis L E
  choose d hd using fun i => dual_expand b (f i)
  apply hf
  rw [← funext hd, m.map_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [m.map_smul_univ, h (fun i => d i (r i)), smul_zero]

variable [Algebra K E]

omit [CharZero E] in
private lemma eval_det (b : Basis I K Ω[K⁄ℚ]) (P : I → Ω[K⁄ℚ] →ₗ[K] E)
    (x : I → Ω[K⁄ℚ]) :
    (Matrix.of fun i j => P i (b j)).det * algebraMap K E (b.det x) =
      (Matrix.of fun i j => P i (x j)).det := by
  rw [Basis.det_apply, (algebraMap K E).map_det, ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  conv_rhs => rw [← b.sum_repr (x j), map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.of_apply, map_smul, Algebra.smul_def, mul_comm]
  rfl

end Determinant

variable {K : Type} [Field K] [CharZero K]

private lemma reference (θ : K →+* E) (b : Basis I K Ω[K⁄ℚ]) :
    ∃ s : MultilinearMap (RingHom.id L) (fun _ : I => (Derivation ℚ L L)) E, (∃ d, s d ≠ 0) ∧
      ∀ d (x : I → K), s d * θ (b.det (fun j => dlog ℚ (x j))) =
        logdet d (fun j => θ (x j)) := by
  let := θ.toAlgebra
  let u := KaehlerDifferential.map ℚ ℚ K E
  let m : MultilinearMap (RingHom.id E) (fun _ : I => Dual E Ω[E⁄ℚ]) E :=
    Matrix.detRowAlternating.toMultilinearMap.compLinearMap (fun _ =>
      LinearMap.pi fun j => LinearMap.applyₗ (u (b j)))
  refine ⟨(m.restrictScalars L).compLinearMap (fun _ => extend E), ?_, ?_⟩
  · choose f hf using fun i =>
      exists_extend_dual E ((Algebra.linearMap K E).comp (b.coord i))
    refine detect m f ?_
    change (Matrix.of fun i j => f i (u (b j))).det ≠ 0
    have : Matrix.of (fun i j => f i (u (b j))) = 1 := by
      ext i j
      rw [Matrix.of_apply, hf, LinearMap.comp_apply, Algebra.linearMap_apply]
      simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · intro d x
    let P i := ((extend E (d i)).restrictScalars K).comp u
    refine (eval_det b P (fun j => dlog ℚ (x j))).trans (congrArg Matrix.det ?_)
    ext i j
    exact congrArg (extend E (d i)) (map_dlog ..)

variable {G : Type} [Group G] [Fintype G] [MulSemiringAction G E]

section Trace

variable (fixed : ∀ z : E, (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E))

def conjugate (g : G) : E →ₐ[L] E where
  __ := MulSemiringAction.toRingHom G E g
  commutes' x := (fixed _).mpr ⟨x, rfl⟩ g

include fixed in
omit [CharZero L] [CharZero E] [FiniteDimensional L E] in
private lemma trace : ∃ t : E →ₗ[L] L, ∀ z, algebraMap L E (t z) = ∑ g : G, g • z := by
  let f : E →ₗ[L] E := ∑ g : G, (conjugate fixed g).toLinearMap
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L E)
    (LinearMap.ker_eq_bot.mpr (algebraMap L E).injective)
  refine ⟨p.comp f, fun z => ?_⟩
  have hf : f z = ∑ g : G, g • z := LinearMap.sum_apply _ _ _
  rw [LinearMap.comp_apply, ← hf]
  have hfix (g : G) : g • f z = f z := by
    rw [hf, Finset.smul_sum]
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => h • z)
  obtain ⟨x, hx⟩ := (fixed _).mp hfix
  rw [← hx]
  exact congrArg _ (DFunLike.congr_fun hp x)

include fixed in
omit [CharZero L] [FiniteDimensional L E] [Fintype I] [DecidableEq I] in
private lemma tensor_norm {P : Type} [AddCommGroup P] [Module L P]
    (s : MultilinearMap (RingHom.id L) (fun _ : I => P) E) (hs : ∃ d, s d ≠ 0) :
    ∃ m : MultilinearMap (RingHom.id L) (fun _ : Σ _ : G, I => P) L, m ≠ 0 ∧
      ∀ d, algebraMap L E (m d) =
        ∑ h : G, ∏ g : G, (h * g) • s (fun i => d ⟨g, i⟩) := by
  obtain ⟨t, ht⟩ := trace fixed
  let m : MultilinearMap (RingHom.id L) (fun _ : Σ _ : G, I => P) L :=
    t.compMultilinearMap ((MultilinearMap.mkPiAlgebra L G E).compMultilinearMap
      fun g => (conjugate fixed g).toLinearMap.compMultilinearMap s)
  have hm d : algebraMap L E (m d) =
      ∑ h : G, ∏ g : G, (h * g) • s (fun i => d ⟨g, i⟩) := by
    change algebraMap L E (t (∏ g : G, g • s (fun i => d ⟨g, i⟩))) = _
    rw [ht]
    simp only [Finset.smul_prod', mul_smul]
  refine ⟨m, ?_, hm⟩
  intro h
  obtain ⟨d, hd⟩ := hs
  have eq (h : G) : (∏ g : G, (h * g) • s d) = ∏ g : G, g • s d :=
    Equiv.prod_comp (Equiv.mulLeft h) (fun g => g • s d)
  have hm' := hm (fun p => d p.2)
  simp only [h, zero_apply, map_zero, eq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hm'
  refine mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Finset.prod_ne_zero_iff.mpr ?_) hm'.symm
  exact fun g _ => (map_ne_zero (conjugate fixed g)).mpr hd

end Trace

lemma exists_tensor
    (fixed : ∀ z : E, (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E))
    (θ : G → K →+* E)
    (heq : ∀ g h x, g • θ h x = θ (g * h) x)
    (b : Basis I K Ω[K⁄ℚ])
    {A : Type} (f : A → I → K) (J : A → K)
    (hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j))) (hne : ∀ a, J a ≠ 0) :
    ∃ m : MultilinearMap (RingHom.id L) (fun _ : Σ _ : G, I => (Derivation ℚ L L)) L, m ≠ 0 ∧
      ∀ (w : AbsoluteValue E ℝ), IsNonarchimedean w →
        ∀ (ball : Set (Derivation ℚ L L)) (C : G → ℝ),
        (∀ g, ∃ a, ∀ d : I → (Derivation ℚ L L), (∀ i, d i ∈ ball) →
          w (logdet d (fun j => θ g (f a j))) ≤ Real.exp (C g) * w (θ g (J a))) →
        ∀ d, (∀ p, d p ∈ ball) → w (algebraMap L E (m d)) ≤ Real.exp (∑ g, C g) := by
  obtain ⟨s, hs, hdet⟩ := reference (L := L) (θ 1) b
  obtain ⟨m, hm, hm'⟩ := tensor_norm fixed s hs
  refine ⟨m, hm, ?_⟩
  intro w hw ball C hc d hd
  have bound (g : G) (d : I → (Derivation ℚ L L)) (hd : ∀ i, d i ∈ ball) :
      w (g • s d) ≤ Real.exp (C g) := by
    obtain ⟨a, ha⟩ := hc g
    have heq' x : conjugate fixed g (θ 1 x) = θ g x := by
      change g • θ 1 x = _
      rw [heq, mul_one]
    have hd' := congrArg (conjugate fixed g) (hdet d (f a))
    rw [← hJ, map_mul, logdet_map] at hd'
    simp only [heq'] at hd'
    apply le_of_mul_le_mul_right _ (w.pos ((map_ne_zero (θ g)).mpr (hne a)))
    rw [← map_mul]
    exact (congrArg w hd').le.trans (ha d hd)
  rw [hm']
  refine (hw.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun h _ => ?_)
  rw [map_prod, ← Equiv.sum_comp (Equiv.mulLeft h) C, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => w.nonneg _) fun _ _ =>
    bound _ _ (fun _ => hd _)

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalDeterminant
section
section

open KaehlerDifferential

namespace OAI.NumberTheory.Vojta.Geometry.DlogIsometry

variable {N : Type} [Field N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : AbsoluteValue N ℝ) (hw : IsNonarchimedean w)

include hw

private theorem det_integral (M : Matrix ι ι N) (h : ∀ i j, w (M i j) ≤ 1) :
    w M.det ≤ 1 ∧ (∀ i, (∀ j, w (M i j) < 1) → w M.det < 1) := by
  let v := OAI.NumberTheory.Transcendence.Gauss.toValuation w hw
  let O := v.valuationSubring
  let A : Matrix ι ι O := Matrix.of fun i j => ⟨M i j, h i j⟩
  let red := IsLocalRing.residue O
  have zero (x : O) : red x = 0 ↔ w x < 1 :=
    (IsLocalRing.residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff N v)
  have he : (A.det : N) = M.det := (algebraMap O N).map_det A
  rw [← he]
  refine ⟨A.det.property, fun i hi => ?_⟩
  rw [← zero, red.map_det]
  exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => (zero (A i j)).mpr (hi j))

private theorem det_rank_one
    (M : Matrix ι ι N) (d c : ι → N) (t : N) (ht : 0 < w t) (hlt : w t < 1)
    (hd : ∀ i, w (d i) ≤ 1) (hc : ∀ j, w (c j) ≤ 1)
    (hM : ∀ i j, w (M i j - c j * (t⁻¹ * d i)) ≤ 1) :
    w M.det ≤ (w t)⁻¹ ∧ ((∀ j, w (c j) < 1) → w M.det < (w t)⁻¹) := by
  have ht0 : t ≠ 0 := fun h => (ne_of_gt ht) (by rw [h, map_zero])
  let A := Matrix.of fun i j => M i j - c j * (t⁻¹ * d i)
  let B := Matrix.of fun i (_ : Unit) => -d i
  let C := Matrix.of fun (_ : Unit) j => c j
  let T := Matrix.of fun (_ _ : Unit) => t
  let : Invertible T := {
    invOf := Matrix.of fun _ _ => t⁻¹
    invOf_mul_self := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, T, ht0]
    mul_invOf_self := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, T, ht0]
  }
  have he : A - B * ⅟ T * C = M := by
    rw [show ⅟ T = Matrix.of (fun _ _ => t⁻¹) from rfl]
    ext i j
    simp [Matrix.mul_apply, A, B, C, mul_comm]
  have h := det_integral w hw (Matrix.fromBlocks A B C T) (by
    rintro (i|i) (j|j)
    · exact hM i j
    · change w (-d i) ≤ _
      rw [w.map_neg]
      exact hd _
    · exact hc _
    · exact hlt.le)
  have ht' : T.det = t := Matrix.det_unique T
  rw [Matrix.det_fromBlocks₂₂, ht', he, map_mul] at h
  rw [← one_div, le_div_iff₀' ht, lt_div_iff₀' ht]
  refine ⟨h.1, fun hstrict => h.2 (.inr ()) ?_⟩
  rintro (j|j)
  · exact hstrict _
  · exact hlt

variable {k : Type} [Field k] [Algebra k N]

private theorem bound_span (f : Ω[N⁄k] →ₗ[N] N) (S : Set Ω[N⁄k])
    (hf : ∀ v ∈ S, w (f v) ≤ 1) {v : Ω[N⁄k]}
    (hv : v ∈ Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring S) :
    w (f v) ≤ 1 := by
  induction hv using Submodule.span_induction with
  | mem x h => exact hf x h
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [map_add]
    exact (hw _ _).trans (max_le ha hb)
  | smul a _ _ hx =>
    rw [← IsScalarTower.algebraMap_smul N, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (w.nonneg _) a.property).trans hx

variable (K : Type) [Field K] [Algebra k K] [Algebra K N] [IsScalarTower k K N]
    [CharZero N] [Algebra.IsAlgebraic K N]

private theorem mem_span (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1) (y : N) :
    dlog k y ∈ Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
      (Set.range (fun x => dlog k (algebraMap K N x))) := by
  have : CharZero k := CharZero.of_module N
  exact h.restrict k K _ hk _ (dlog_mem k _ _) (by rw [span_dlog_of_algebraic]; trivial)

theorem det_log (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (f i (dlog k (algebraMap K N x))) ≤ 1)
    (a : ι → N) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ 1 := by
  exact (det_integral w hw _ fun i j =>
    bound_span w hw _ _
      (by rintro _ ⟨x, rfl⟩; exact hf _ _) (mem_span w hw K h hk (a j))).1

omit hw [CharZero N] in
private theorem dlog_zpow_aux {x : N} (hx : x ≠ 0) (n : ℤ) :
    dlog k (x ^ n) = n • dlog k x := by
  unfold dlog
  rw [Derivation.leibniz_zpow, smul_comm _ n, smul_smul, zpow_sub₀ hx, zpow_one,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hx), one_mul]

private theorem split_pole (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (π : K) (hπ : 0 < w (algebraMap K N π)) (hlt : w (algebraMap K N π) < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, w (algebraMap K N x) = w (algebraMap K N π) ^ n)
    (y : N) :
    ∃ c : N, w c ≤ 1 ∧ (w y = 1 → w c < 1) ∧
      dlog k y - c • dlog k (algebraMap K N π) ∈
        Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
          ((fun x => dlog k (algebraMap K N x)) '' {x | w (algebraMap K N x) = 1}) := by
  let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
  let e := algebraMap K N
  let S := Submodule.span O ((fun x => dlog k (e x)) '' {x | w (e x) = 1})
  have h0 : e π ≠ 0 := (map_ne_zero w).mp hπ.ne'
  have hy : dlog k y ∈ S ⊔ Submodule.span O {dlog k (e π)} := by
    refine Submodule.span_le.mpr ?_ (mem_span w hw K h hk y)
    rintro _ ⟨x, rfl⟩
    change dlog k (e x) ∈ _
    by_cases hx : x = 0
    · rw [hx, map_zero, dlog_zero]; exact zero_mem _
    obtain ⟨n, hn : w (e x) = w (e π) ^ _⟩ := hd x hx
    refine Submodule.mem_sup.mpr ⟨dlog k (e (x / π ^ n)),
      Submodule.subset_span ⟨_, ?_, rfl⟩, dlog k (e π ^ n), ?_, ?_⟩
    · change w (e _) = 1
      rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, hn, div_self (zpow_ne_zero _ hπ.ne')]
    · rw [dlog_zpow_aux h0]
      exact zsmul_mem (Submodule.subset_span (Set.mem_singleton _)) _
    · rw [map_div₀, map_zpow₀, dlog_div _ ((map_ne_zero e).mpr hx) (zpow_ne_zero _ h0),
        sub_add_cancel]
  obtain ⟨z, hz, u, hu, he⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hdif : dlog k y - (c : N) • dlog k (e π) ∈ S := by
    rw [← he, show (c : N) = algebraMap O N c from rfl, IsScalarTower.algebraMap_smul, add_sub_cancel_right]
    exact hz
  refine ⟨c, c.property, fun hy1 => ?_, hdif⟩
  by_contra! hge
  have hc : w (c : N) = 1 := le_antisymm c.property hge
  have hc0 : (c : N) ≠ 0 := (map_ne_zero w).mp (hc ▸ one_ne_zero)
  let U := Submodule.span O (dlog k '' {y : N | y ∈ O ∧ y⁻¹ ∈ O})
  have hgen {x : N} (hx : w x = 1) : dlog k x ∈ U :=
    Submodule.subset_span ⟨_, ⟨hx.le, (show w x⁻¹ ≤ 1 by rw [map_inv₀, hx, inv_one])⟩, rfl⟩
  have hs : S ≤ U := Submodule.span_le.mpr (by rintro _ ⟨_, ha, rfl⟩; exact hgen ha)
  have hpi : dlog k (e π) ∈ U := by
    have hm := U.sub_mem (hgen hy1) (hs hdif)
    rw [sub_sub_cancel] at hm
    let b : O := ⟨(c : N)⁻¹, show w _ ≤ 1 by rw [map_inv₀, hc, inv_one]⟩
    have hm' := U.smul_mem b hm
    rw [← IsScalarTower.algebraMap_smul N, smul_smul, show algebraMap O N b = (c : N)⁻¹ from rfl,
      inv_mul_cancel₀ hc0, one_smul] at hm'
    exact hm'
  have : CharZero k := CharZero.of_module N
  have hh : w ((algebraMap K N π)⁻¹) ≤ 1 := (h.unit k O hk _ hpi).2
  rw [map_inv₀, inv_le_one₀ hπ] at hh
  exact hlt.not_ge hh

theorem det_discrete (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (π : K) (hπ : 0 < w (algebraMap K N π)) (hlt : w (algebraMap K N π) < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, w (algebraMap K N x) = w (algebraMap K N π) ^ n)
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (algebraMap K N x) ≤ 1 → w (f i (D k N (algebraMap K N x))) ≤ 1)
    (a : ι → N) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ (w (algebraMap K N π))⁻¹ ∧
    ((∀ j, w (a j) = 1) →
      w (Matrix.of fun i j => f i (dlog k (a j))).det < (w (algebraMap K N π))⁻¹) := by
  choose c hc using (fun j => split_pole w hw K h hk π hπ hlt hd (a j))
  have hh := det_rank_one w hw (Matrix.of fun i j => f i (dlog k (a j)))
    (fun i => f i (D k N (algebraMap K N π))) c _ hπ hlt
    (fun i => hf i _ hlt.le) (fun j => (hc j).1) (by
      intro i j
      have hb := bound_span w hw (f i) _ (by
        rintro _ ⟨x, hx, rfl⟩
        change w (f i (dlog k (algebraMap K N x))) ≤ _
        change w (algebraMap K N x) = 1 at hx
        rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, hx, inv_one, one_mul]
        exact hf i x hx.le) (hc j).2.2
      simpa only [Matrix.of_apply, dlog, map_sub, map_smul, smul_eq_mul] using hb)
  exact ⟨hh.1, fun hu => hh.2 fun j => (hc j).2.1 (hu j)⟩

open Polynomial in
omit [CharZero N] [Algebra.IsAlgebraic K N] in

theorem det_etale
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (algebraMap K N x) ≤ 1 → w (f i (D k N (algebraMap K N x))) ≤ 1)
    (a : ι → N)
    (ha : ∀ j, w (a j) = 1)
    (het : ∀ j, ∃ p : K[X], aeval (a j) p = 0 ∧
      (∀ i, w (algebraMap K N (p.coeff i)) ≤ 1) ∧
      w (aeval (a j) (derivative p)) = 1) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ 1 := by
  refine (det_integral w hw _ ?_).1
  intro i j
  rw [Matrix.of_apply, dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, ha, inv_one, one_mul]
  obtain ⟨p, hp, hc, hd⟩ := het j
  let d := (f i).compDer (D k N)
  have h := d.apply_aeval_eq (a j) p
  rw [hp, map_zero, smul_eq_mul] at h
  change w (d (a j)) ≤ 1
  rw [← one_mul (w _), ← hd, ← map_mul, eq_neg_of_add_eq_zero_right h.symm, w.map_neg, hd]
  rw [p.as_sum_support, map_sum, map_sum, map_sum]
  let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
  change (∑ _ ∈ _, _) ∈ O
  apply sum_mem
  intro n _
  rw [Derivation.mapCoeffs_monomial, PolynomialModule.map_single, PolynomialModule.eval_single,
    smul_eq_mul]
  exact mul_mem (pow_mem (show a j ∈ O from (ha j).le) _) (hf _ _ (hc n))

end OAI.NumberTheory.Vojta.Geometry.DlogIsometry
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.EtaleOrbits
section
section

namespace OAI.NumberTheory.Vojta.Geometry.DlogIsometry

open MulAction Polynomial

theorem orbit_etale {N : Type*} [Field N] (w : AbsoluteValue N ℝ)
    (hw : IsNonarchimedean w) (K : Type*) [Field K] [Algebra K N]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G N]
    (hfix : ∀ x, (∀ g : G, g • x = x) → x ∈ Set.range (algebraMap K N))
    (a : N) (ha : ∀ g : G, w (g • a) ≤ 1)
    (hunit : ∀ g : G, a ≠ g • a → w (a - g • a) = 1) :
    ∃ p : K[X], aeval a p = 0 ∧
      (∀ i, w (algebraMap K N (p.coeff i)) ≤ 1) ∧ w (aeval a (derivative p)) = 1 := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨p, hp : p.map _ = prodXSubSMul G N a⟩ :=
    (mem_map_range (p := prodXSubSMul G N a) (algebraMap K N)).mpr (fun n =>
      hfix _ (fun g => prodXSubSMul.coeff G N a g n))
  let x := ofQuotientStabilizer G a
  have eq : prodXSubSMul G N a = ∏ g, (X - C (x g)) := rfl
  refine ⟨p, by rw [aeval_def, ← eval_map, hp, prodXSubSMul.eval], ?_, ?_⟩
  · let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
    have hx (g) : x g ∈ O := QuotientGroup.induction_on g ha
    let q : O[X] := ∏ g, (X - C (⟨x g, hx g⟩ : O))
    have hq : q.map (algebraMap O N) = prodXSubSMul G N a := by
      simp only [q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eq]
      rfl
    intro n
    rw [← coeff_map, hp, ← hq, coeff_map]
    exact (q.coeff n).property
  · rw [aeval_def, ← eval_map, ← derivative_map, hp, eq]
    let e : G ⧸ stabilizer G a := QuotientGroup.mk (1 : G)
    have he : x e = a := one_smul G a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), he]
    simp only [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod, map_prod]
    apply Finset.prod_eq_one
    intro g hg
    have hn : g ≠ e := (Finset.mem_erase.mp hg).1
    have hn' : a ≠ x g := he ▸ ((injective_ofQuotientStabilizer G a).ne hn.symm)
    obtain ⟨h, hh : h • a = x g⟩ := ofQuotientStabilizer_mem_orbit G a g
    rw [← hh] at hn' ⊢
    exact hunit h hn'

end OAI.NumberTheory.Vojta.Geometry.DlogIsometry
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalCost
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Topology OAI.NumberTheory.Transcendence.Arith

section Stage

variable {K I : Type} [Field K] [NumberField K]

private lemma ram_step : ∀ v : Place K, ram v + step v = (ArithmeticLimit.step) v
  | .inf _ => add_zero _
  | .fin v => ram_add_step v

private lemma price_eq {v : Place K} {r : ℕ} (hm : Real.log (v.abv r) = -(ArithmeticLimit.step) v)
    (x : I → K) :
    price v r x = ram v + penalty v x := by
  apply min_eq_left
  rw [hm, abs_neg, abs_of_nonneg (ArithmeticLimit.step_nonneg v), ← ram_step]
  exact add_le_add le_rfl (penalty_le _ _)

private lemma round_ram {v : Place K} {x : K} (h : Real.log (v.abv x) < (ArithmeticLimit.step) v) :
    Real.log (v.abv x) ≤ ram v := by
  cases v with
  | inf _ => exact h.le
  | fin v =>
    obtain ⟨n, hn : Real.log (v.place.abv x) = n * step v.place⟩ :=
      ArithmeticLimit.ticks_fin v x (step_fin_pos v)
    rw [← ram_step, hn] at h
    rw [hn]
    let m := v.e - 1
    change (n : ℝ) * step v.place < m * step v.place + step v.place at h
    rw [← add_one_mul, mul_lt_mul_iff_left₀ (step_fin_pos v)] at h
    have : n < m + 1 := by exact_mod_cast h
    apply mul_le_mul_of_nonneg_right _ (step_nonneg _)
    exact_mod_cast Int.le_of_lt_add_one this

end Stage

namespace Witness

variable {ι K I : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)
  (ℓ : ArithmeticLimit u H W.N W.φ)
  (v : ℓ.V)

lemma trivial_rat (q : ℚ) : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (algebraMap ℚ W.E q) ≤ 1 := by
  change (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (q : W.E) ≤ 1
  rw [Rat.cast_def, map_div₀, ℓ.trivial_nat _ _ q.den_ne_zero, div_one]
  exact (ℓ.G.nonarch v).apply_intCast_le_one (map_zero_le (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) 1) (map_one (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v)) (map_neg_eq_map (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v))

def ball : Set (Derivation ℚ W.L W.L) :=
  {d | ∀ z, ((ArithmeticLimit.τ ℓ v) = 0 ∨ (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) z) = 1) → (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) (d z / z)) ≤ 1}

private lemma ball_integral {d} (hd : d ∈ W.ball ℓ v)
    (z) (hz : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) z) ≤ 1) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (extend W.E d (KaehlerDifferential.D ℚ W.E ((algebraMap (Witness.L W) (Witness.E W)) z))) ≤ 1 := by
  rw [extend_D]
  have unit y (hy : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) y) = 1) : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) (d y)) ≤ 1 := by
    have h := hd y (Or.inr hy)
    rwa [map_div₀, map_div₀, hy, div_one] at h
  rcases hz.eq_or_lt with h|h
  · exact unit z h
  have h1 : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) (z + 1)) = 1 := by
    rw [map_add, map_one, (ℓ.G.nonarch v).add_eq_right_of_lt (map_neg_eq_map (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v)), map_one]
    rwa [map_one]
  simpa only [map_add, d.map_one_eq_zero, add_zero] using unit _ h1

private def Clean : Prop :=
  ∀ a, tests (fun g j => W.θ g (x j)) a ≠ 0 → (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (tests (fun g j => W.θ g (x j)) a) = 1

private def Marked : Prop :=
  ∀ᶠ z : W.Site in ℓ.spot v, Real.log (z.2.abv (W.r z.1)) = -(ArithmeticLimit.step) z.2

private lemma test_rep (a : W.G × I ⊕ W.G × W.G × I) :
    Ultrafield.mk (fun i => tests (fun g j => W.emb g i (eval (x j) i)) a) =
      W.φ (tests (fun g j => W.θ g (x j)) a) := by
  rcases a with (⟨g, j⟩ | ⟨g, h, j⟩)
  · exact W.rep_θ _ _
  · simp only [tests, map_sub W.φ, ← W.rep_θ, ← map_sub Ultrafield.mk]
    rfl

private lemma dichotomy (hv : 0 < (ArithmeticLimit.τ ℓ v)) : W.Clean ℓ v ∨ W.Marked ℓ v := by
  refine or_iff_not_imp_left.mpr ?_
  intro h
  unfold Clean at h
  push Not at h
  obtain ⟨a, hne, hbad⟩ := h
  filter_upwards [ℓ.eventual_fin hv, ℓ.eventual_pos v (W.test_rep a) hne,
    ℓ.eventual_nonunit v (W.test_rep a) hbad]
  rintro ⟨i, u⟩ hu hpos hfail
  cases u with
  | inf _ => exact False.elim (hu rfl)
  | fin u =>
    rcases W.marks i u with hm | hm
    · exact False.elim (hfail (hm.2 a ((map_ne_zero _).mp hpos.ne')))
    · rw [Place.abv_fin, hm, Real.log_inv]
      rfl

private lemma uniformizer (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) W.t) = Real.exp (-(ArithmeticLimit.τ ℓ v)) := by
  have he : Real.log ((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) W.t)) = -(ArithmeticLimit.τ ℓ v) := by
    refine tendsto_nhds_unique (ℓ.val_lim v W.marker) ((ℓ.step_lim hv).neg.congr' ?_)
    filter_upwards [hm] with z hz
    simp only [hz, neg_div]
  have hpos : 0 < (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) W.t) := by
    refine lt_of_le_of_ne (((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v)).nonneg _) (fun hw => ?_)
    rw [← hw, Real.log_zero] at he
    exact (neg_neg_of_pos hv).ne he.symm
  rw [← he, Real.exp_log hpos]

private lemma powers (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v)
    (z : W.L) (hz : z ≠ 0) :
    ∃ n : ℤ, (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) z) = (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) W.t) ^ n := by
  obtain ⟨n, hn⟩ := ℓ.ticks_rational W.rat v z hv
  refine ⟨-n, ?_⟩
  rw [W.uniformizer ℓ v hv hm]
  apply Real.log_injOn_pos (((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v)).pos ((map_ne_zero _).mpr hz)) (zpow_pos (Real.exp_pos _) _)
  change Real.log ((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap W.L W.E) z)) = Real.log (Real.exp (-(ArithmeticLimit.τ ℓ v)) ^ (-n))
  rw [Real.log_zpow, Real.log_exp, Int.cast_neg, neg_mul_neg, hn]

variable {D : Type} (g : W.G)

section Price

variable [∀ i, NumberField (F i)] {y : D → K} {p : ℝ}

private lemma marked_price (hm : W.Marked ℓ v) :
    ∀ᶠ z : W.Site in ℓ.spot v, Real.log ((W.base g z).abv (W.r z.1)) =
      -(ArithmeticLimit.step) (W.base g z) := by
  filter_upwards [hm] with z hz
  rw [abv_base, map_natCast, hz, base, ArithmeticLimit.step_comap]

private lemma pays_nonunit (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v)
    (hp : W.Pays ℓ v g y p) {j : D} (hj : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (W.θ g (y j)) ≠ 1) :
    p = (ArithmeticLimit.τ ℓ v) := by
  refine tendsto_nhds_unique hp ((ℓ.step_lim hv).congr' ?_)
  filter_upwards [W.marked_price ℓ v g hm, ℓ.eventual_nonunit v (W.rep_θ g (y j)) hj]
    with z hz hbad
  have : ¬ ∀ i, (W.base g z).abv (eval (y i) z.1) = 1 := by
    intro he
    exact hbad ((W.abv_base g z _).symm.trans (he j))
  rw [price_eq hz, penalty_of_nonunit this, ram_step, base, ArithmeticLimit.step_comap]

private lemma pays_round (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v)
    (hp : W.Pays ℓ v g y p) {a : W.E}
    (ha : ∀ h : W.G, (∀ z, h • W.θ g z = W.θ g z) → h • a = a)
    (hlt : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) a < Real.exp (ArithmeticLimit.τ ℓ v)) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) a ≤ Real.exp p := by
  rcases le_or_gt ((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) a) 0 with h | h
  · exact h.trans (Real.exp_pos _).le
  obtain ⟨b, hb⟩ := W.rel_inv g a ha
  have hl := ℓ.val_lim v hb
  rw [← Real.log_lt_iff_lt_exp h] at hlt
  rw [← Real.log_le_iff_le_exp h]
  apply le_of_tendsto_of_tendsto hl hp
  filter_upwards [hl.eventually_lt (ℓ.step_lim hv) hlt, W.marked_price ℓ v g hm] with z hz hm'
  have hb' : Real.log ((W.base g z).abv (b z.1)) < (ArithmeticLimit.step) (W.base g z) := by
    rw [abv_base, base, ArithmeticLimit.step_comap]
    exact (div_lt_div_iff_of_pos_right (ℓ.scl_pos z)).mp hz
  rw [← abv_base, price_eq hm']
  exact div_le_div_of_nonneg_right
    ((round_ram hb').trans (le_add_of_nonneg_right (penalty_nonneg _ _)))
    (ℓ.scl_pos z).le

end Price

variable [Fintype D] [DecidableEq D]

private lemma clean_bound (hc : W.Clean ℓ v) (hx : ∀ i, x i ≠ 0) (j : D → I)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (logdet d (fun k => W.θ g (x (j k)))) ≤ 1 := by
  have unit h i : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (W.θ h (x i)) = 1 :=
    hc (.inl (h, i)) ((map_ne_zero _).mpr (hx i))
  apply DlogIsometry.det_etale (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (ℓ.G.nonarch v) W.L _
    (fun i => W.ball_integral ℓ v (hd i)) _ (fun k => unit g (j k))
  intro k
  apply DlogIsometry.orbit_etale (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (ℓ.G.nonarch v) W.L W.G (fun z => (W.fixed z).mp)
  · intro h
    rw [W.smul_θ, unit]
  · intro h
    rw [W.smul_θ]
    exact fun hne => hc (.inr (g, h * g, j k)) (sub_ne_zero.mpr hne)

variable [∀ i, NumberField (F i)]

private lemma marked_bound (h : DlogIsometry) (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v)
    {y : D → K} {p} (hp : W.Pays ℓ v g y p)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (logdet d (fun k => W.θ g (y k))) ≤ Real.exp p := by
  have ht := W.uniformizer ℓ v hv hm
  have bounds := DlogIsometry.det_discrete (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (ℓ.G.nonarch v) W.L h
    (W.trivial_rat ℓ v) W.t (by rw [ht]; exact Real.exp_pos _)
    (by rw [ht, Real.exp_lt_one_iff, neg_lt_zero]; exact hv)
    (W.powers ℓ v hv hm)
    (fun k => extend W.E (d k))
    (fun k => W.ball_integral ℓ v (hd k))
    (fun k => W.θ g (y k))
  rw [ht, Real.exp_neg, inv_inv] at bounds
  by_cases hu : ∀ k, (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (W.θ g (y k)) = 1
  · refine W.pays_round ℓ v g hv hm hp ?_ (bounds.2 hu)
    intro h he
    change conjugate W.fixed h _ = _
    rw [logdet_map]
    exact congrArg (logdet d) (funext fun k => he (y k))
  · obtain ⟨k, hk⟩ := not_forall.mp hu
    rw [W.pays_nonunit ℓ v g hv hm hp hk]
    exact bounds.1

lemma spot_bound (h : DlogIsometry) (hx : ∀ i, x i ≠ 0) (j : D → I)
    {p} (hp : W.Pays ℓ v g (fun k => x (j k)) p)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (logdet d (fun k => W.θ g (x (j k)))) ≤ Real.exp p := by
  have hnonneg : 1 ≤ Real.exp p :=
    Real.one_le_exp (ge_of_tendsto' hp fun z => div_nonneg (price_nonneg ..) (ℓ.scl_pos z).le)
  rcases (ℓ.τ_nonneg v).eq_or_lt with hv | hv
  · refine le_trans ?_ hnonneg
    apply DlogIsometry.det_log (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (ℓ.G.nonarch v) W.L h (W.trivial_rat ℓ v)
    intro k z
    rw [extend_dlog]
    exact hd k z (Or.inl hv.symm)
  · rcases W.dichotomy ℓ v hv with hc | hm
    · exact (W.clean_bound ℓ v g hc hx j d hd).trans hnonneg
    · exact W.marked_bound ℓ v g h hv hm hp d hd

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter MeasureTheory Module OAI.NumberTheory.Transcendence.Arith

section Dimension

variable (L E : Type) [Field L] [Field E] [CharZero L] [CharZero E]
    [Algebra L E] [FiniteDimensional L E] [Algebra.EssFiniteType ℚ E]
open IntermediateField

private lemma countable : Countable E := by
  obtain ⟨s, hs⟩ := fg_top ℚ E
  have ht := cardinalMk_adjoin_le ℚ (s : Set E)
  rw [hs, Cardinal.mk_congr topEquiv.toEquiv] at ht
  exact Cardinal.mk_le_aleph0_iff.mp (ht.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

include E in
private lemma finite_der : FiniteDimensional L (Derivation ℚ L L) := by
  have : FiniteDimensional L (Dual E Ω[E⁄ℚ]) := Module.Finite.trans E _
  refine FiniteDimensional.of_injective (extend (L := L) E) ?_
  intro d d' h
  apply DFunLike.ext
  intro x
  apply (algebraMap L E).injective
  rw [← extend_D, ← extend_D, h]

end Dimension

private lemma no_bad {ι : Type} {A : ι → Type} [∀ i, Nonempty (A i)] {u : Ultrafilter ι}
    {f : ∀ i, A i → ℝ} {B : ι → ℝ}
    (h : ∀ a : ∀ i, A i, ¬ ∀ᶠ i in u, B i < f i (a i)) :
    ∀ᶠ i in u, ∀ x, f i x ≤ B i := by
  by_contra bad
  rw [not_eventually, Ultrafilter.frequently_iff_eventually] at bad
  push Not at bad
  exact h (fun i => Classical.epsilon fun x => B i < f i x)
    (bad.mono fun _ => Classical.epsilon_spec)

theorem boundedDegreeJacobianBound (hiso : DlogIsometry) (hlim : ArithmeticLimitTheorem)
    (htensor : TensorBound) : BoundedDegreeJacobianBound := by
  intro ι K F _ _ _ _ _ u eval heval hdeg H hH hsmall I _ _ b A _ _ f hf J hJ hn ε hε
  apply no_bad
  intro sel bad

  obtain ⟨W⟩ := exists_witness heval hdeg hH hsmall (fun p : A × I => f p.1 p.2)
  have := countable W.E
  have : Countable W.L := (algebraMap W.L W.E).injective.countable
  have := finite_der W.L W.E
  obtain ⟨ℓ, hj⟩ := hlim u H W.N W.φ hH W.small
  obtain ⟨steps, jac⟩ := hj (algebraMap W.L W.E) W.rat
  let G := ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)
  have triv v q : G.abs v (algebraMap ℚ W.L q) ≤ 1 := by
    change ℓ.G.abs v (algebraMap W.L W.E _) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact W.trivial_rat ℓ v q
  obtain ⟨m, hm, localBound⟩ := exists_tensor W.fixed W.θ W.smul_θ b f J hJ hn

  choose C hint hneg hpays using fun g => W.negative ℓ f J sel g hf hH hε bad
  have neg : (∫ v, ∑ g, C g v ∂ℓ.G.μ) < 0 := by
    rw [integral_finsetSum _ (fun g _ => hint g)]
    exact Finset.sum_neg (fun g _ => hneg g) Finset.univ_nonempty

  refine neg.not_ge (htensor W.L ℓ.V ℚ G ℓ.τ (.of_forall triv) steps jac _ m hm _
    (integrable_finsetSum _ (fun g _ => hint g)) (.of_forall fun v => ?_))
  refine localBound (ℓ.G.abs v) (ℓ.G.nonarch v) (W.ball ℓ v) (fun g => C g v) (fun g => ?_)
  obtain ⟨a, hp⟩ := hpays g v
  refine ⟨a, fun d hd => ?_⟩
  refine (W.spot_bound ℓ v g hiso (fun p => hf p.1 p.2) (fun i => (a, i)) hp d hd).trans_eq ?_
  rw [Real.exp_add, Real.exp_log ((ℓ.G.abs v).pos ((map_ne_zero _).mpr (hn a)))]

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end
