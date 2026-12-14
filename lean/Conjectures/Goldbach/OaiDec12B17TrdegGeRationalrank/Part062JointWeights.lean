import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part029SinglePlace
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part055Place
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part090JetHeight
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part068Separation
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part078Bridge
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.MetricSpace.Perfect
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part009FinitePlace
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part030BD
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part033Scale
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part049BoundExtension

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FieldIsomorphism
section

/-!
# Abstract isomorphisms between complex fields

For each prime p, the complex numbers and the completed algebraic
closure of ℚₚ are isomorphic as abstract ℚ-algebras.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

def ComplexPadicIsomorphism : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Nonempty (ℂ ≃ₐ[ℚ] ℂ_[p])

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end

-- OAI.NumberTheory.Transcendence.Deep.Leading.Spot
section

/-!
# A residue map landing in the complex numbers

For making direct use of Hodge theory on a leading term. We identify
the residue field of BD with the complex numbers (not just embed them)
to allow an easy invocation of Nakayama.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Leading
open Arith.Local

variable (p : ℕ) [Fact p.Prime]

open Cardinal

theorem cp_card : #ℂ_[p] = 𝔠 := by
  refine le_antisymm (PA.cardCp p) ?_
  have hp : Perfect (Set.univ : Set ℂ_[p]) := PerfectSpace.univ_perfect _
  obtain ⟨f,_,_,hi⟩ := hp.exists_nat_bool_injection Set.univ_nonempty
  simpa [mk_arrow] using mk_le_of_injective hi

theorem cp_equiv : Nonempty (ℂ_[p] ≃+* ℂ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [cp_card]; exact aleph0_lt_continuum)
    (Cardinal.eq.mp (by rw [cp_card,mk_complex]))

def π : BDPlus p →+* ℂ :=
  (cp_equiv p).some.toRingHom.comp (BDPlus.θ p).toRingHom

lemma surjective_π : Function.Surjective (π p) :=
  (cp_equiv p).some.surjective.comp (BDPlus.θ_surj p)

lemma jac_π : RingHom.ker (π p) ≤ Ideal.jacobson ⊥ := by
  intro x hx
  have h : BDPlus.θ p x = 0 := (cp_equiv p).some.injective
    ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
  apply Ideal.mem_jacobson_bot.mpr
  intro y
  rw [BDPlus.isUnit,map_add,map_mul,h,zero_mul,map_one,zero_add]
  exact one_ne_zero

def place : Qpbar p →+* ℂ := (π p).comp (algebraMap _ _)

end OAI.NumberTheory.Transcendence.Deep.Leading

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FieldIsomorphismProof
section

/-!
# Complex and p-adic complex numbers as ℚ-algebras

Promote the existing ring equivalence to an equivalence over ℚ using
the uniqueness of the rational algebra map.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

theorem ComplexPadicIsomorphism.holds : ComplexPadicIsomorphism := fun p _ =>
  ⟨(Deep.Leading.cp_equiv p).some.symm.toRatAlgEquiv⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ValueGroupExtension
section

/-!
# Extending a p-adic absolute value to all positive real values

The separation quotient of bounded sequences in the p-adic complex
numbers gives an algebraically closed analytic ultrapower. Its
absolute value attains every positive real value. Transfer the
thermal prices through this ultrapower and transport to the
complex field.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice UltrametricAbsoluteValue
open Filter Topology
open scoped Classical

namespace ValueGroup

lemma quotient_exists {R : Type} [CommRing R] (p : RingSeminorm R) :
    ∃ (S : Type) (_ : NormedCommRing S) (q : R →+* S), Function.Surjective q ∧
      ∀ x, ‖q x‖ = p x := by
  let : SeminormedCommRing R := { p.toSeminormedRing with mul_comm := mul_comm }
  exact ⟨SeparationQuotient R, inferInstance, SeparationQuotient.mkRingHom,
    SeparationQuotient.surjective_mk, fun _ => rfl⟩

variable (F : Type) [NormedField F] (u : Ultrafilter ℕ)

open scoped NNReal

def B : Subring (ℕ → F) := {
  carrier := {x | ∃ r : ℝ≥0, ∀ᶠ n in u, ‖x n‖₊ ≤ r}
  zero_mem' := ⟨‖(0:F)‖₊, .of_forall fun _ => le_rfl⟩
  one_mem' := ⟨‖(1:F)‖₊, .of_forall fun _ => le_rfl⟩
  neg_mem' := by
    rintro x ⟨_,h⟩
    exact ⟨_,h.mono fun n hn => (nnnorm_neg (x n)).trans_le hn⟩
  , add_mem' := by
    rintro x y ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,(h.and k).mono fun n e => (nnnorm_add_le (x n) (y n)).trans (add_le_add e.1 e.2)⟩
  mul_mem' := by
    rintro x y ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,(h.and k).mono fun n e => (nnnorm_mul (x n) (y n)).trans_le (mul_le_mul' e.1 e.2)⟩ }

def const : F →+* B F u :=
  (Pi.constRingHom ℕ F).codRestrict (B F u) (fun x => ⟨‖x‖₊,.of_forall fun _ => le_rfl⟩)

variable {F u}

lemma mem_B {x : ℕ → F} {r} (h : Tendsto (fun n => ‖x n‖) u (𝓝 r)) : x ∈ B F u := by
  obtain ⟨b,hb⟩ := h.isBoundedUnder_le.eventually_le
  exact ⟨b.toNNReal,hb.mono fun n hn => show ‖x n‖ ≤ _ from hn.trans (Real.le_coe_toNNReal b)⟩

def value (x : B F u) : ℝ := limUnder u fun n => ‖x.val n‖

lemma limit (x : B F u) : Tendsto (fun n => ‖x.val n‖) u (𝓝 (value x)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨r,h⟩ := x.property
  have h' : ∀ᶠ n in u, ‖x.val n‖ ∈ Set.Icc (0:ℝ) r := h.mono fun _ hn => ⟨norm_nonneg _,hn⟩
  obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map fun n => ‖x.val n‖)
    (le_principal_iff.mpr h')
  exact ⟨t,ht⟩

lemma value_mul (x y : B F u) : value (x*y) = value x * value y :=
  tendsto_nhds_unique_of_eventuallyEq (limit _) ((limit x).mul (limit y))
    (.of_forall fun n => norm_mul (x.val n) (y.val n))

variable (F u)
def semi : RingSeminorm (B F u) := {
  toFun := value
  map_zero' := tendsto_nhds_unique_of_eventuallyEq (limit _) tendsto_const_nhds
    (.of_forall fun _ => norm_zero (E := F))
  , add_le' x y := le_of_tendsto_of_tendsto' (limit _) ((limit x).add (limit y))
    fun n => norm_add_le (x.val n) (y.val n)
  neg' x := tendsto_nhds_unique_of_eventuallyEq (limit _) (limit x)
    (.of_forall fun n => norm_neg (x.val n))
  mul_le' x y := (value_mul x y).le }

variable [IsUltrametricDist F]

lemma field_exists :
    ∃ (S : Type) (_ : Field S) (_ : UltrametricAbsoluteValue S) (q : B F u →+* S), Function.Surjective q ∧
      ∀ x : B F u, Tendsto (fun n => ‖x.val n‖) u (𝓝 (ν (q x))) := by
  obtain ⟨S,_,q,surj,h⟩ := quotient_exists (semi F u)
  change ∀ x, ‖q x‖ = value x at h
  have l (x : B F u) : Tendsto (fun n => ‖x.val n‖) u (𝓝 ‖q x‖) := h x ▸ limit x
  have one : ‖(1:S)‖ = 1 := by
    rw [← map_one q]
    exact tendsto_nhds_unique_of_eventuallyEq (l _) tendsto_const_nhds
      (.of_forall fun _ => (norm_one : ‖(1:F)‖ = 1))
  have field : IsField S := by
    refine ⟨⟨1,0,fun e => by simp [e] at one⟩,mul_comm,?_⟩
    intro a ha
    obtain ⟨x,rfl⟩ := surj a
    have p := norm_pos_iff.mpr ha
    let y : B F u := ⟨fun n => (x.val n)⁻¹,
      mem_B (by simpa using (l x).inv₀ p.ne')⟩
    refine ⟨q y, ?_⟩
    rw [← map_mul, ← map_one q, ← sub_eq_zero, ← map_sub, ← norm_eq_zero]
    apply tendsto_nhds_unique_of_eventuallyEq (l _) tendsto_const_nhds
    filter_upwards [(l x).eventually (lt_mem_nhds p)] with n hn
    change ‖x.val n * (x.val n)⁻¹ - 1‖ = 0
    rw [mul_inv_cancel₀ (norm_pos_iff.mp hn),sub_self,norm_zero]
  let w : AbsoluteValue S ℝ := {
    toFun := norm
    nonneg' := norm_nonneg
    eq_zero' := fun _ => norm_eq_zero
    , add_le' := norm_add_le
    map_mul' := by
      intro a b
      obtain ⟨x,rfl⟩ := surj a
      obtain ⟨y,rfl⟩ := surj b
      rw [← map_mul,h,h,h,value_mul] }
  have ultra : IsNonarchimedean w := by
    intro a b
    obtain ⟨x,rfl⟩ := surj a
    obtain ⟨y,rfl⟩ := surj b
    rw [← map_add]
    exact le_of_tendsto_of_tendsto' (l _) ((l x).max (l y))
      fun n => IsUltrametricDist.norm_add_le_max (x.val n) (y.val n)
  let := field.toField
  exact ⟨S,inferInstance,⟨w,ultra⟩,q,surj,l⟩

variable {F u}

open Polynomial in
omit [IsUltrametricDist F] in
lemma algClosed [IsAlgClosed F] {S : Type} [Field S] (q : B F u →+* S)
    (h : Function.Surjective q) : IsAlgClosed S := by
  apply IsAlgClosed.of_exists_root
  intro g mg ig
  obtain ⟨p,rfl,d,m⟩ := lifts_and_degree_eq_and_monic (Polynomial.map_surjective q h g) mg
  let π (n : ℕ) : B F u →+* F := (Pi.evalRingHom _ n).comp (B F u).subtype
  choose x hx using fun n => IsAlgClosed.exists_root (p.map (π n))
    (by rw [m.degree_map,d]; exact ig.degree_pos.ne')
  have b : x ∈ B F u := by
    choose r hr using fun i => (p.coeff i).property
    let s := Finset.range p.natDegree
    refine ⟨s.sup r + 1, ?_⟩
    filter_upwards [(eventually_all_finset s).mpr fun i _ => hr i] with n hn
    refine ((hx n).norm_lt_cauchyBound (m.map _).ne_zero).le.trans ?_
    rw [cauchyBound,m.natDegree_map,(m.map _).leadingCoeff,nnnorm_one,div_one]
    refine add_le_add (Finset.sup_le fun i hi => ?_) le_rfl
    rw [coeff_map]
    exact (hn i hi).trans (Finset.le_sup (f := r) hi)
  let y : B F u := ⟨x,b⟩
  have e : p.eval y = 0 := by
    ext n
    change π n _ = 0
    rw [← eval_map_apply]
    exact hx n
  exact ⟨q y, by rw [eval_map_apply,e,map_zero]⟩

open Cardinal in
lemma to_complex [IsAlgClosed F] [CharZero F] (hF : #F = 𝔠) (u : Ultrafilter ℕ) :
    ∃ (_ : UltrametricAbsoluteValue ℂ) (q : B F u →+* ℂ), Function.Surjective q ∧
      ∀ x : B F u, Tendsto (fun n => ‖x.val n‖) u (𝓝 (ν (q x))) := by
  obtain ⟨S,_,_,q,h,g⟩ := field_exists F u
  let i := q.comp (const F u)
  have : IsAlgClosed S := algClosed q h
  have : CharZero S := charZero_of_injective_ringHom i.injective
  have card : #S = 𝔠 := by
    refine le_antisymm ((mk_le_of_surjective h).trans ((mk_subtype_le _).trans ?_))
      (hF ▸ mk_le_of_injective i.injective)
    simp [hF]
  obtain ⟨e⟩ : Nonempty (S ≃+* ℂ) := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [card]; exact aleph0_lt_continuum) (Cardinal.eq.mp (by rw [card,mk_complex]))
  let : UltrametricAbsoluteValue ℂ := {
    ν := ν.comp (f := e.symm.toRingHom) e.symm.injective
    ultrametric := by
      intro a b
      change ν (e.symm (a+b)) ≤ _
      rw [map_add]
      exact UltrametricAbsoluteValue.ultrametric .. }
  refine ⟨inferInstance,e.toRingHom.comp q, e.surjective.comp h, fun x => ?_⟩
  change Tendsto _ _ (𝓝 (ν (e.symm (e (q x)))))
  rw [e.symm_apply_apply]
  exact g x

lemma lift : NonarchimedeanPriceExtension := by
  intro p hp
  let u : Ultrafilter ℕ := .of atTop
  obtain ⟨v,q,h,g⟩ := to_complex (Deep.Leading.cp_card p) u
  have radius (t : ℝ) : ∃ z : ℂ, ν z = Real.exp t := by
    have c : Real.exp t ∈ closure (Set.range (norm : ℂ_[p] → ℝ)) :=
      mem_closure_iff_frequently.mpr
        ((Curves.DiskEstimates.frequently_norm ℂ_[p] (Real.exp_pos t)).mono fun _ ht => ht.2.2)
    obtain ⟨a,ha,la⟩ := mem_closure_iff_seq_limit.mp c
    choose x e using ha
    have hx : Tendsto (fun n => ‖x n‖) atTop (𝓝 (Real.exp t)) := by simp only [e]; exact la
    have l := hx.mono_left (Ultrafilter.of_le atTop)
    exact ⟨_,tendsto_nhds_unique (g ⟨x,mem_B l⟩) l⟩
  let m : UltralimitPriceModel ℂ (fun _ => ℂ_[p]) u := {
    R a x := ∃ y : B ℂ_[p] u, q y = a ∧ y.val = x
    total a := (h a).elim fun y e => ⟨_,y,e,rfl⟩
    zero := ⟨_,map_zero q,rfl⟩
    one := ⟨_,map_one q,rfl⟩
    neg := by rintro _ _ ⟨y,rfl,rfl⟩; exact ⟨_,map_neg q y,rfl⟩
    add := by rintro _ _ _ _ ⟨y,rfl,rfl⟩ ⟨z,rfl,rfl⟩; exact ⟨_,map_add q y z,rfl⟩
    mul := by rintro _ _ _ _ ⟨y,rfl,rfl⟩ ⟨z,rfl,rfl⟩; exact ⟨_,map_mul q y z,rfl⟩
    norm := by rintro _ _ ⟨y,rfl,rfl⟩; exact g y }
  let i := q.comp (const ℂ_[p] u)
  let c : LocalPriceExtension p := {
    ι := i
    norm z := tendsto_nhds_unique (g (const ℂ_[p] u z)) tendsto_const_nhds
    up P := m.price fun _ => P
    eq P _ _ _ L x := by
      have r : m.Vec (i ∘ x) (fun _ => x) := fun j => ⟨const ℂ_[p] u (x j),rfl,rfl⟩
      exact tendsto_nhds_unique (m.price_lim (fun _ => P) L r) tendsto_const_nhds
    congr P Q _ _ _ L M e := by
      funext x
      exact tendsto_nhds_unique_of_eventuallyEq
        (m.price_lim (fun _ => P) L (m.cast_vec x))
        (m.price_lim (fun _ => Q) M (m.cast_vec x)) (.of_forall fun _ => congrFun e _) }
  exact ⟨{ toUltrametricAbsoluteValue := v, surj := radius },⟨c⟩⟩

end ValueGroup

theorem NonarchimedeanPriceExtension.holds : NonarchimedeanPriceExtension := ValueGroup.lift

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.DyadicPairing
section

/-!
# Pairing finite-place weights at two rational primes

Apply the finite-place bound at a target prime and an auxiliary prime
with one of the two equal to 2. Summing over places above each prime
allows the Archimedean comparison to use the thermal saving at the
dyadic place.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places.Coupling
open Arith Filter Topology
open scoped Classical Matrix

variable {K : Subfield ℂ} {v : Profile}
variable {I X Y : Type} {L : Layout Plane X} {s : Finset Plane}

open TensorPrice

variable {LX : Layout Plane X} {LY : Layout Plane Y}
variable [NumberField K] {c : FinPlace K} {u w : ℝ}

variable {L' : Layout Plane X}

open MixedTate.Obstruction.Relay Crossing

lemma finite_column (p : Nat.Primes) :
    Set.Finite {c : FinPlace K | c.resPrime = p} :=
  ((Place.finite_base K (some p)).preimage (f := Place.fin)
    (fun _ _ _ _ => Place.fin.inj)).subset (fun _ h => congrArg some h)

lemma heaviest (p : Nat.Primes) {S : Finset (FinPlace K)}
    (cover : ∀ c : FinPlace K, c.resPrime = p → c ∈ S) (f : S → ℝ) :
    ∃ i : S, i.val.resPrime = p ∧
      weightedSum (fun j => if j.val.resPrime = p then f j else 0) ≤ f i := by
  let B := Finset.univ.filter (fun j : S => j.val.resPrime = p)
  have weight : ∑ j ∈ B, j.val.place.weight = 1 := by
    let e : S ↪ Place K :=
      ⟨fun j => j.val.place, fun _ _ h => Subtype.ext (Place.fin.inj h)⟩
    rw [← Place.sum_weight_base K (some p),
      finsum_eq_sum_of_support_subset _ (s := B.map e), Finset.sum_map]
    · exact Finset.sum_congr rfl fun j hj =>
        (ite_eq_left (congrArg some (Finset.mem_filter.mp hj).2)).symm
    · intro v hv
      have h : v.base = some p := of_not_not fun h => hv (ite_eq_right h)
      cases v with
      | inf => cases h
      | fin c =>
        have hc := Option.some.inj h
        exact Finset.mem_map.mpr ⟨⟨c,cover c hc⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,rfl⟩
  obtain ⟨i,hi,max⟩ := B.exists_max_image f (Finset.nonempty_iff_ne_empty.mpr fun he =>
    by simp [he] at weight)
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
  simp only [weightedSum,mul_ite,mul_zero,← Finset.sum_filter]
  rw [← one_mul (f i),← weight,Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (max j hj) (Place.weight_pos _).le

lemma pair_columns {p q : Nat.Primes} (ne : p ≠ q) :
    ∃ S : Finset (FinPlace K), ∀ f : S → ℝ, ∃ i j : S,
      i.val.resPrime = p ∧ j.val.resPrime = q ∧ weightedSum f ≤ f i + f j := by
  let S := ((finite_column (K := K) p).union (finite_column q)).toFinset
  have mem (c : FinPlace K) : c ∈ S ↔ c.resPrime = p ∨ c.resPrime = q := by simp [S]
  refine ⟨S, fun f => ?_⟩
  obtain ⟨i,hi,hp⟩ := heaviest p (fun c h => (mem c).mpr (.inl h)) f
  obtain ⟨j,hj,hq⟩ := heaviest q (fun c h => (mem c).mpr (.inr h)) f
  refine ⟨i,j,hi,hj,le_trans ?_ (add_le_add hp hq)⟩
  rw [← weightedSum_add]
  refine weightedSum_mono fun k => ?_
  rcases (mem _).mp k.property with h|h
  · simp [h,ne]
  · simp [h,ne.symm]

def tariff (p : Nat.Primes) (g : ℝ) :=
  if p.val = 2 then zinc 1 g else g * Real.log 2

namespace CoefficientWeight
variable (p q : Plane) (P : CoefficientWeight v c)

lemma pure [Finite X] [Nonempty X] {x : X → K}
    (hp : L.Pure x) {a} (ha : ∀ i, c.abv (x i) ≤ a) :
    P.ρ L x ≤ a :=
  (P.ceiling L ha).trans (mul_le_of_le_one_left
    ((c.abv.nonneg _).trans (ha (Classical.arbitrary _))) (cold_pure v hp))

lemma dy_bell {d : ℝ} (hd : 0 < d) (e : dist p q = d)
    (ht : c.resPrime.val = 2) (hr : P.HasTriangleBound) :
    P.ρ (ends p q) (bell K) ≤ Real.exp (zinc 1 (2*d) / 2) := by
  let L := ends p q
  let r (u : Ends) : K := (-2) * if u = (true,true) then 1 else 0
  have pure : L.Pure r := (L.pure_const (-2)).mul
    (Layout.pure_eq L.local_id (L.local_const L (true,true)))
  have small (u) : c.abv (r u) ≤ (2:ℝ)⁻¹ := by
    unfold r
    split
    · rw [mul_one, AbsoluteValue.map_neg]
      simpa [ht] using (FinPlace.abv_resPrime c).le
    · simp
  have one : P.ρ L 1 ≤ 1 := by
    exact P.pure (L.pure_const 1) (by simp)
  have eqn : bell K = 1 + r := by ext ⟨_|_,_|_⟩ <;> norm_num [bell,r]
  rw [eqn]
  apply (Real.rpow_le_rpow_iff (P.nn ..) (by positivity) (inv_pos.mpr hd)).mp
  have hz := zinc_soft hd 1
  rw [Real.rpow_one] at hz
  refine (hr hd ?_ (ends_supp p q) 1 r).trans (le_trans ?_ hz)
  · simp [Cap.width_pair,e]
  · exact add_le_add (Real.rpow_le_one (P.nn ..) one (by positivity))
      (Real.rpow_le_rpow (P.nn ..) (P.pure pure small) (by positivity))

lemma hit (h : p ≠ q) (hr : P.HasTriangleBound) (hv : v.Tight) :
    P.ρ (stage p q) (strike K) ≤ Real.exp (tariff c.resPrime (dist p q)) := by
  unfold tariff
  split
  next ht =>
    let m := midpoint ℝ p q
    have loc : (stage p q).Local ((ends p m).prod (ends q m))
        (fun u => ((u.1.1,u.2), (u.1.2,u.2))) :=
      fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,⟨e.1.2,e.2⟩⟩
    have hp := half_pos (dist_pos.mpr h)
    refine (P.pull loc (tmul (bell K) (bell K))).trans ?_
    rw [P.mul]
    refine (mul_le_mul (P.dy_bell p m hp (left ..) ht hr) (P.dy_bell q m hp (right ..) ht hr)
      (P.nn ..) (by positivity)).trans ?_
    rw [← Real.exp_add,add_halves,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [two_exp]
  refine (P.ceiling _ (b := 1) (fun i => ?_)).trans ?_
  · rcases strike_sign K i with e|e <;> simp [e]
  rw [mul_one]
  exact cold_strike K p q hv

end CoefficientWeight

variable [Fintype I] [Fintype X] [Nonempty X] {a r : ℝ}

lemma CoefficientWeight.turn (P : CoefficientWeight v c) (hr : P.HasTriangleBound) (hv : v.Tight)
    (b : Braid L L' I) {x : X → K} (hx : NonzeroIntegral x) :
    P.log b.deck (b.turn x) ≤ ∑ i, tariff c.resPrime (b.gap i) + P.log L x := by
  refine P.log_le (b.sturdy hx).ne hx.ne ?_
  have loc : b.deck.Local (L.prod b.boards) (fun z => (z.1,b.key z)) :=
    (L.local_fst _).prod b.here
  refine (P.pull loc (tmul x (tpi (fun _ => strike K)))).trans ?_
  rw [P.mul,P.prod,mul_comm,Real.exp_sum]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => P.nn ..)
    (fun i _ => P.hit _ _ (b.pos i) hr hv)) (P.nn ..)

omit [NumberField K] [Nonempty X] in
lemma ArchimedeanNormBound.turn (b : Braid L L' I) {x : X → K} (ha : ArchimedeanNormBound x a) :
    ArchimedeanNormBound (b.turn x) (a + ∑ _ : I, Real.log 2 / 2) := by
  intro σ
  have mag r : ‖realises K σ ((b.turn x) r)‖ = ‖realises K σ (x r.1)‖ := by
    rw [Braid.turn,map_mul,norm_mul,tpi,map_prod,norm_prod,Finset.prod_eq_one,mul_one]
    intro i _
    rcases strike_sign K (b.key r i) with h|h <;> simp [h]
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [Real.exp_add,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (eu_nonneg _) (ha σ) _) (sq_nonneg _))
  rw [eu_sq,eu_sq,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Real.exp_nat_mul,pow_right_comm, sq (Real.exp _), ← Real.exp_add,add_halves,
      Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [Finset.sum_mul]; simp [mag,mul_comm]

lemma pair_q (p : Nat.Primes) :
    ∃ q : Nat.Primes, p ≠ q ∧ ∀ g, tariff p g + tariff q g +
      reward 1 g + Real.log 2 / 2 + 2 * (g * Real.log 2) = 0 := by
  by_cases h : p.val = 2
  · exact ⟨⟨3, by decide⟩, by rintro rfl; simp at h,
      fun g => by simp [tariff,h,zinc,reward]; ring⟩
  · exact ⟨⟨2, by decide⟩, by rintro rfl; exact h rfl,
      fun g => by simp [tariff,h,zinc,reward]; ring⟩

variable [Gauge.ScalarCover.{0}] (relay : Principle) (hv : Seed v)
include relay hv

lemma reap (p : Nat.Primes)
    (b : Braid L L' I) {x : X → K} (hx : NonzeroIntegral x) (ha : ArchimedeanNormBound x a) :
    ∃ (c : FinPlace K) (P : CoefficientWeight v c), c.resPrime = p ∧ P.HasTriangleBound ∧ P.IsExtremal ∧
      2 * frost v L' x - frost v L x + ∑ i, reward 1 (b.gap i) ≤ P.log L x + a := by
  obtain ⟨q,ne,eq⟩ := pair_q p
  obtain ⟨S,hS⟩ := pair_columns (K := K) ne
  obtain ⟨ps,h,s⟩ := exists_extremalWeights (S := S) relay hv b.deck (b.sturdy hx) (ha.turn b)
  obtain ⟨i,j,hi,hj,e⟩ := hS (fun i =>
    (leaf ps i).log b.deck (b.turn x) - frost v b.deck (b.turn x))
  have net := h.trans (add_le_add le_rfl e)
  refine ⟨_,leaf ps i,hi,(ps i).property,s i,?_⟩
  have pi := (leaf ps i).turn (ps i).property hv.tight b hx
  have pj := (leaf ps j).turn (ps j).property hv.tight b hx
  rw [hi] at pi; rw [hj] at pj
  have eqn := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => eq (b.gap i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at eqn
  linarith only [net,pi,pj,(leaf ps j).sturdy L hx,b.frost_turn hv.tight hx,eqn]

omit relay hv

def HasColdPriceBound (v : Profile) (c : FinPlace K) :
    letI := placeNorm c; NonarchimedeanPrice K 1 → Prop :=
  letI := placeNorm c
  fun P => ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x : X → K),
    P.ρ L x ≤ cold v L x * vectorSupNorm x

include relay hv

theorem available (c : FinPlace K) : ∃ P, HasColdPriceBound v c P := by
  have ha : ArchimedeanNormBound (1 : Unit → K) 0 := by
    intro σ
    rw [show realises K σ ∘ (1 : Unit → K) = Pi.single () 1 from by ext ⟨⟩; simp,
        eu_single,norm_one,Real.exp_zero]
  obtain ⟨ps,_,s⟩ := exists_extremalWeights (S := {c}) relay hv ground sturdy_ground ha
  let i : ({c} : Finset (FinPlace K)) := ⟨c,Finset.mem_singleton_self _⟩
  let := placeNorm c
  exact ⟨(leaf ps i).toNonarchimedeanPrice hv.tight (ps i).property (s i),
    fun L x => (leaf ps i).ceiling L (norm_le_vectorSupNorm x)⟩

theorem exists_price_of_bridge (p : Nat.Primes)
    (hm : Move 1 L L' r)
    {x : X → K} (hx : NonzeroIntegral x) (ha : ArchimedeanNormBound x a) {d} (hd : d < r) :
    ∃ c : FinPlace K, c.resPrime = p ∧
      letI := placeNorm c
      ∃ P, HasColdPriceBound v c P ∧
        2 * frost v L' x - frost v L x + d ≤ P.log L x + a := by
  obtain ⟨Y,_,_,z,J,_,b,h⟩ := GridMoves.weave hm hd
  obtain ⟨c,P,e,rel,s,money⟩ := reap relay hv p b
    (sturdy_prod (fun _ : Y => hx)) (ArchimedeanNormBound.prod (fun _ : Y => ha))
  rw [frost_prod v _ (fun _ => hx.ne), frost_prod v _ (fun _ => hx.ne),
    P.log_prod _ (fun _ => hx.ne)] at money
  obtain ⟨y,_,top⟩ := Finset.univ.exists_max_image
    (fun y => P.log (L.map (z y + ·)) x) Finset.univ_nonempty
  have bound := Finset.sum_le_sum top
  simp only [frost_shift hv.toTightConic.stable, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    at money bound
  let := placeNorm c
  refine ⟨c,e,(P.toNonarchimedeanPrice hv.tight rel s).translate (z y), ?_, ?_⟩
  · intro B _ _ N t
    rw [NonarchimedeanPrice.translate_ρ,cold,← hv.toTightConic.stable N _ (z y)]
    exact P.ceiling _ (norm_le_vectorSupNorm t)
  · rw [NonarchimedeanPrice.translate_log]
    change _ ≤ P.log (L.map (z y + ·)) x + a
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card Y)
    linarith only [money,h,bound]

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.JointWeights
section

/-!
# Extending finite-place weights to p-adic complex numbers

Use agreement on the algebraic numbers and their density in the
completed algebraic closure of ℚₚ. An ultralimit extends the
finite-place weights from number fields to the completion.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places.Coupling
open Arith Filter Topology
open scoped Classical Matrix

variable {K : Subfield ℂ} {v : Profile}
variable {I X Y : Type} {L : Layout Plane X} {s : Finset Plane}

open Places MixedTate.Obstruction.Relay IntermediateField

abbrev Index := Finset alpha
abbrev filterU : Ultrafilter Index := Ultrafilter.of atTop
abbrev slack (i : Index) : ℝ := 1 / (i.card + 1)

variable {p : ℕ} [Fact p.Prime]

abbrev ComplexPadicEquiv (p : ℕ) [Fact p.Prime] := ℂ ≃ₐ[ℚ] ℂ_[p]

def Extend (K : Subfield ℂ) :=
  ∀ f : K →+* ℂ, ∃ σ : Arch, ∀ z : K, σ z = f z

lemma field_of (s : Set ℂ) (hs : s.Finite) (ha : s ⊆ alpha) :
    ∃ K : Subfield ℂ, NumberField K ∧ s ⊆ K ∧ Extend K := by
  have : Fintype s := hs.fintype
  have alg (z : ℂ) (hz : z ∈ s) : IsIntegral ℚ z :=
    (mem_algebraicClosure_iff.mp (ha hz)).isIntegral
  let K := (adjoin ℚ s).toSubfield
  have : FiniteDimensional ℚ K := finiteDimensional_adjoin alg
  exact ⟨K,.mk,subset_adjoin .., fun f => Fields.exists_extend_adjoin hs f.toRatAlgHom⟩

abbrev Grows (k : Index → Subfield ℂ) :=
  ∀ (i : Index), ∀ z : alpha, z ∈ i → (z : ℂ) ∈ k i

lemma grow (s : Set ℂ) (hs : s.Finite) (ha : s ⊆ alpha) :
    ∃ k : Index → Subfield ℂ, (∀ i, NumberField (k i)) ∧ Grows k ∧
      (∀ i, s ⊆ k i) ∧ ∀ i, Extend (k i) := by
  choose k kn inc ext using fun i : Index =>
    field_of _ (hs.union (i.finite_toSet.image Subtype.val)) (Set.union_subset ha
      (by rintro _ ⟨z,_,rfl⟩; exact z.property))
  exact ⟨k,kn,fun i z hz => inc i (.inr ⟨_,hz,rfl⟩),
    fun i _ h => inc i (.inl h),ext⟩

lemma slack_lim : Tendsto slack filterU (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_card_atTop_atTop).mono_left
    (Ultrafilter.of_le _)

lemma here (z : alpha) : ∀ᶠ i in (filterU : Filter Index), z ∈ i :=
  Ultrafilter.of_le _ (eventually_finset_mem_atTop z)

abbrev Matches [NumberField K] (c : FinPlace K) (σ : ComplexPadicEquiv p) :=
  ∀ z : K, c.abv z = ‖σ z‖

lemma matched [NumberField K] (e : ComplexPadicEquiv p) (ext : Extend K) (c : PPlace K p) :
    ∃ σ : ComplexPadicEquiv p, Matches c.val σ := by
  let f := (algebraMap _ ℂ_[p]).comp c.embedding
  obtain ⟨τ,h⟩ := ext (e.symm.toRingEquiv.toRingHom.comp f)
  refine ⟨τ.trans e, fun z => ?_⟩
  simp [h,f]

abbrev Converges (s : Index → ComplexPadicEquiv p) (σ : ComplexPadicEquiv p) :=
  ∀ z ∈ alpha, ∀ᶠ i in filterU, s i z = σ z

lemma both_lim (e : ComplexPadicEquiv p) (s : Index → ComplexPadicEquiv p) : ∃ σ, Converges s σ := by
  let g i := galRes ((s i).trans e.symm)
  obtain ⟨τ,h⟩ := galRes_surjective (filterU.map g).lim
  have lim : Tendsto g filterU (𝓝 (galRes τ)) := by
    rw [h]
    exact (filterU.map g).le_nhds_lim
  refine ⟨τ.trans e, fun z hz => ?_⟩
  filter_upwards [tendsto_krull_iff.mp lim ⟨z,hz⟩ (Algebra.IsAlgebraic.isAlgebraic _)]
    with i hi
  simpa [g] using congrArg e (congrArg Subtype.val hi)

/-- Approximate at index i with a closest candidate from the finite set. -/
lemma approximate {k : Index → Subfield ℂ} (inc : Grows k)
    {s : Index → ComplexPadicEquiv p} {σ : ComplexPadicEquiv p} (lim : Converges s σ) (a : ℂ_[p]) :
    ∃ y : ∀ i, k i, Tendsto (fun i => s i (y i)) filterU (𝓝 a) := by
  have each (i : Index) : ∃ y : k i, ∀ z : alpha, z ∈ i →
      dist (s i y) a ≤ dist (s i z) a := by
    rcases i.eq_empty_or_nonempty with rfl|ne
    · exact ⟨0,by simp⟩
    obtain ⟨z,hz,best⟩ := i.exists_min_image (fun z => dist (s i z) a) ne
    exact ⟨⟨_,inc i z hz⟩,best⟩
  choose y hy using each
  refine ⟨y, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have dense : DenseRange (fun z : alpha => σ z) :=
    Local.denseRange_qbar_cp (σ.toRingEquiv.toRingHom.comp alpha.subtype)
  obtain ⟨z,hz⟩ := dense.exists_dist_lt a he
  filter_upwards [here z,lim _ z.property] with i hi e
  exact (hy i z hi).trans_lt (by rwa [e,dist_comm])

abbrev Quote [NumberField K] (c : FinPlace K) :=
  letI := placeNorm c; NonarchimedeanPrice K 1

lemma clearing_house {k : Index → Subfield ℂ} [∀ i, NumberField (k i)] (inc : Grows k)
    {s : Index → ComplexPadicEquiv p} {σ : ComplexPadicEquiv p} (lim : Converges s σ)
    {c : ∀ i, FinPlace (k i)} (fit : ∀ i, Matches (c i) (s i))
    {P : ∀ i, Quote (c i)} (save : ∀ i, HasColdPriceBound v (c i) (P i)) :
    ∃ Q, AdmissiblePadicPrice Q v σ ∧ ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
      (x : X → ℂ) (y : ∀ i, X → k i),
      (∀ j, x j ∈ alpha) → (∀ i, (k i).subtype ∘ y i = x) →
      Tendsto (fun i => letI := placeNorm (c i); (P i).ρ L (y i)) filterU (𝓝 (Q.ρ L (σ ∘ x))) := by
  let : ∀ i, UltrametricAbsoluteValue (k i) := fun i => placeNorm (c i)
  let f i := (s i).toRingEquiv.toRingHom.comp (k i).subtype
  let m : UltralimitPriceModel ℂ_[p] (fun i => k i) filterU := {
    R a x := Tendsto (fun i => f i (x i)) filterU (𝓝 a)
    total := approximate inc lim
    zero := by simp
    one := by simp
    neg h := by simpa using h.neg
    add h g := by simpa using h.add g
    mul h g := by simpa using h.mul g
    norm h := h.norm.congr (fun i => (fit i _).symm) }
  have read {X : Type} (x : X → ℂ) (hx : ∀ j, x j ∈ alpha)
      (y : ∀ i, X → k i)
      (hy : ∀ᶠ i in filterU, (k i).subtype ∘ y i = x) : m.Vec (σ ∘ x) y := by
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [lim _ (hx j),hy] with i e h
    exact ((congrArg (s i) (congrFun h j)).trans e).symm
  refine ⟨m.price P, ⟨?_⟩, fun L x y hx hy => m.price_lim P L (read x hx y (.of_forall hy))⟩
  intro X _ _ L x hx
  let y (i) j : k i := if h : x j ∈ k i then ⟨_,h⟩ else 0
  have hy : ∀ᶠ i in filterU, (k i).subtype ∘ y i = x := by
    filter_upwards [eventually_all.mpr (fun j => here ⟨_,hx j⟩)] with i hi
    funext j; simp [y,show x j ∈ k i from inc i _ (hi j)]
  have h := read x hx y hy
  rw [Real.rpow_one]
  refine le_of_tendsto_of_tendsto (m.price_lim P L h) ((m.eu h).const_mul _) ?_
  filter_upwards [hy] with i hi
  simpa only [cold,hi] using save i L (y i)

theorem bootstrap [Gauge.ScalarCover.{0}] (relay : Principle)
    (e : ℂ ≃ₐ[ℚ] ℂ_[p]) (hv : Seed v) : PadicProfilePrices p v := by
  refine ⟨hv.toTightConic, fun σ => ?_, ?_⟩
  · obtain ⟨k,kn,inc,_⟩ := grow ∅ Set.finite_empty (Set.empty_subset _)
    let f i := σ.toRingEquiv.toRingHom.comp (k i).subtype
    let c i := (PPlace.ofHom p (f i)).val
    choose P save using fun i => available relay hv (c i)
    obtain ⟨Q,hQ,_⟩ := clearing_house inc (s := fun _ => σ) (σ := σ)
      (fun _ _ => .of_forall fun _ => rfl) (fun i => PPlace.abv_ofHom p (f i)) save
    exact ⟨Q,hQ⟩
  intro X _ _ L L' r hm x hx ints
  obtain ⟨k,kn,inc,lies,ext⟩ := grow _ (Set.finite_range x)
    (by rintro _ ⟨j,rfl⟩; exact integral_mem (ints j))
  let y (i) j : k i := ⟨_,lies i ⟨j,rfl⟩⟩
  have hy (i) : NonzeroIntegral (y i) :=
    ⟨fun h => hx (funext fun j => congrArg Subtype.val (congrFun h j)),
      fun j => isIntegral_algebraMap_iff.mp (ints j)⟩
  obtain ⟨τ,ha⟩ := ArchimedeanNormBound.at_max (hy ∅).ne
  let a := Real.log (eu (τ ∘ x))
  have bill (i) : ArchimedeanNormBound (y i) a := ha
  have each (i) : ∃ (s : ComplexPadicEquiv p) (c : FinPlace (k i)) (P : Quote c),
      Matches c s ∧ HasColdPriceBound v c P ∧
      letI := placeNorm c; due v L L' x (r - slack i) ≤ P.log L (y i) + a := by
    obtain ⟨c,hc,P,save,h⟩ := exists_price_of_bridge relay hv ⟨p,Fact.out⟩ hm (hy i) (bill i)
      (sub_lt_self r (show 0 < slack i by unfold slack; positivity))
    obtain ⟨s,hs⟩ := matched e (ext i) ⟨c,congrArg Subtype.val hc⟩
    exact ⟨s,c,P,hs,save,h⟩
  choose s c P fit save due_le using each
  obtain ⟨σ,lim⟩ := both_lim e s
  obtain ⟨Q,hQ,conv⟩ := clearing_house inc lim fit save
  refine ⟨σ,Q,τ,hQ,?_⟩
  have ne : σ ∘ x ≠ 0 := by simpa [funext_iff] using hx
  have h := (conv L x y (fun j => integral_mem (ints j)) (fun _ => rfl)).log (Q.pos L ne).ne'
  have l : Tendsto (fun i => due v L L' x (r - slack i)) filterU (𝓝 (due v L L' x r)) := by
    simpa [due] using (slack_lim.const_sub r).const_add (2 * ice v L' x - ice v L x)
  exact le_of_tendsto_of_tendsto' l (h.add_const a) due_le

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel Arith

theorem JointArchimedeanPadicPrices.exists_of_heightObstruction (src : TensorHeight.HeightObstruction) (pay : ThermalPrice.BridgeBound)
    [Gauge.ScalarCover.{0}] (relay : MixedTate.Obstruction.Relay.Principle)
    (worlds : ComplexPadicIsomorphism) : JointArchimedeanPadicPrices := by
  intro p _
  obtain ⟨v,h⟩ := Places.Coupling.seed src pay
  exact ⟨v,h,bootstrap relay (worlds p).some h⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
