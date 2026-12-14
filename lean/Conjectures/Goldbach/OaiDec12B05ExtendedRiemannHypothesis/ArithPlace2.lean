import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Height.NumberField
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithAdelicDefs
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PadicLogarithmsLog
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithLocal

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Arith/Place/Product.lean -/
section

/- # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean. -/

section
noncomputable section

open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj

lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]

lemma finsum_split {M : Type*} [AddCommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ v, f v = (∑ w : InfinitePlace K, f (inf w)) + ∑ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finsum_mem_univ f, ← he, finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finsum_mem_range inf_injective, finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]

lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx

lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]

end Place

open Function

section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}

lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))

lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl

lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))

lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)

end

namespace Emb

local instance instPrimes_fact :
    ∀ (p : Nat.Primes), Fact (Nat.Prime ↑p) :=
  @primes_fact

/- Place induced by an embedding. -/
def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place

lemma place_none (σ : K →+* ℂ) : place ⟨none, σ⟩ = .inf (.mk σ) := rfl

lemma place_some (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val) :
    place ⟨some p, σ⟩ = (PPlace.ofEmb σ).place := rfl

@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)

@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)

lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)

lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff

lemma place_surjective : Surjective (place (K := K)) := by
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩

lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim

variable {E : Type*} [Field E]

lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp

lemma light_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ => f σ.place :=
  light_comp_place (RingHom.id K) f hf

variable [CharZero E] [Algebra.IsAlgebraic ℚ E]

lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)

lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)

lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf

end Emb

namespace Place

lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v

lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm

lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (ite_eq_right (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh

lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)

lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm

lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b

lemma hasFiniteSupport_base {M : Type*} [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun v : Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b

lemma weighted_base (K : Type*) [Field K] [NumberField K]
    {f : Option Nat.Primes → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : Place K, v.weight * f v.base) = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v : Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K := K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          change (if _ then v.weight * _ else _) = _
          split <;> simp_all
       _ = _ := by rw [sum_weight_base, one_mul]

lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (ite_eq_right h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl

lemma inv_finrank_le_weight (v : Place K) : (Module.finrank ℚ K : ℝ)⁻¹ ≤ v.weight := by
  rw [weight, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)

lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one

@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos

@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]

lemma sum_weight_inf (K : Type*) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (inf v).weight) = 1 := by
  have hf : HasFiniteSupport (fun w : Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (ite_eq_right h)
  rw [← sum_weight_base K none, finsum_split hf]
  simp

end Place

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/Residue.lean -/
section

/- # Residue field of a completion -/

section
noncomputable section

open NumberField IsLocalRing

namespace OAI.NumberTheory.Transcendence.Arith
open Local

variable {K : Type*} [Field K] [NumberField K]

namespace FinPlace

variable (v : FinPlace K)

/- Map on integers. -/
def intHom : 𝓞 K →+* integers v.place.Completion :=
  ((algebraMap K v.place.Completion).comp (algebraMap (𝓞 K) K)).codRestrict _
    (fun x => mem_integers.mpr (by
      rw [RingHom.comp_apply, Place.norm_algebraMap]; exact abv_le_one v x))

@[simp] lemma coe_intHom (x : 𝓞 K) :
    (v.intHom x : v.place.Completion) = algebraMap K _ (x:K) := rfl

lemma norm_intHom (x : 𝓞 K) : ‖v.intHom x‖ = v.abv (x:K) :=
  v.place.norm_algebraMap x

lemma denseRange_intHom : DenseRange v.intHom :=
  fun y => Metric.mem_closure_iff.mpr fun _ h => by
    obtain ⟨x,hx⟩ := v.approx_integer y y.prop h
    exact ⟨_, ⟨x,rfl⟩, by rw [dist_comm, dist_eq_norm_sub]; exact hx⟩

/- Reduction to the residue field. -/
def red : 𝓞 K →+* res v.place.Completion :=
  (residue _).comp v.intHom

lemma red_surjective : Function.Surjective v.red := by
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  obtain ⟨z,hz⟩ := v.approx_integer x x.prop zero_lt_one
  exact ⟨z,residue_eq_iff_norm.mpr hz⟩

@[simp] lemma red_eq_zero (x : 𝓞 K) : v.red x = 0 ↔ x ∈ v.asIdeal := by
  rw [red, RingHom.comp_apply, residue_eq_zero_iff_norm, norm_intHom, abv_lt_one_iff]

lemma ker_red : RingHom.ker v.red = v.asIdeal :=
  Ideal.ext fun _ => red_eq_zero ..

def residueEquiv : 𝓞 K ⧸ v.asIdeal ≃+* res v.place.Completion :=
  (Ideal.quotEquivOfEq v.ker_red.symm).trans
    (RingHom.quotientKerEquivOfSurjective v.red_surjective)

@[simp] lemma residueEquiv_mk (x : 𝓞 K) :
    v.residueEquiv (Ideal.Quotient.mk _ x) = v.red x := by
  rw [residueEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

lemma card_res : Nat.card (res v.place.Completion) = v.asIdeal.absNorm :=
  by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr v.residueEquiv.toEquiv.symm

end FinPlace

lemma PPlace.card_res {p : ℕ} (v : PPlace K p) :
    Nat.card (res v.place.Completion) = v.val.asIdeal.absNorm :=
  v.val.card_res

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/RelativeLemmas.lean -/
section

/- # Basic facts on places in extensions -/

section
noncomputable section

open NumberField Function Filter Topology
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}

/- Fibre over a place. -/
abbrev Above (i : K →+* L) (v : Place K) := {w // comap i w = v}

instance (i : K →+* L) (v : Place K) : Fintype (Above i v) :=
  (finite_comap i v).fintype
instance (i : K →+* L) (v : Place K) : Nonempty (Above i v) := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  exact ⟨w, hw⟩

lemma finrank_eq (h : w.comap i = v) :
    letI := mapAlgebra i h
    Module.finrank v.Completion w.Completion = w.relDeg i := by
  rw [relDeg, deg_eq_mul_finrank i h, h, Nat.mul_div_cancel_left _ v.deg_pos]

lemma deg_eq (h : w.comap i = v) : w.deg = v.deg * w.relDeg i := by
  rw [deg_eq_mul_finrank i h, finrank_eq h]

lemma relDeg_pos (i : K →+* L) (w : Place L) : 0 < w.relDeg i :=
  Nat.pos_of_mul_pos_left ((deg_eq (i := i) rfl (w := w)) ▸ w.deg_pos)

@[simp] lemma relDeg_id (v : Place K) : v.relDeg (RingHom.id K) = 1 := by
  rw [relDeg, comap_id, Nat.div_self v.deg_pos]

lemma relDeg_comp (i : K →+* L) (j : L →+* M) (u : Place M) :
    u.relDeg (j.comp i) = (u.comap j).relDeg i * u.relDeg j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).deg_pos
  rw [← deg_eq (i := j.comp i) rfl, u.comap_comp, ← mul_assoc, ← deg_eq (i := i) rfl,
    ← deg_eq (i := j) rfl]

lemma relDeg_equiv (e : K ≃+* L) (w : Place L) : w.relDeg e.toRingHom = 1 := by
  have := relDeg_comp e.symm.toRingHom e.toRingHom w
  rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id L from
    RingHom.ext e.apply_symm_apply, relDeg_id] at this
  exact Nat.eq_one_of_mul_eq_one_left this.symm

lemma sum_weight_above (i : K →+* L) (v : Place K) :
    ∑ w : Above i v, w.val.weight = v.weight := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp only [finsum_eq_if]
  exact sum_weight_comap i v

lemma mul_relDeg_weight [Algebra K L] (h : w.comap (algebraMap K L) = v) :
    w.relDeg (algebraMap K L) * v.weight = Module.finrank K L * w.weight := by
  have h1 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h2 : (Module.finrank K L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [weight, weight, deg_eq h, ← Module.finrank_mul_finrank ℚ K L]
  push_cast
  field_simp

lemma sum_relDeg (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : Place K) :
    ∑ w : Above (algebraMap K L) v, w.val.relDeg (algebraMap K L) = Module.finrank K L := by
  apply_fun (Nat.cast : ℕ → ℝ)
  · apply mul_right_cancel₀ v.weight_pos.ne'
    rw [Nat.cast_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun w _ => mul_relDeg_weight w.property).trans ?_
    rw [← Finset.mul_sum, sum_weight_above]
  · exact Nat.cast_injective

lemma denseRange_algebraUnits (v : Place K) : DenseRange v.algebraUnits := by
  intro x
  rw [mem_closure_iff]
  intro s hs hx
  obtain ⟨y, z, hz, he⟩ := v.denseRange_algebraMap.exists_mem_open
    (Units.isOpenMap_val _ hs) (Set.Nonempty.image _ ⟨x, hx⟩)
  have hy : y ≠ 0 := by
    rintro rfl
    exact z.ne_zero (he.trans (map_zero _))
  exact ⟨z, hz, Units.mk0 y hy, Units.ext he.symm⟩

lemma continuous_mapUnits (h : w.comap i = v) : Continuous (mapUnits h) :=
  Units.continuous_map (continuous_map i h)

@[simp] lemma coe_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    (mapUnits h x : w.Completion) = map i h x := rfl

lemma norm_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    ‖(mapUnits h x : w.Completion)‖ = ‖(x : v.Completion)‖ := norm_map i h x

lemma mapUnits_injective (h : w.comap i = v) : Injective (mapUnits h) :=
  fun _ _ he => Units.ext ((map i h).injective (congrArg Units.val he))

@[simp] lemma mapUnits_algebraUnits (h : w.comap i = v) (x : Kˣ) :
    mapUnits h (v.algebraUnits x) = w.algebraUnits (Units.map i.toMonoidHom x) :=
  Units.ext (map_algebraMap i h x)

lemma mapUnits_comp (h : w.comap i = v) (h' : u.comap j = w) (x : v.Completionˣ) :
    mapUnits (comap_comp_eq h h') x = mapUnits h' (mapUnits h x) :=
  Units.ext (map_comp_apply i j h h' x)

lemma mapUnits_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    mapUnits h = mapUnits h' := by subst k; rfl

@[simp] lemma mapUnits_id (v : Place K) (x : v.Completionˣ) :
    mapUnits v.comap_id x = x := Units.ext (DFunLike.congr_fun (map_id v) x.val)

lemma mapUnits_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x : v.Completionˣ) :
    mapUnits (comap_symm_eq e h) (mapUnits h x) = x :=
  Units.ext (map_symm_apply_apply e h x)

lemma coe_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    letI := mapAlgebra i h
    (normMap h x : v.Completion) = Algebra.norm v.Completion (x : w.Completion) := rfl

lemma normMap_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    normMap h (mapUnits h x) = x ^ w.relDeg i := by
  let := mapAlgebra i h
  apply Units.ext
  rw [← finrank_eq h]
  exact Algebra.norm_algebraMap x.val

lemma mapAlgebra_comp_tower (h : w.comap i = v) (h' : u.comap j = w) :
    letI := mapAlgebra i h
    letI := mapAlgebra j h'
    letI := mapAlgebra (j.comp i) (comap_comp_eq h h')
    IsScalarTower v.Completion w.Completion u.Completion := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  exact IsScalarTower.of_algebraMap_eq (map_comp_apply i j h h')

lemma normMap_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    normMap h = normMap h' := by subst k; rfl

lemma normMap_comp (h : w.comap i = v) (h' : u.comap j = w) (x : u.Completionˣ) :
    normMap (comap_comp_eq h h') x = normMap h (normMap h' x) := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  have := mapAlgebra_comp_tower h h'
  exact Units.ext Algebra.norm_norm.symm

@[simp] lemma normMap_id (v : Place K) (x : v.Completionˣ) :
    normMap v.comap_id x = x := by simpa using normMap_mapUnits v.comap_id x

lemma normMap_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    normMap h = mapUnits (comap_symm_eq e h) := by
  refine MonoidHom.ext fun x => ?_
  rw [← mapUnits_symm e.symm (comap_symm_eq e h) x]
  change normMap h (mapUnits h _) = mapUnits _ (mapUnits h _)
  rw [normMap_mapUnits, mapUnits_symm e, relDeg_equiv, pow_one]

lemma mapUnits_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    mapUnits h = normMap (comap_symm_eq e h) := (normMap_equiv e.symm _).symm

lemma normMap_mapEquiv {F : Type*} [Field F] [NumberField F]
    {k : M →+* F} {z : Place F} (e : K ≃+* M) (e' : L ≃+* F)
    (hi : w.comap i = v) (hk : z.comap k = u)
    (he : u.comap e.toRingHom = v) (he' : z.comap e'.toRingHom = w)
    (h : ∀ x, k (e x) = e' (i x)) (x : w.Completionˣ) :
    normMap hk (mapUnits he' x) = mapUnits he (normMap hi x) := by
  rw [mapUnits_equiv e', mapUnits_equiv e, ← normMap_comp, ← normMap_comp]
  refine DFunLike.congr_fun (normMap_congr (RingHom.ext fun y => ?_) _ _) x
  change e'.symm (k y) = i (e.symm y)
  apply e'.injective
  rw [← h, e'.apply_symm_apply, e.apply_symm_apply]

end Place

section norm
variable (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    {E : Type*} [NormedField E] [NormedAlgebra F E] [FiniteDimensional F E]

omit [FiniteDimensional F E] in
lemma continuous_algebraNorm : Continuous (Algebra.norm F : E →* F) :=
  ContinuousLinearMap.continuous_det.comp (ContinuousLinearMap.mul F E).continuous

lemma norm_algebraNorm (x : E) : ‖Algebra.norm F x‖ = ‖x‖ ^ Module.finrank F E := by
  have lower (y : E) (h : Algebra.norm F y = 1) : 1 ≤ ‖y‖ := by
    by_contra! hy
    have t := ((continuous_algebraNorm F).tendsto _).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy)
    simp only [Function.comp_def, map_pow, h, one_pow, Algebra.norm_zero] at t
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)
  obtain rfl | hx := eq_or_ne x 0
  · rw [Algebra.norm_zero, norm_zero, norm_zero, zero_pow Module.finrank_pos.ne']
  let y := x ^ Module.finrank F E / algebraMap F E (Algebra.norm F x)
  have h0 : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hy : Algebra.norm F y = 1 := by
    dsimp only [y]
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv,
      Algebra.norm_algebraMap, map_pow, mul_inv_cancel₀ (pow_ne_zero _ h0)]
  have hy' := lower y⁻¹ (by rw [Algebra.norm_inv, hy, inv_one])
  rw [norm_inv, one_le_inv₀ (zero_lt_one.trans_le (lower y hy))] at hy'
  have hh := le_antisymm (lower y hy) hy'
  dsimp only [y] at hh
  rw [norm_div, norm_pow, norm_algebraMap', eq_div_iff (norm_ne_zero_iff.mpr h0), one_mul] at hh
  exact hh

end norm

namespace Place

variable {i : K →+* L} {v : Place K} {w : Place L}

lemma continuous_normMap (h : w.comap i = v) : Continuous (normMap h) := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  exact Units.continuous_map (continuous_algebraNorm _)

lemma norm_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    ‖(normMap h x : v.Completion)‖ = ‖(x : w.Completion)‖ ^ w.relDeg i := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  rw [← finrank_eq h]
  exact norm_algebraNorm _ x.val

end Place

namespace FinPlace

open Place

variable (v : FinPlace K)

lemma ord_inv (x : (fin v).Completionˣ) : v.ord x⁻¹ = -v.ord x :=
  map_inv v.ordHom x

lemma ord_pow (x : (fin v).Completionˣ) (n : ℕ) : v.ord (x ^ n) = n * v.ord x :=
  map_pow v.ordHom x n

lemma ord_zpow (x : (fin v).Completionˣ) (n : ℤ) : v.ord (x ^ n) = n * v.ord x :=
  map_zpow v.ordHom x n

lemma ord_div (x y : (fin v).Completionˣ) : v.ord (x / y) = v.ord x - v.ord y :=
  map_div v.ordHom x y

lemma ord_eq_zero_iff (x : (fin v).Completionˣ) :
    v.ord x = 0 ↔ ‖(x : (fin v).Completion)‖ = 1 := by simp [ord_eq_iff]

lemma ord_nonneg_iff (x : (fin v).Completionˣ) :
    0 ≤ v.ord x ↔ ‖(x : (fin v).Completion)‖ ≤ 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).le_iff_le,
    neg_nonpos]

lemma ord_pos_iff (x : (fin v).Completionˣ) :
    0 < v.ord x ↔ ‖(x : (fin v).Completion)‖ < 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).lt_iff_lt,
    neg_neg_iff_pos]

lemma continuous_ord : Continuous v.ord := by
  rw [continuous_def]
  intro s _
  rw [show v.ord ⁻¹' s = ⋃ n ∈ s, v.ord ⁻¹' {n} by ext; simp]
  apply isOpen_biUnion
  intro n _
  rw [show v.ord ⁻¹' {n} = Units.val ⁻¹' Metric.sphere 0 (v.step ^ (-n)) by
    ext x; simp [ord_eq_iff]]
  exact (IsUltrametricDist.isOpen_sphere _ (zpow_ne_zero _ v.step_pos.ne')).preimage
    Units.continuous_val

lemma continuous_ordHom : Continuous v.ordHom := v.continuous_ord

open scoped nonZeroDivisors in
lemma ord_algebraUnits (x : Kˣ) :
    v.ord ((fin v).algebraUnits x) =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x.val) := by
  rw [ord_eq_iff, coe_algebraUnits, Place.norm_algebraMap, abv_fin, ← radius_span]
  exact radius_eq _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)

lemma norm_pow_deg (x : (fin v).Completionˣ) :
    ‖(x : (fin v).Completion)‖ ^ v.deg = (v.asIdeal.absNorm : ℝ) ^ (-v.ord x) := by
  rw [norm_eq, ← step_pow_deg]
  rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]

@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  Place.fin.inj (Place.comap_id (fin v))

variable {v} {w : FinPlace L} {i : K →+* L}

lemma comap_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  Place.fin.inj ((fin u).comap_comp j i)

omit [NumberField K] [NumberField L] in
lemma over (h : w.comap i = v) : (fin w).comap i = fin v := congrArg fin h

omit [NumberField K] [NumberField L] in
lemma liesOver_iff [Algebra K L] :
    w.asIdeal.LiesOver v.asIdeal ↔ w.comap (algebraMap K L) = v :=
  ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.1.symm,
   fun h => ⟨congrArg _ h.symm⟩⟩

omit [NumberField L] in
lemma e_eq (h : w.comap i = v) : w.e = v.e * w.relE i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.ramificationIdx_tower v.asIdeal w.asIdeal

lemma relE_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relE i :=
  Nat.pos_of_mul_pos_left ((e_eq (i := i) (w := w) rfl) ▸ w.e_pos)

omit [NumberField K] [NumberField L] in
lemma f_eq (h : w.comap i = v) : w.f = v.f * w.relF i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.inertiaDeg_tower v.asIdeal w.asIdeal

omit [NumberField K] in
lemma relF_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relF i :=
  Nat.pos_of_mul_pos_left ((f_eq (i := i) (w := w) rfl) ▸ w.f_pos)

lemma relDeg_fin (i : K →+* L) (w : FinPlace L) :
    (fin w).relDeg i = w.relE i * w.relF i := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap i).deg_pos
  rw [show (w.comap i).deg = (fin (w.comap i)).deg from rfl,
    ← Place.deg_eq (over (i := i) rfl), deg_fin, deg_fin, deg, deg,
    e_eq (i := i) rfl, f_eq (i := i) rfl]
  exact mul_mul_mul_comm ..

lemma step_pow_relE (h : w.comap i = v) : w.step ^ w.relE i = v.step := by
  apply pow_left_inj₀ (pow_nonneg w.step_pos.le _) v.step_pos.le v.e_pos.ne' |>.mp
  rw [← pow_mul', ← e_eq h, step_pow_e, step_pow_e, ← h, resPrime_comap]

lemma absNorm_relF (h : w.comap i = v) :
    w.asIdeal.absNorm = v.asIdeal.absNorm ^ w.relF i := by
  rw [absNorm_eq, absNorm_eq, ← pow_mul, ← f_eq h, ← h, resPrime_comap]

lemma ord_mapUnits (h : (fin w).comap i = fin v) (x : (fin v).Completionˣ) :
    w.ord (mapUnits h x) = w.relE i * v.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_mapUnits, norm_eq, ← mul_neg, zpow_mul, zpow_natCast,
    step_pow_relE he]

lemma ord_normMap (h : (fin w).comap i = fin v) (x : (fin w).Completionˣ) :
    v.ord (normMap h x) = w.relF i * w.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_normMap, norm_eq, relDeg_fin, ← zpow_natCast, ← zpow_mul',
    Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, step_pow_relE he, mul_neg]

lemma relE_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relE (j.comp i) = (u.comap j).relE i * u.relE j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).e_pos
  rw [← e_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← e_eq (i := i) rfl, ← e_eq (i := j) rfl]

lemma relE_equiv (e : K ≃+* L) (w : FinPlace L) : w.relE e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_right this

@[simp] lemma relE_id (v : FinPlace K) : v.relE (RingHom.id K) = 1 :=
  relE_equiv (.refl _) v

lemma relF_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relF (j.comp i) = (u.comap j).relF i * u.relF j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).f_pos
  rw [← f_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← f_eq (i := i) rfl, ← f_eq (i := j) rfl]

lemma relF_equiv (e : K ≃+* L) (w : FinPlace L) : w.relF e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_left this

@[simp] lemma relF_id (v : FinPlace K) : v.relF (RingHom.id K) = 1 :=
  relF_equiv (.refl _) v

lemma eventually_relE (i : K →+* L) : ∀ᶠ w : FinPlace L in cofinite, w.relE i = 1 := by
  let := i.toAlgebra
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ from differentIdeal_ne_bot)
  have hx' : (x : L) ≠ 0 := by exact_mod_cast hx0
  filter_upwards [eventually_iff_fin.mp (eventually_one hx')] with w hw
  have hunr : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    not_dvd_differentIdeal_iff.mp fun hd =>
      (w.abv_eq_one_iff x).mp hw ((Ideal.dvd_iff_le.mp hd) hx)
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

end FinPlace

namespace Place

lemma tendsto_comap (i : K →+* L) : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)

omit [NumberField K] [NumberField L] in
lemma eventually_above (i : K →+* L) {P : Place L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Above i v, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro v hv
  change ¬ ∀ w : Above i v, P w.val at hv
  obtain ⟨w, hw⟩ := not_forall.mp hv
  exact ⟨w.val, hw, w.property⟩

/- Composition of restriction. -/
def aboveComp (i : K →+* L) (j : L →+* M) (v : Place K) :
    Above (j.comp i) v ≃ Σ w : Above i v, Above j w.val where
  toFun u := ⟨⟨u.val.comap j, (comap_comp ..).symm.trans u.property⟩, u.val, rfl⟩
  invFun z := ⟨z.2.val, comap_comp_eq z.1.property z.2.property⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨w, _⟩, u, (h : u.comap j = w)⟩; subst w; rfl

instance (e : K ≃+* L) (v : Place K) : Subsingleton (Above e.toRingHom v) where
  allEq w z := Subtype.ext
    ((comap_symm_eq e w.property).symm.trans (comap_symm_eq e z.property))

instance (v : Place K) : Subsingleton (Above (RingHom.id K) v) :=
  inferInstanceAs (Subsingleton (Above (RingEquiv.refl K).toRingHom v))

variable [Algebra K L] (g : Gal(L/K)) (w : Place L)

omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  show (g⁻¹ • g • w) = w from inv_smul_smul ..

omit [NumberField K] in
lemma smul_eq_iff (z : Place L) :
    g • w = z ↔ z.comap (g : L →+* L) = w :=
  (eq_comm.trans (inv_smul_eq_iff ..).symm)

omit [NumberField K] in
@[simp] lemma base_smul : (g • w).base = w.base := base_comap ..

omit [NumberField K] in
@[simp] lemma deg_smul : (g • w).deg = w.deg := by
  rw [deg_eq (comap_smul_self g w)]
  exact (congrArg (w.deg * ·) (relDeg_equiv g.toRingEquiv _)).trans (mul_one _)

omit [NumberField K] in
@[simp] lemma weight_smul : (g • w).weight = w.weight := by simp [weight]

omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := abv_comap ..

omit [NumberField K] in
@[simp] lemma abv_smul_apply (x : L) : (g • w).abv (g x) = w.abv x := by
  simp [abv_smul]

@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  ext fun x => by simp [abv_smul]

@[simp] lemma relDeg_smul :
    (g • w).relDeg (algebraMap K L) = w.relDeg (algebraMap K L) := by simp [relDeg]

instance (v : Place K) : MulAction Gal(L/K) (Above (algebraMap K L) v) where
  smul s z := ⟨s • z.val, (comap_smul _ _).trans z.property⟩
  one_smul _ := Subtype.ext (one_smul Gal(L/K) _)
  mul_smul s t _ := Subtype.ext (mul_smul s t _)

@[simp] lemma Above.val_smul {v : Place K} (z : Above (algebraMap K L) v) :
    (g • z).val = g • z.val := rfl

omit [NumberField K] in
lemma smul_fin (z : FinPlace L) : g • fin z = fin (g • z) := rfl
omit [NumberField K] in
lemma smul_inf (z : InfinitePlace L) : g • inf z = inf (g • z) := rfl

lemma normMap_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : y.Completionˣ) :
    normMap hz (mapUnits h x) = normMap hy x :=
  (normMap_mapEquiv (.refl K) g.toRingEquiv hy hz (comap_id v) h
    (fun a => (g.commutes a).symm) x).trans (mapUnits_id ..)

lemma mapUnits_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : v.Completionˣ) :
    mapUnits h (mapUnits hy x) = mapUnits hz x := by
  rw [← mapUnits_comp, mapUnits_congr (RingHom.ext g.commutes) _ hz]

end Place

namespace FinPlace

abbrev Above (i : K →+* L) (v : FinPlace K) := {w // comap i w = v}

open Place

variable (i : K →+* L) (v : FinPlace K)

def aboveEquiv : Above i v ≃ Place.Above i (fin v) :=
  Equiv.ofBijective (fun w => ⟨fin w.val, over w.property⟩)
    ⟨fun _ _ h => Subtype.ext (Place.fin.inj (congrArg Subtype.val h)), by
      rintro ⟨_ | z, h⟩
      · cases h
      · exact ⟨⟨z, Place.fin.inj h⟩, rfl⟩⟩

instance : Fintype (Above i v) := Fintype.ofEquiv _ (aboveEquiv i v).symm
instance : Nonempty (Above i v) := ⟨(aboveEquiv i v).symm (Classical.arbitrary _)⟩

lemma finite_comap : {w | comap i w = v}.Finite :=
  Set.finite_coe_iff.mp (inferInstanceAs (Finite (Above i v)))

lemma comap_surjective : Surjective (comap i) := fun _ =>
  ⟨_, (Classical.arbitrary (Above i _)).property⟩

lemma tendsto_comap : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)

omit [NumberField K] [NumberField L] in
lemma eventually_above {P : FinPlace L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ a : FinPlace K in cofinite, ∀ w : Above i a, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro a ha
  obtain ⟨w, hw⟩ := not_forall.mp ha
  exact ⟨w.val, hw, w.property⟩

variable [Algebra K L] (g : Gal(L/K)) (w : FinPlace L)

omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  Place.fin.inj (Place.comap_smul_self g (fin w))

@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  Place.fin.inj (Place.comap_smul g (fin w))

omit [NumberField K] in
@[simp] lemma resPrime_smul : (g • w).resPrime = w.resPrime := resPrime_comap ..

omit [NumberField K] in
@[simp] lemma e_smul : (g • w).e = w.e := by
  rw [e_eq (comap_smul_self g w)]
  exact (congrArg _ (relE_equiv g.toRingEquiv _)).trans (mul_one _)

@[simp] lemma relE_smul :
    (g • w).relE (algebraMap K L) = w.relE (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).e_pos
  rw [← e_eq (comap_smul g w), ← e_eq (i := algebraMap K L) rfl, e_smul]

omit [NumberField K] in
@[simp] lemma f_smul : (g • w).f = w.f := by
  rw [f_eq (comap_smul_self g w)]
  exact (congrArg _ (relF_equiv g.toRingEquiv _)).trans (mul_one _)

@[simp] lemma relF_smul :
    (g • w).relF (algebraMap K L) = w.relF (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).f_pos
  rw [← f_eq (comap_smul g w), ← f_eq (i := algebraMap K L) rfl, f_smul]

omit [NumberField K] in
@[simp] lemma absNorm_smul : (g • w).asIdeal.absNorm = w.asIdeal.absNorm := by
  simp [absNorm_eq]

omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := Place.abv_smul g (fin w) x

open scoped Pointwise in
omit [NumberField K] in
lemma asIdeal_smul : (g • w).asIdeal = g • w.asIdeal :=
  Ideal.ext fun _ => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl

end FinPlace

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/LocalGlobal.lean -/
section

/- # Local-global decompositions and stabilizers -/

section
noncomputable section

open NumberField Function
open scoped Classical TensorProduct

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    {v : Place K}

section

variable [Algebra K L]

-- Only used locally: never use when completions alias on both sides.
abbrev Above.algebra (w : Above (algebraMap K L) v) :
    NormedAlgebra v.Completion w.val.Completion :=
  mapAlgebra _ w.property

local instance instAboveAlgebraLocal.{u_3, u_4} :
    {K : Type u_3} → {L : Type u_4} → [inst : Field K] → [inst_1 : NumberField K] → [inst_2 : Field L] → [inst_3 : NumberField L] → {v : Place K} → [inst_4 : Algebra K L] → (w : Above (algebraMap K L) v) → NormedAlgebra v.Completion w.val.Completion :=
  @Above.algebra

lemma Above.finite (w : Above (algebraMap K L) v) :
    FiniteDimensional v.Completion w.val.Completion := mapAlgebra_finite _ w.property

local instance instAboveFiniteLocal.{u_3, u_4} :
    ∀ {K : Type u_3} {L : Type u_4} [inst : Field K] [inst_1 : NumberField K] [inst_2 : Field L] [inst_3 : NumberField L] {v : Place K} [inst_4 : Algebra K L] (w : Above (algebraMap K L) v), FiniteDimensional v.Completion w.val.Completion :=
  @Above.finite

def Above.tensorMap (w : Above (algebraMap K L) v) :
    v.Completion ⊗[K] L →ₐ[v.Completion] w.val.Completion :=
  letI := w.val.subAlgebra K
  haveI := w.val.subAlgebra_tower K
  haveI := mapAlgebra_tower w.property
  Algebra.TensorProduct.lift (Algebra.ofId ..) (IsScalarTower.toAlgHom ..)
    (fun _ _ => Commute.all ..)

variable (L v)

def tensorMap : v.Completion ⊗[K] L →ₐ[v.Completion]
    ((w : Above (algebraMap K L) v) → w.val.Completion) :=
  AlgHom.pi <| fun w => w.tensorMap

lemma tensorMap_tmul (x : v.Completion) (y : L) (w : Above (algebraMap K L) v) :
    tensorMap L v (x ⊗ₜ[K] y) w =
      map _ w.property x * algebraMap L w.val.Completion y := by
  change w.tensorMap (x ⊗ₜ[K] y) = _
  let := w.val.subAlgebra K
  have := w.val.subAlgebra_tower K
  have := mapAlgebra_tower w.property
  unfold Above.tensorMap
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

lemma span_diagonal (S : Submodule v.Completion
    ((w : Above (algebraMap K L) v) → w.val.Completion))
    (h : ∀ x : L, algebraMap L _ x ∈ S) (y) : y ∈ S :=
  (denseRange_algebraMap_pi Subtype.val_injective).induction_on y
    S.closed_of_finiteDimensional h

lemma tensorMap_bijective : Bijective (tensorMap L v) := by
  let f := (tensorMap L v).toLinearMap
  have surj : Surjective f := by
    apply span_diagonal L v (LinearMap.range f)
    intro x
    refine ⟨1 ⊗ₜ[K] x, funext fun w => ?_⟩
    exact (tensorMap_tmul ..).trans (by rw [map_one, one_mul]; rfl)
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) ?_).mpr surj, surj⟩
  rw [Module.finrank_baseChange, Module.finrank_pi_fintype, ← sum_relDeg K L v]
  exact Finset.sum_congr rfl fun w _ => (finrank_eq w.property).symm

/- Decomposition over places lying over v. -/
def tensorEquiv : v.Completion ⊗[K] L ≃ₐ[v.Completion]
    ((w : Above (algebraMap K L) v) → w.val.Completion) :=
  AlgEquiv.ofBijective _ (tensorMap_bijective L v)

@[simp] lemma tensorEquiv_tmul (x : v.Completion) (y : L) (w : Above (algebraMap K L) v) :
    tensorEquiv L v (x ⊗ₜ[K] y) w =
      map _ w.property x * algebraMap L w.val.Completion y := tensorMap_tmul ..

variable (F : Type*) [Field F] [Algebra K F] [Algebra v.Completion F]
  [IsScalarTower K v.Completion F]

/- Restrict a completion embedding to L. -/
def resEmb : (Σ w : Above (algebraMap K L) v, w.val.Completion →ₐ[v.Completion] F) →
    (L →ₐ[K] F)
  | ⟨w, σ⟩ =>
    letI := w.val.subAlgebra K
    haveI := w.val.subAlgebra_tower K
    haveI := mapAlgebra_tower w.property
    (σ.restrictScalars K).comp (IsScalarTower.toAlgHom ..)

@[simp] lemma resEmb_apply (w : Above (algebraMap K L) v)
    (σ : w.val.Completion →ₐ[v.Completion] F) (x : L) :
    resEmb L v F ⟨w,σ⟩ x = σ (algebraMap L w.val.Completion x) := rfl

lemma resEmb_injective : Injective (resEmb L v F) := by
  rintro ⟨w, σ⟩ ⟨z, τ⟩ h
  have he (y : (i : Above (algebraMap K L) v) → i.val.Completion) : σ (y w) = τ (y z) :=
    span_diagonal L v
      (LinearMap.eqLocus (σ.toLinearMap.comp (LinearMap.proj w))
        (τ.toLinearMap.comp (LinearMap.proj z))) (fun x => DFunLike.congr_fun h x) y
  have hw : z = w := by
    by_contra hne
    simpa [hne] using he (Pi.single w 1)
  subst z
  congr 1
  ext y
  simpa using he (Pi.single w y)

lemma resEmb_bijective [IsAlgClosed F] : Bijective (resEmb L v F) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨resEmb_injective .., ?_⟩
  rw [Fintype.card_sigma, AlgHom.card, ← sum_relDeg K L v]
  exact Finset.sum_congr rfl fun w _ => (AlgHom.card ..).trans (finrank_eq w.property)

variable {L}

lemma prod_norm (x : L) :
    ∏ w : Above (algebraMap K L) v,
      Algebra.norm v.Completion (algebraMap L w.val.Completion x) =
    algebraMap K v.Completion (Algebra.norm K x) := by
  let E := AlgebraicClosure v.Completion
  apply (algebraMap v.Completion E).injective
  rw [map_prod, ← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings K]
  simp_rw [Algebra.norm_eq_prod_embeddings v.Completion E]
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_bijective _ (resEmb_bijective ..) _ _ (by rintro ⟨w, σ⟩; rfl)

lemma sum_trace (x : L) :
    ∑ w : Above (algebraMap K L) v,
      Algebra.trace v.Completion _ (algebraMap L w.val.Completion x) =
    algebraMap K v.Completion (Algebra.trace K L x) := by
  let E := AlgebraicClosure v.Completion
  apply (algebraMap v.Completion E).injective
  rw [map_sum, ← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings E]
  simp_rw [trace_eq_sum_embeddings E]
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_bijective _ (resEmb_bijective ..) _ _ (by rintro ⟨w, σ⟩; rfl)

lemma prod_normMap (x : Lˣ) :
    ∏ w : Above (algebraMap K L) v, normMap w.property (w.val.algebraUnits x) =
    v.algebraUnits (Units.map (Algebra.norm K) x) := by
  apply Units.ext
  rw [Units.coe_prod]
  exact prod_norm v x.val

end

variable [Algebra K L]

section
local instance instAboveAlgebra.{u_3, u_4} :
    {K : Type u_3} → {L : Type u_4} → [inst : Field K] → [inst_1 : NumberField K] → [inst_2 : Field L] → [inst_3 : NumberField L] → {v : Place K} → [inst_4 : Algebra K L] → (w : Above (algebraMap K L) v) → NormedAlgebra v.Completion w.val.Completion :=
  @Above.algebra

local instance instAboveFinite.{u_3, u_4} :
    ∀ {K : Type u_3} {L : Type u_4} [inst : Field K] [inst_1 : NumberField K] [inst_2 : Field L] [inst_3 : NumberField L] {v : Place K} [inst_4 : Algebra K L] (w : Above (algebraMap K L) v), FiniteDimensional v.Completion w.val.Completion :=
  @Above.finite

variable [IsGalois K L]

lemma map_prod_norm (w : Above (algebraMap K L) v)
    (x : (z : Above (algebraMap K L) v) → z.val.Completion) :
    map _ w.property (∏ z, Algebra.norm v.Completion (x z)) =
      ∏ g : Gal(L/K), map (v := (g⁻¹ • w).val) (g : L →+* L) (w := w.val) rfl (x (g⁻¹ • w)) := by
  refine (denseRange_algebraMap_pi Subtype.val_injective).induction_on x (isClosed_eq ?_ ?_) ?_
  · exact (continuous_map _ _).comp (continuous_finsetProd _ fun z _ =>
      (continuous_algebraNorm _).comp (continuous_apply z))
  · exact continuous_finsetProd _ fun _ _ =>
      (continuous_map _ _).comp (continuous_apply _)
  · intro y
    simp only [Pi.algebraMap_apply, prod_norm, map_algebraMap, Algebra.norm_eq_prod_automorphisms,
      map_prod]
    refine Finset.prod_congr rfl fun g _ => ?_
    exact (map_algebraMap (g : L →+* L) (v := (g⁻¹ • w).val) (w := w.val) rfl y).symm

lemma mapUnits_prod_normMap (w : Above (algebraMap K L) v)
    (x : (z : Above (algebraMap K L) v) → z.val.Completionˣ) :
    mapUnits w.property (∏ z, normMap z.property (x z)) =
      ∏ g : Gal(L/K), mapUnits
        (show w.val.comap (g : L →+* L) = (g⁻¹ • w).val from rfl) (x (g⁻¹ • w)) := by
  apply Units.ext
  rw [coe_mapUnits, Units.coe_prod, Units.coe_prod]
  exact map_prod_norm w fun z => (x z).val

lemma card_smul (w z : Above (algebraMap K L) v) :
    Nat.card {g : Gal(L/K) // g • z.val = w.val} = z.val.relDeg (algebraMap K L) := by
  have H := map_prod_norm w (fun y => if y = z then ((2:ℕ):_) else 1)
  simp only [apply_ite (Algebra.norm v.Completion), Algebra.norm_natCast, map_one,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true, finrank_eq z.property, map_pow, map_natCast] at H
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  apply (Nat.cast_injective (R := w.val.Completion))
  rw [Nat.cast_pow, Nat.cast_pow, H, ← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro g _
  have he : g • z.val = w.val ↔ g⁻¹ • w = z :=
    (show (g • z).val = w.val ↔ _ from
      Subtype.val_injective.eq_iff.trans (eq_comm.trans inv_smul_eq_iff.symm))
  simp only [he]
  split <;> simp only [map_natCast, map_one]

instance : MulAction.IsPretransitive Gal(L/K) (Above (algebraMap K L) v) where
  exists_smul_eq z w := by
    have hpos : 0 < Nat.card {g : Gal(L/K) // g • z.val = w.val} :=
      (card_smul w z).symm ▸ relDeg_pos ..
    obtain ⟨⟨g,hg⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨g, Subtype.ext hg⟩

lemma exists_smul {y z : Place L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    ∃ g : Gal(L/K), g • y = z := by
  let v := z.comap (algebraMap K L)
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq Gal(L/K)
    (⟨y,h⟩ : Above (algebraMap K L) v) ⟨z,rfl⟩
  exact ⟨g, congrArg Subtype.val hg⟩

lemma relDeg_eq {y z : Place L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    y.relDeg (algebraMap K L) = z.relDeg (algebraMap K L) := by
  obtain ⟨g,rfl⟩ := exists_smul h
  simp

lemma card_above_mul_relDeg {z : Place L} (h : z.comap (algebraMap K L) = v) :
    Fintype.card (Above (algebraMap K L) v) * z.relDeg (algebraMap K L) =
    Module.finrank K L := by
  rw [← sum_relDeg K L v, ← Finset.card_univ, ← Finset.sum_const_nat]
  intro y _
  exact relDeg_eq (y.property.trans h.symm)

lemma range_normMap_eq {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v) :
    (normMap hy).range = (normMap hz).range := by
  suffices ∀ (u w : Place L) (hu : u.comap (algebraMap K L) = v)
      (hw : w.comap (algebraMap K L) = v), (normMap hu).range ≤ (normMap hw).range from
    le_antisymm (this ..) (this ..)
  intro u w hu hw
  obtain ⟨g,rfl⟩ := exists_smul (hu.trans hw.symm)
  rintro _ ⟨x,rfl⟩
  exact ⟨_, normMap_gal g hu hw (comap_smul_self ..) x⟩

end

open MulAction

variable {w : Place L} (h : w.comap (algebraMap K L) = v)

omit [NumberField K] in
lemma stabilizer_comap (g : stabilizer Gal(L/K) w) :
    w.comap (g.val : L →+* L) = w := (smul_eq_iff ..).mp g.property

def stabilizerAlgEquiv (g : stabilizer Gal(L/K) w) :
    letI := mapAlgebra _ h
    Gal(w.Completion/v.Completion) :=
  letI := mapAlgebra _ h
  { mapEquiv g.val.toRingEquiv (stabilizer_comap g) with
    commutes' x := by
      change map _ (stabilizer_comap g) (map _ h x) = map _ h x
      rw [← map_comp_apply]
      have he : (g.val : L →+* L).comp (algebraMap K L) = algebraMap K L :=
        RingHom.ext g.val.commutes
      simp only [he] }

lemma stabilizerAlgEquiv_apply (g : stabilizer Gal(L/K) w) (x) :
    letI := mapAlgebra _ h
    stabilizerAlgEquiv h g x = map _ (stabilizer_comap g) x := rfl

def stabilizerHom :
    letI := mapAlgebra _ h
    stabilizer Gal(L/K) w →* Gal(w.Completion/v.Completion) :=
  letI := mapAlgebra _ h
  { toFun := stabilizerAlgEquiv h
    map_one' := AlgEquiv.ext (fun x => by
      rw [stabilizerAlgEquiv_apply]
      change map _ w.comap_id x = x
      rw [map_id]; rfl)
    map_mul' g k := AlgEquiv.ext (map_comp_apply _ _ (stabilizer_comap k) (stabilizer_comap g)) }

lemma stabilizerHom_apply (g : stabilizer Gal(L/K) w) (x) :
    letI := mapAlgebra _ h
    stabilizerHom h g x = map _ (stabilizer_comap g) x := rfl

lemma stabilizerHom_injective :
    letI := mapAlgebra _ h
    Injective (stabilizerHom h) := by
  let := mapAlgebra _ h
  intro g k he
  refine Subtype.ext (AlgEquiv.ext fun x => ?_)
  have hx := DFunLike.congr_fun he (algebraMap L w.Completion x)
  rw [stabilizerHom_apply, stabilizerHom_apply, map_algebraMap, map_algebraMap] at hx
  exact (algebraMap L w.Completion).injective hx

variable [IsGalois K L]

lemma card_stabilizer (K : Type*) [Field K] [NumberField K]
    [Algebra K L] [IsGalois K L] (w : Place L) :
    Nat.card (stabilizer Gal(L/K) w) = w.relDeg (algebraMap K L) :=
  card_smul (K := K) ⟨w,rfl⟩ ⟨w,rfl⟩

lemma mapAlgebra_isGalois :
    letI := mapAlgebra _ h
    IsGalois v.Completion w.Completion := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  refine IsGalois.of_card_aut_eq_finrank _ _ (le_antisymm ?_ ?_)
  · rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  · rw [finrank_eq h, ← card_stabilizer]
    exact Nat.card_le_card_of_injective _ (stabilizerHom_injective h)

lemma stabilizerHom_bijective :
    letI := mapAlgebra _ h
    Bijective (stabilizerHom h) := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨stabilizerHom_injective h, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_stabilizer,
    IsGalois.card_aut_eq_finrank, finrank_eq h]

/- Stabilizer of a place as local Galois group. -/
def stabilizerEquiv :
    letI := mapAlgebra _ h
    stabilizer Gal(L/K) w ≃* Gal(w.Completion/v.Completion) :=
  letI := mapAlgebra _ h
  MulEquiv.ofBijective _ (stabilizerHom_bijective h)

lemma stabilizerEquiv_apply (g : stabilizer Gal(L/K) w) (x) :
    letI := mapAlgebra _ h
    stabilizerEquiv h g x = map _ (stabilizer_comap g) x := rfl

lemma mapUnits_normMap (x : w.Completionˣ) :
    mapUnits h (normMap h x) =
      ∏ g : stabilizer Gal(L/K) w, mapUnits (stabilizer_comap g) x := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  apply Units.ext
  rw [Units.coe_prod]
  change algebraMap v.Completion w.Completion (Algebra.norm _ _) = _
  rw [Algebra.norm_eq_prod_automorphisms]
  exact (Fintype.prod_equiv (stabilizerEquiv h).toEquiv _ _ (fun _ => rfl)).symm

lemma mem_range_map (x : w.Completion) :
    x ∈ Set.range (map _ h) ↔ ∀ g : stabilizer Gal(L/K) w, map _ (stabilizer_comap g) x = x := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  exact (IsGalois.mem_range_algebraMap_iff_fixed x).trans (stabilizerEquiv h).surjective.forall

lemma mem_range_mapUnits (x : w.Completionˣ) :
    x ∈ (mapUnits h).range ↔ ∀ g : stabilizer Gal(L/K) w,
      mapUnits (stabilizer_comap g) x = x := by
  simp only [Units.ext_iff, coe_mapUnits, ← mem_range_map h]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val,rfl⟩
  · rintro ⟨y,hy⟩
    exact ⟨Units.mk0 y (fun h0 => x.ne_zero (by rw [← hy, h0, map_zero])), Units.ext hy⟩

end OAI.NumberTheory.Transcendence.Arith.Place

namespace OAI.NumberTheory.Transcendence.Arith.FinPlace
open Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

lemma exists_smul {y z : FinPlace L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    ∃ g : Gal(L/K), g • y = z := by
  have hp : (fin y).comap _ = (fin z).comap _ := over h
  obtain ⟨g,hg⟩ := Place.exists_smul hp
  exact ⟨g, Place.fin.inj hg⟩

lemma card_above_mul_relDeg {w : FinPlace L} {v : FinPlace K}
    (h : w.comap (algebraMap K L) = v) :
    Fintype.card (Above (algebraMap K L) v) * (fin w).relDeg (algebraMap K L) =
    Module.finrank K L := by
  rw [Fintype.card_congr (aboveEquiv ..), Place.card_above_mul_relDeg (over h)]

end OAI.NumberTheory.Transcendence.Arith.FinPlace

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/BaseField.lean -/
section

/- # Local norms and traces to ℝ, ℚ_p; signs -/

section
noncomputable section

open NumberField Function
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

section dimOne
variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

lemma algebraMap_surjective_of_dimOne (h : Module.finrank F E = 1) :
    Surjective (algebraMap F E) := by
  have : FiniteDimensional F E := FiniteDimensional.of_finrank_pos (by simp [h])
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Algebra.linearMap F E)
    ((Module.finrank_self F).trans h.symm)).mp (algebraMap F E).injective

lemma algebraMap_equivSelf (e : E ≃ₐ[F] F) (x : E) :
    algebraMap F E (e x) = x :=
  e.injective (e.commutes (e x))

end dimOne

namespace PPlace

open Place

variable {p : ℕ} [Fact p.Prime]

lemma map_commutes {v : PPlace K p} {w : PPlace L p}
    (i : K →+* L) (h : w.place.comap i = v.place) (x : ℚ_[p]) :
    Place.map _ h (algebraMap ℚ_[p] _ x) = algebraMap ℚ_[p] _ x :=
  map_commutes_of_dense (Padic.denseRange_ratCast p) i h x

lemma map_tower {v : PPlace K p} {w : PPlace L p}
    (i : K →+* L) (h : w.place.comap i = v.place) :
    letI := mapAlgebra i h
    IsScalarTower ℚ_[p] v.place.Completion w.place.Completion :=
  letI := mapAlgebra i h
  IsScalarTower.of_algebraMap_eq (fun x => (map_commutes i h x).symm)

variable (v : PPlace ℚ p)

def ratEquiv : v.place.Completion ≃ₐ[ℚ_[p]] ℚ_[p] :=
  (AlgEquiv.ofBijective (Algebra.ofId ..)
    ⟨(algebraMap ℚ_[p] v.place.Completion).injective, algebraMap_surjective_of_dimOne _
      (v.finrank.trans v.place.rat_deg)⟩).symm

lemma ratEquiv_symm (x : ℚ_[p]) :
    v.ratEquiv.symm x = algebraMap ℚ_[p] _ x := rfl

@[simp] lemma norm_ratEquiv (x : v.place.Completion) :
    ‖v.ratEquiv x‖ = ‖x‖ := by
  rw [← norm_algebraMap' v.place.Completion, algebraMap_equivSelf]

lemma isometry_ratEquiv : Isometry v.ratEquiv :=
  AddMonoidHomClass.isometry_of_norm _ (norm_ratEquiv v)

@[simp] lemma ratEquiv_algebraMap (q : ℚ) :
    v.ratEquiv (algebraMap ℚ _ q) = q := by
  exact map_ratCast v.ratEquiv q

omit [Fact p.Prime] in
lemma rat_comap (w : PPlace L p) : w.place.comap (algebraMap ℚ L) = v.place :=
  (comap_eq_iff _).mp (Subsingleton.elim ..)

variable {v} {i : ℚ →+* L} {w : PPlace L p}

lemma map_rat (h : w.place.comap i = v.place) (x : v.place.Completion) :
    Place.map _ h x = algebraMap ℚ_[p] _ (v.ratEquiv x) := by
  rw [← map_commutes i h, algebraMap_equivSelf]

lemma ratEquiv_norm (h : w.place.comap i = v.place) (x : w.place.Completion) :
    letI := mapAlgebra _ h
    v.ratEquiv (Algebra.norm v.place.Completion x) = Algebra.norm ℚ_[p] x :=
  letI := mapAlgebra _ h
  Algebra.norm_eq_of_ringEquiv v.ratEquiv.toRingEquiv
    (RingHom.ext fun y => (map_rat h y).symm) x

lemma ratEquiv_trace (h : w.place.comap i = v.place) (x : w.place.Completion) :
    letI := mapAlgebra _ h
    v.ratEquiv (Algebra.trace v.place.Completion _ x) =
      Algebra.trace ℚ_[p] _ x :=
  letI := mapAlgebra _ h
  Algebra.trace_eq_of_ringEquiv v.ratEquiv.toRingEquiv
    (RingHom.ext fun y => (map_rat h y).symm) x

lemma ratEquiv_normMap (h : w.place.comap i = v.place) (x : w.place.Completionˣ) :
    v.ratEquiv (normMap h x).val = Algebra.norm ℚ_[p] x.val := ratEquiv_norm h x.val

variable (L v)

omit [Fact p.Prime] in
def aboveRatEquiv : PPlace L p ≃ Above (algebraMap ℚ L) v.place :=
  Equiv.ofBijective (fun w => ⟨w.place, rat_comap v w⟩)
    ⟨fun _ _ he => place_injective (congrArg Subtype.val he), by
      rintro ⟨_ | y, h⟩
      · cases h
      · have hy : y.comap (algebraMap ℚ L) = v.val := Place.fin.inj h
        have hz : y.resPrime.val = p := by rw [← y.resPrime_comap (algebraMap ℚ L), hy, v.property]
        exact ⟨⟨y, hz⟩, rfl⟩⟩

variable (p) {L}

lemma prod_norm (x : L) :
    ∏ w : PPlace L p, Algebra.norm ℚ_[p] (algebraMap L w.place.Completion x) =
      (Algebra.norm ℚ x : ℚ_[p]) := by
  let u : PPlace ℚ p := Classical.arbitrary _
  erw [← ratEquiv_algebraMap u, ← Place.prod_norm u.place x, map_prod]
  exact Fintype.prod_equiv (aboveRatEquiv L u) _ _
    fun w => (ratEquiv_norm (rat_comap u w) _).symm

lemma sum_trace (x : L) :
    ∑ w : PPlace L p, Algebra.trace ℚ_[p] _ (algebraMap L w.place.Completion x) =
      (Algebra.trace ℚ L x : ℚ_[p]) := by
  let u : PPlace ℚ p := Classical.arbitrary _
  erw [← ratEquiv_algebraMap u, ← Place.sum_trace u.place x, map_sum]
  exact Fintype.sum_equiv (aboveRatEquiv L u) _ _
    fun w => (ratEquiv_trace (rat_comap u w) _).symm

end PPlace

namespace Place.Infinity

variable {v : InfinitePlace K} {w : InfinitePlace L} {i : K →+* L}

lemma map_tower (h : (inf w).comap i = inf v) :
    letI := mapAlgebra i h
    IsScalarTower ℝ (inf v).Completion (inf w).Completion :=
  letI := mapAlgebra i h
  IsScalarTower.of_algebraMap_eq (fun x => (map_commutes_real i h x).symm)

lemma map_real (hv : v.IsReal) (h : (inf w).comap i = inf v) (x) :
    map i h x = algebraMap ℝ _ (equivReal hv x) := by
  rw [← map_commutes_real i h, algebraMap_equivSelf]

lemma equivReal_norm (hv : v.IsReal) (h : (inf w).comap i = inf v)
    (x : (inf w).Completion) :
    letI := mapAlgebra _ h
    equivReal hv (Algebra.norm (inf v).Completion x) = Algebra.norm ℝ x :=
  letI := mapAlgebra _ h
  Algebra.norm_eq_of_ringEquiv (equivReal hv).toRingEquiv
    (RingHom.ext fun y => (map_real hv h y).symm) x

lemma equivReal_trace (hv : v.IsReal) (h : (inf w).comap i = inf v)
    (x : (inf w).Completion) :
    letI := mapAlgebra _ h
    equivReal hv (Algebra.trace (inf v).Completion _ x) = Algebra.trace ℝ _ x :=
  letI := mapAlgebra _ h
  Algebra.trace_eq_of_ringEquiv (equivReal hv).toRingEquiv
    (RingHom.ext fun y => (map_real hv h y).symm) x

lemma norm_isReal (hv : v.IsReal) (x : (inf v).Completion) :
    Algebra.norm ℝ x = equivReal hv x := by
  rw [← Algebra.norm_eq_of_algEquiv (equivReal hv), Algebra.norm_self]
  rfl

variable (v)

lemma norm_unit_ne (x : (inf v).Completionˣ) : Algebra.norm ℝ x.val ≠ 0 :=
  (Units.map (Algebra.norm ℝ) x).ne_zero

/- Sign character, trivial at complex places. -/
def sign : (inf v).Completionˣ →* ℤˣ where
  toFun x := if 0 < Algebra.norm ℝ x.val then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul, map_mul, mul_pos_iff]
    rcases (norm_unit_ne v x).lt_or_gt with h | h <;>
      rcases (norm_unit_ne v y).lt_or_gt with g | g <;>
      simp [h,g, not_lt_of_ge h.le, not_lt_of_ge g.le]

lemma sign_eq_one (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ 0 < Algebra.norm ℝ x.val := by
  simp [sign]

lemma sign_eq_neg_one (x : (inf v).Completionˣ) :
    sign v x = -1 ↔ Algebra.norm ℝ x.val < 0 := by
  simp [sign, le_iff_lt_or_eq]

lemma isOpen_ker_sign : IsOpen ((sign v).ker : Set (inf v).Completionˣ) := by
  rw [show ((sign v).ker : Set (inf v).Completionˣ) = {x | 0 < Algebra.norm ℝ x.val} from
    Set.ext (sign_eq_one v)]
  exact isOpen_lt continuous_const ((continuous_algebraNorm ℝ).comp Units.continuous_val)

lemma continuous_sign : Continuous (sign v) := by
  apply continuous_of_continuousAt_one
  refine continuousAt_const (y := 1) |>.congr ?_
  filter_upwards [(isOpen_ker_sign v).mem_nhds ((sign v).ker.one_mem)] with x hx
  exact Eq.symm hx

lemma sign_sq (x : (inf v).Completionˣ) : sign v (x ^ 2) = 1 := by
  rw [map_pow]
  rcases Int.units_eq_one_or (sign v x) with h|h <;> simp [h]

lemma exists_path (x : (inf v).Completionˣ)
    (hx : ∀ hv : v.IsReal, 0 < equivReal hv x.val) :
    ∃ f : ℝ → (inf v).Completionˣ, Continuous f ∧ f 0 = 1 ∧ f 1 = x ∧
      ∀ a b, f (a+b) = f a * f b := by
  rcases v.isReal_or_isComplex with h|h
  · let e := equivReal h
    let r := Real.log (e x.val)
    have hr : Real.exp r = e x.val :=
      Real.exp_log (hx h)
    refine ⟨fun a => Units.mk0 (e.symm (Real.exp (a * r)))
      ((map_ne_zero_iff _ e.symm.injective).mpr (Real.exp_ne_zero _)), ?_, ?_, ?_, ?_⟩
    · exact Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
        (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
          (Real.continuous_exp.comp (continuous_id.mul continuous_const)))
    · ext; simp
    · ext; simp [hr]
    · intro a b; ext; simp [add_mul, Real.exp_add]
  · let e := equivComplex h
    let r := Complex.log (e x.val)
    have hr : Complex.exp r = e x.val :=
      Complex.exp_log ((map_ne_zero_iff e e.injective).mpr x.ne_zero)
    refine ⟨fun a => Units.mk0 (e.symm (Complex.exp ((a:ℂ) * r)))
      ((map_ne_zero_iff _ e.symm.injective).mpr (Complex.exp_ne_zero _)), ?_, ?_, ?_, ?_⟩
    · exact Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
        (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
    · ext; simp
    · ext; simp [hr]
    · intro a b; ext; simp [add_mul, Complex.exp_add]

lemma sign_eq_one_iff (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ ∀ hv : v.IsReal, 0 < equivReal hv x.val := by
  constructor
  · intro hx hv
    rw [← norm_isReal]
    exact (sign_eq_one ..).mp hx
  · intro hx
    obtain ⟨f, _, _, h1, hadd⟩ := exists_path v x hx
    rw [← h1, show (1:ℝ) = 1/2 + 1/2 by norm_num, hadd, ← sq, sign_sq]

lemma exists_pow (x : (inf v).Completionˣ) (hx : sign v x = 1) {n : ℕ} (hn : n ≠ 0) :
    ∃ y, y ^ n = x := by
  obtain ⟨f, _, h0, h1, hadd⟩ := exists_path v x ((sign_eq_one_iff ..).mp hx)
  have hp (a : ℝ) (k : ℕ) : f a ^ k = f (k * a) := by
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, hadd]
  exact ⟨f (n : ℝ)⁻¹, by rw [hp, mul_inv_cancel₀ (by exact_mod_cast hn), h1]⟩

lemma sign_square_iff (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ ∃ y, y ^ 2 = x :=
  ⟨fun hx => exists_pow v x hx (by decide), by rintro ⟨y,rfl⟩; exact sign_sq ..⟩

lemma sign_ker_le {H : Subgroup (inf v).Completionˣ} (hH : IsOpen (H : Set (inf v).Completionˣ)) :
    (sign v).ker ≤ H := by
  intro x hx
  obtain ⟨f, hc, h0, h1, _⟩ := exists_path v x ((sign_eq_one_iff ..).mp hx)
  exact (isPreconnected_range hc).subset_isClopen
    ⟨H.isClosed_of_isOpen hH, hH⟩ ⟨1, ⟨0,h0⟩, H.one_mem⟩ ⟨1, h1⟩

variable {v}

lemma sign_real (hv : v.IsReal) (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ 0 < equivReal hv x.val := by rw [sign_eq_one, norm_isReal hv]

lemma sign_neg_one (hv : v.IsReal) : sign v (-1) = -1 := by
  rw [sign_eq_neg_one, norm_isReal hv]; simp

lemma sign_surjective (hv : v.IsReal) : Surjective (sign v) := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1,map_one _⟩
  · exact ⟨-1, sign_neg_one hv⟩

lemma sign_complex (hv : v.IsComplex) (x : (inf v).Completionˣ) :
    sign v x = 1 :=
  (sign_eq_one_iff ..).mpr (fun h =>
    (InfinitePlace.not_isReal_iff_isComplex.mpr hv h).elim)

lemma sign_normMap (h : (inf w).comap i = inf v) (x : (inf w).Completionˣ) :
    sign v (normMap h x) = sign w x := by
  let := mapAlgebra i h
  have := map_tower h
  have he : Algebra.norm ℝ (normMap h x).val = Algebra.norm ℝ x.val :=
    Algebra.norm_norm (S := (inf v).Completion)
  simp [sign, he]

lemma sign_mapUnits (h : (inf w).comap i = inf v) (x : (inf v).Completionˣ) :
    sign w (mapUnits h x) = sign v x ^ (inf w).relDeg i := by
  rw [← sign_normMap h, normMap_mapUnits, map_pow]

lemma ker_sign_le_range (h : (inf w).comap i = inf v) :
    (sign v).ker ≤ (normMap h).range := by
  intro x hx
  obtain ⟨y, rfl⟩ := exists_pow v x hx ((inf w).relDeg_pos i).ne'
  exact ⟨_, normMap_mapUnits h y⟩

lemma range_normMap_complex (h : (inf w).comap i = inf v) (hw : w.IsComplex) :
    (normMap h).range = (sign v).ker := by
  refine le_antisymm ?_ (ker_sign_le_range h)
  rintro _ ⟨x,rfl⟩
  exact (sign_normMap h x).trans (sign_complex hw x)

omit [NumberField K] [NumberField L] in
lemma relDeg_inf (h : (inf w).comap i = inf v) :
    (inf w).relDeg i = if v.IsReal ∧ w.IsComplex then 2 else 1 := by
  rw [relDeg, h, deg_inf, deg_inf, InfinitePlace.mult, InfinitePlace.mult]
  by_cases hw : w.IsReal
  · have hv : v.IsReal := Place.inf.inj h ▸ hw.comap i
    simp [hw,hv,← InfinitePlace.not_isReal_iff_isComplex]
  · by_cases hv : v.IsReal <;> simp [hw,hv,← InfinitePlace.not_isReal_iff_isComplex]

lemma mem_range_normMap (h : (inf w).comap i = inf v) (x : (inf v).Completionˣ) :
    x ∈ (normMap h).range ↔ (w.IsComplex → sign v x = 1) := by
  by_cases hw : w.IsComplex
  · rw [range_normMap_complex h hw, imp_iff_right hw]; rfl
  · simp only [hw, false_implies, iff_true]
    exact ⟨mapUnits h x, by rw [normMap_mapUnits, relDeg_inf h, ite_eq_right (by simp [hw]), pow_one]⟩

lemma exists_pow_iff {n : ℕ} (hn : n ≠ 0) (x : (inf v).Completionˣ) :
    (∃ y, y ^ n = x) ↔ (Even n → sign v x = 1) := by
  constructor
  · rintro ⟨y, rfl⟩ ⟨k,hk⟩
    rw [hk, ← mul_two, pow_mul, sign_sq]
  · intro hx
    rcases Nat.even_or_odd n with he | ho
    · exact exists_pow _ _ (hx he) hn
    · have hu : sign v (x / x ^ n) = 1 := by
        rw [map_div, map_pow]
        rcases Int.units_eq_one_or (sign v x) with h|h
        · rw [h, one_pow, div_self']
        · rw [h, ho.neg_one_pow, div_self']
      obtain ⟨y,hy⟩ := exists_pow _ _ hu hn
      exact ⟨y*x, by rw [mul_pow, hy, div_mul_cancel]⟩

lemma index_ker_sign (v : InfinitePlace K) :
    (sign v).ker.index = if v.IsReal then 2 else 1 := by
  split
  · rename_i hv
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (sign_surjective hv), Subgroup.card_top]
    simp
  · rename_i hv
    rw [show (sign v).ker = ⊤ from top_unique (fun x _ =>
      sign_complex (InfinitePlace.not_isReal_iff_isComplex.mp hv) x), Subgroup.index_top]

lemma index_range_normMap (h : (inf w).comap i = inf v) :
    (normMap h).range.index = (inf w).relDeg i := by
  rw [relDeg_inf h]
  by_cases hw : w.IsComplex
  · simp [hw, range_normMap_complex h hw, index_ker_sign]
  · have htop : (normMap h).range = ⊤ :=
      top_unique fun x _ => (mem_range_normMap h x).mpr (fun hc => (hw hc).elim)
    simp [htop, hw]

lemma isOpen_range_normMap (h : (inf w).comap i = inf v) :
    IsOpen ((normMap h).range : Set (inf v).Completionˣ) :=
  Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
    ((isOpen_ker_sign v).mem_nhds (sign v).ker.one_mem)
    (ker_sign_le_range h))

end Place.Infinity

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/RingOfIntegers.lean -/
section

/- # Relative automorphisms on rings of integers -/

section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField

instance {K L : Type*} [Field K] [Field L] [Algebra K L] :
    SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) where
  smul_comm g a x := by
    simp only [Algebra.smul_def]
    apply RingOfIntegers.coe_injective
    change g (algebraMap K L (a : K) * (x : L)) =
      algebraMap K L (a : K) * g (x : L)
    rw [map_mul, AlgEquiv.commutes]

end OAI.NumberTheory.Transcendence.Arith

end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/Unramified.lean -/
section

/- # Cyclicity of unramified decomposition groups -/

section
noncomputable section

open NumberField Function MulAction
open scoped Pointwise

namespace OAI.NumberTheory.Transcendence.Arith.FinPlace
open Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

variable (K) (w : FinPlace L)

open Polynomial in
lemma card_le_of_pow_self {F : Type*} [CommRing F] [IsDomain F] [Finite F] {n : ℕ}
    (hn : 1 < n) (h : ∀ x : F, x ^ n = x) : Nat.card F ≤ n := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  by_contra! hc
  have hp : (X ^ n - X : Polynomial F).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X_pow, natDegree_X]
  rw [eq_zero_of_natDegree_lt_card_of_eval_eq_zero (X ^ n - X) (injective_id (α := F))
    (by simp [h]) (by rwa [hp]), natDegree_zero] at hp
  omega

local instance fintResInst : Finite (𝓞 L ⧸ w.asIdeal) := by
  have h : 0 < w.asIdeal.absNorm := by
    rw [absNorm_eq]; exact pow_pos w.resPrime.property.pos _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h
  exact (Nat.card_pos_iff.mp h).2

lemma exists_isArithFrobAt : ∃ g : Gal(L/K), IsArithFrobAt (𝓞 K) g w.asIdeal := by
  let invariant := Algebra.isInvariant_of_isGalois (𝓞 K) K L (𝓞 L)
  let : Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := ⟨fun b hb =>
    invariant.1 b fun g => by
      apply RingOfIntegers.coe_injective
      exact (algebraMap_galRestrict_apply (𝓞 K) g b).trans
        (congrArg (fun z : 𝓞 L => (z : L)) (hb g))⟩
  exact IsArithFrobAt.exists_of_isInvariant ..

variable {K w} {g : Gal(L/K)}

omit [NumberField K] [IsGalois K L] in
lemma mem_stabilizer_of_isArithFrobAt (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    g ∈ stabilizer Gal(L/K) (fin w) := by
  rw [mem_stabilizer_iff, smul_fin]
  congr 1
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [asIdeal_smul]
  exact hg.mem_stabilizer

omit [IsGalois K L] in
lemma relF_le_of_isArithFrobAt (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    w.relF (algebraMap K L) ≤ orderOf g := by
  let v := w.comap (algebraMap K L)
  let q := v.asIdeal.absNorm
  have hq : 1 < q := by
    rw [show q = _ from v.absNorm_eq]
    exact one_lt_pow₀ v.resPrime.property.one_lt v.f_pos.ne'
  let f := Ideal.Quotient.mk w.asIdeal
  have key (n : ℕ) (x : 𝓞 L) : f (g ^ n • x) = f x ^ (q ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, pow_succ q, pow_mul, ← ih]
      unfold q
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      exact hg.mk_apply _
  apply (pow_right_strictMono₀ hq).le_iff_le.mp
  rw [show q ^ w.relF (algebraMap K L) = Nat.card (𝓞 L ⧸ w.asIdeal) from
    (absNorm_relF (v := v) (w := w) rfl).symm.trans
      ((Ideal.absNorm_apply _).trans (Submodule.cardQuot_apply _))]
  apply card_le_of_pow_self (one_lt_pow₀ hq (orderOf_pos g).ne')
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change f y ^ _ = f y
  rw [← key, pow_orderOf_eq_one, one_smul]

lemma stabilizer_of_isArithFrobAt (he : w.relE (algebraMap K L) = 1)
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    stabilizer Gal(L/K) (fin w) = Subgroup.zpowers g := by
  symm
  refine Subgroup.eq_of_le_of_card_ge (by
    rw [Subgroup.zpowers_le]
    exact mem_stabilizer_of_isArithFrobAt hg) ?_
  rw [card_stabilizer, relDeg_fin, he, one_mul, Nat.card_zpowers]
  exact relF_le_of_isArithFrobAt hg

lemma isCyclic_stabilizer (he : w.relE (algebraMap K L) = 1) :
    IsCyclic (stabilizer Gal(L/K) (fin w)) := by
  obtain ⟨g,hg⟩ := exists_isArithFrobAt K w
  rw [stabilizer_of_isArithFrobAt he hg]
  infer_instance

lemma isCyclic_localGal {v : Place K} (h : (fin w).comap (algebraMap K L) = v)
    (he : w.relE (algebraMap K L) = 1) :
    letI := mapAlgebra _ h
    IsCyclic Gal((fin w).Completion/v.Completion) := by
  let := mapAlgebra _ h
  have := isCyclic_stabilizer he
  exact isCyclic_of_surjective _ (stabilizerEquiv h).surjective

end OAI.NumberTheory.Transcendence.Arith.FinPlace

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/Log.lean -/
section

/- # Logarithms at finite places

A common API for exponentials and logarithms over completions of number fields,
including lattice estimates and multiplicative powers indices. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open PadicComplex PadicComplex.LogTheory
open Filter Topology

variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime]

/- ## Logarithms -/

def FinPlace.log (v : FinPlace K) : v.place.Completion → v.place.Completion :=
  Classical.epsilon (IsLog v.resPrime.val)

namespace PPlace

variable (v : PPlace K p)

instance : Algebra ℤ_[p] v.place.Completion :=
  ((algebraMap ℚ_[p] _).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

instance : IsScalarTower ℤ_[p] ℚ_[p] v.place.Completion :=
  IsScalarTower.of_algebraMap_eq' rfl

omit [Fact p.Prime] in
def log : v.place.Completion → v.place.Completion := FinPlace.log v.val

lemma isLog : IsLog p v.log := by
  change IsLog p (Classical.epsilon (IsLog v.val.resPrime.val)
    : v.place.Completion → v.place.Completion)
  rw [v.property]
  exact Classical.epsilon_spec (exists_log p)

lemma map_log {F : Type*} [NormedField F] [CharZero F] {g : F → F} (hg : IsLog p g)
    (i : v.place.Completion →+* F) (hi : Isometry i) (x : v.place.Completion) :
    i (v.log x) = g (i x) :=
  v.isLog.map hg (approximation_of_proper p) i hi _

lemma log_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] ℂ_[p]) (x : v.place.Completion) :
    τ (v.log x) = PadicComplex.log (τ x) :=
  v.map_log (PadicComplex.isLog p) τ.toRingHom
    (AddMonoidHomClass.isometry_of_norm _ (v.norm_algHom τ)) _

lemma log_algebraMap (x : ℚ_[p]) :
    v.log (algebraMap ℚ_[p] _ x) = algebraMap ℚ_[p] _ (Padic.log x) :=
  ((Padic.isLog p).map v.isLog (approximation_padics p) _
    (AddMonoidHomClass.isometry_of_norm _ (fun _ => norm_algebraMap' ..)) x).symm

lemma continuousAt_log {x : v.place.Completion} (hx : x ≠ 0) :
    ContinuousAt v.log x := LogTheory.continuousAt_log v.isLog hx

lemma continuous_log_units :
    Continuous (fun x : v.place.Completionˣ => v.log x) :=
  continuous_iff_continuousAt.mpr fun x =>
    (v.continuousAt_log x.ne_zero).comp (Units.continuous_val.continuousAt)

end PPlace

namespace FinPlace
variable (w : FinPlace K)

lemma isLog : IsLog w.resPrime.val w.log :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  (show PPlace K w.resPrime.val from ⟨w,rfl⟩).isLog

def logAdd : Additive w.place.Completionˣ →+ w.place.Completion where
  toFun x := w.log x.toMul
  map_zero' := w.isLog.one
  map_add' x y := w.isLog.mul x.toMul.ne_zero y.toMul.ne_zero

@[simp] lemma logAdd_ofMul (x : w.place.Completionˣ) :
    w.logAdd (.ofMul x) = w.log x := rfl

end FinPlace

namespace PPlace
variable (v : PPlace K p)

omit [Fact p.Prime] in
def logAdd : Additive v.place.Completionˣ →+ v.place.Completion := FinPlace.logAdd v.val

omit [Fact p.Prime] in
@[simp] lemma logAdd_ofMul (x : v.place.Completionˣ) :
    v.logAdd (.ofMul x) = v.log x := rfl

lemma continuous_logAdd : Continuous v.logAdd := v.continuous_log_units

def rationalPrime : v.place.Completionˣ := Units.mk0 p (Nat.cast_ne_zero.mpr
  (Fact.out : p.Prime).ne_zero)

lemma exists_compact_mod_rationalPrime :
    ∃ s : Set v.place.Completionˣ, IsCompact s ∧ ∀ x, ∃ n : ℤ, x * v.rationalPrime ^ n ∈ s := by
  let s := {x : v.place.Completion | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ p}
  have hs : IsCompact s :=
    (isCompact_closedBall 0 p).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
       (isClosed_le continuous_norm continuous_const))
      (by simp [s, Set.subset_def])
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hne (x : s) : x.val ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le x.property.1)
  let u (x : s) := Units.mk0 x.val (hne x)
  have hc : Continuous u := Units.continuous_iff.mpr
    ⟨continuous_subtype_val, by simp only [Units.val_inv_eq_inv_val]; exact continuous_subtype_val.inv₀ hne⟩
  refine ⟨_, isCompact_range hc, fun x => ?_⟩
  have hp := (Fact.out : p.Prime)
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp1
  obtain ⟨n,hnf,hnt⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.ne_zero) hp1
  have hpn : 0 < (p : ℝ) ^ n := by positivity
  have hm : x.val * p ^ n ∈ s := by
    have e : ‖(p : v.place.Completion)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
    simpa only [s, Set.mem_ofPred_eq, norm_mul, norm_zpow, e, inv_zpow, ← div_eq_mul_inv,
      le_div_iff₀ hpn, div_le_iff₀ hpn, one_mul, mul_comm (p : ℝ), ← zpow_add_one₀ hp0.ne']
      using And.intro hnf hnt.le
  refine ⟨n, ⟨_,hm⟩, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val]; rfl

lemma bounded_log : ∃ C : ℝ, ∀ x, ‖v.log x‖ ≤ C := by
  obtain ⟨s,hs,hm⟩ := v.exists_compact_mod_rationalPrime
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn v.continuous_log_units.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  obtain rfl|hx := eq_or_ne x 0
  · simp [v.isLog.at_zero]
  have hp := (Fact.out : p.Prime)
  obtain ⟨n,hn⟩ := hm (Units.mk0 x hx)
  have h : ‖v.log (x * p ^ n)‖ ≤ C := by simpa [rationalPrime] using hC _ hn
  rw [v.isLog.mul hx (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)),
    v.isLog.zpow, v.isLog.at_p, mul_zero, add_zero] at h
  exact h.trans (le_max_left _ _)

/- ## Exponential on the small ball -/

def exp (x : v.place.Completion) : v.place.Completionˣ :=
  if h : ‖x‖ < expRadius p then
    Units.mk0 (NormedSpace.exp x) (close_ne (by
      rw [norm_exp_sub_one h]
      exact h.trans (expRadius_lt_one p)))
  else 1

lemma exp_val {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    (v.exp x).val = NormedSpace.exp x := by simp [exp, hx]

lemma close_exp {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    ‖(v.exp x).val - 1‖ < expRadius p := by
  rwa [v.exp_val hx, norm_exp_sub_one hx]

lemma norm_exp {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    ‖(v.exp x).val‖ = 1 :=
  close_norm ((v.close_exp hx).trans (expRadius_lt_one p))

lemma log_exp {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    v.log (v.exp x) = x := by
  rw [v.exp_val hx, LogTheory.log_exp v.isLog hx]

lemma exp_log (x : v.place.Completionˣ) (hx : ‖x.val - 1‖ < expRadius p) :
    v.exp (v.log x) = x := by
  have h : ‖v.log x‖ < expRadius p := by rwa [LogTheory.norm_log v.isLog hx]
  apply Units.ext
  rw [v.exp_val h, LogTheory.exp_log v.isLog hx]

lemma exp_add {x y : v.place.Completion} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    v.exp (x+y) = v.exp x * v.exp y := by
  have h := (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
  apply Units.ext
  rw [v.exp_val h, Units.val_mul, v.exp_val hx, v.exp_val hy, LogTheory.exp_add hx hy]

lemma injOn_exp : Set.InjOn v.exp (Metric.ball 0 (expRadius p)) :=
  Set.LeftInvOn.injOn (f := v.exp) (f₁' := fun x => v.log x)
    (fun _ hx => v.log_exp (by simpa using hx))

lemma exp_image (ε : ℝ) (hε : 0 < ε) :
    v.exp '' Metric.ball 0 ε ∈ 𝓝 1 := by
  change ∀ᶠ x in 𝓝 (1 : v.place.Completionˣ), ∃ y ∈ Metric.ball 0 ε, v.exp y = x
  have h : Tendsto Units.val (𝓝 (1 : v.place.Completionˣ)) (𝓝 1) :=
    Units.continuous_val.tendsto _
  filter_upwards [h (Metric.ball_mem_nhds (1 : v.place.Completion)
    (lt_min (expRadius_pos p) hε))] with x hx
  change x.val ∈ Metric.ball 1 (min (expRadius p) ε) at hx
  rw [Metric.mem_ball, dist_eq_norm, lt_min_iff] at hx
  exact ⟨v.log x, by simpa [LogTheory.norm_log v.isLog hx.1] using hx.2, v.exp_log x hx.1⟩

lemma exp_map {L : Type*} [Field L] [NumberField L] (w : PPlace L p)
    (i : v.place.Completion →+* w.place.Completion) (hi : Isometry i)
    {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    i (v.exp x) = (w.exp (i x)).val := by
  rw [← v.log_exp hx, v.exp_log _ (v.close_exp hx), v.map_log w.isLog _ hi]
  let y := Units.map i.toMonoidHom (v.exp x)
  have h : ‖y.val - 1‖ < expRadius p := by
    change ‖i (v.exp x) - 1‖ < _
    simpa using (hi.norm_map_of_map_zero (map_zero i) ((v.exp x).val - 1)).trans_lt
      (v.close_exp hx)
  exact congrArg Units.val (w.exp_log y h).symm

lemma isOpen_pow_range {n : ℕ} (hn : n ≠ 0) :
    IsOpen (Set.range (fun x : v.place.Completionˣ => x ^ n)) := by
  let f : v.place.Completionˣ →* _ := powMonoidHom n
  refine f.range.isOpen_of_mem_nhds (g := 1) ?_
  have hn0 : (n : v.place.Completion) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    (((continuous_id'.div_const (n : v.place.Completion)).tendsto 0)
      (by simpa using Metric.ball_mem_nhds (0 : v.place.Completion) (expRadius_pos p) :
        Metric.ball 0 (expRadius p) ∈ 𝓝 (0 / (n : v.place.Completion))))
  refine mem_of_superset (v.exp_image _ (lt_min hε (expRadius_pos p))) ?_
  rintro _ ⟨x,hx,rfl⟩
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hx
  have hxn : ‖x / n‖ < expRadius p := by
    simpa using (show x / n ∈ Metric.ball 0 (expRadius p) from h (by simpa using hx.1))
  refine ⟨v.exp (x/n), Units.ext ?_⟩
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, v.exp_val hxn, v.exp_val hx.2,
    ← LogTheory.exp_nat_mul hxn, mul_div_cancel₀ _ hn0]

end PPlace

namespace FinPlace
variable (w : FinPlace K)

lemma isOpen_pow_range {n : ℕ} (hn : n ≠ 0) :
    IsOpen (Set.range (fun x : w.place.Completionˣ => x ^ n)) :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  (show PPlace K w.resPrime.val from ⟨w,rfl⟩).isOpen_pow_range hn

lemma exists_small_equivariant_exp :
    ∃ f : w.place.Completion → w.place.Completionˣ, ∃ r > 0,
      (∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x * f y) ∧
      Set.InjOn f (Metric.ball 0 r) ∧
      (∀ ε > 0, f '' Metric.ball 0 ε ∈ 𝓝 1) ∧
      (∀ x, ‖x‖ < r → ∀ e : w.place.Completion →+* w.place.Completion, Isometry e →
        e (f x).val = (f (e x)).val ∧ ‖(f x).val‖ = 1) :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  let v : PPlace K w.resPrime.val := ⟨w,rfl⟩
  ⟨v.exp, _, expRadius_pos w.resPrime.val, fun _ _ => v.exp_add, v.injOn_exp, v.exp_image,
    fun _ hx _ he => ⟨v.exp_map v _ he hx, v.norm_exp hx⟩⟩

end FinPlace

/- ## Norm-trace formula -/

lemma PadicComplex.IsLog.prod {F : Type*} [NormedField F] {g : F → F}
    {q : ℕ} (hg : IsLog q g) {ι : Type*} (s : Finset ι) (x : ι → F)
    (hx : ∀ i ∈ s, x i ≠ 0) : g (∏ i ∈ s, x i) = ∑ i ∈ s, g (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hg.one]
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hx
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hg.mul hx.1 (Finset.prod_ne_zero_iff.mpr hx.2),
      ih hx.2]

namespace PPlace
variable (v : PPlace K p)

lemma log_norm_formula {F : Type*} [Field F] [CharZero F] [Algebra ℚ_[p] F]
    [Algebra F v.place.Completion] [IsScalarTower ℚ_[p] F v.place.Completion]
    (g : F → F) (τ : F →ₐ[ℚ_[p]] ℂ_[p]) (hτ : ∀ x, τ (g x) = PadicComplex.log (τ x))
    (x : v.place.Completion) :
    g (Algebra.norm F x) = Algebra.trace F _ (v.log x) := by
  have : FiniteDimensional F v.place.Completion := Module.Finite.of_restrictScalars_finite ℚ_[p] _ _
  let := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] F ℂ_[p] := IsScalarTower.of_algebraMap_eq (τ.commutes · |>.symm)
  apply (algebraMap F ℂ_[p]).injective
  change ∀ x, (algebraMap F ℂ_[p]) (g x) = PadicComplex.log ((algebraMap F ℂ_[p]) x) at hτ
  rw [hτ]
  obtain rfl|hx := eq_or_ne x 0
  · simp [v.isLog.at_zero, PadicComplex.log_zero]
  rw [Algebra.norm_eq_prod_embeddings, PadicComplex.IsLog.prod (PadicComplex.isLog p), trace_eq_sum_embeddings]
  · exact Finset.sum_congr rfl fun σ _ => (v.log_algHom (σ.restrictScalars ℚ_[p]) _).symm
  · exact fun σ _ => (map_ne_zero σ).mpr hx

lemma log_norm (x : v.place.Completion) :
    Padic.log (Algebra.norm ℚ_[p] x) = Algebra.trace ℚ_[p] _ (v.log x) :=
  v.log_norm_formula Padic.log (Algebra.ofId ℚ_[p] ℂ_[p])
    (fun _ => (PadicComplex.log_algebraMap _).symm) x

lemma log_norm_rel {L : Type*} [Field L] [NumberField L] (w : PPlace L p)
    [Algebra v.place.Completion w.place.Completion]
    [IsScalarTower ℚ_[p] v.place.Completion w.place.Completion]
    (x : w.place.Completion) :
    v.log (Algebra.norm v.place.Completion x) = Algebra.trace v.place.Completion _ (w.log x) :=
  w.log_norm_formula v.log (IsAlgClosed.lift (R := ℚ_[p])) (v.log_algHom _) x

end PPlace

/- ## Index of multiplication-by-n -/

section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma nsmul_index_of_finite_coker (n : ℕ) (ha : Function.Injective (fun a : A => n • a))
    (i : A →+ B) (hi : Function.Injective i) (hfin : i.range.FiniteIndex) :
    (nsmulAddMonoidHom (α := B) n).range.index =
      (nsmulAddMonoidHom (α := A) n).range.index *
        Nat.card (nsmulAddMonoidHom (α := B) n).ker := by
  let f : A →+ A := nsmulAddMonoidHom n
  let g : B →+ B := nsmulAddMonoidHom n
  have h : i.range.relIndex (i.range ⊔ g.ker) = Nat.card g.ker := by
    have he : i.range.addSubgroupOf g.ker = ⊥ := by
      refine bot_unique ?_
      rintro ⟨b,hb⟩ ⟨a,rfl⟩
      change n • i a = 0 at hb
      rw [← map_nsmul, ← map_zero i] at hb
      have ha0 : a = 0 := ha (by simpa using hi hb)
      exact AddSubgroup.mem_bot.mpr (Subtype.ext (show i a = 0 from by simp [ha0]))
    rw [AddSubgroup.relIndex_sup_left, AddSubgroup.relIndex, he, AddSubgroup.index_bot]
  have hl := i.range.relIndex_mul_index (show i.range ≤ i.range ⊔ g.ker from le_sup_left)
  rw [h] at hl
  have he := congrArg (fun f : A →+ B => f.range.index)
    (show i.comp f = g.comp i from AddMonoidHom.ext fun a => map_nsmul i n a)
  simp only [AddMonoidHom.range_comp, AddSubgroup.index_map,
    (AddMonoidHom.ker_eq_bot_iff _).mpr hi, sup_bot_eq] at he
  change g.range.index = f.range.index * Nat.card g.ker
  apply mul_left_cancel₀ hfin.index_ne_zero
  calc
    _ = Nat.card g.ker * ((i.range ⊔ g.ker).index * g.range.index) := by rw [← mul_assoc, hl]
    _ = _ := by rw [← he]; ac_rfl

lemma nsmul_index_int (n : ℕ) :
    (nsmulAddMonoidHom (α := ℤ) n).range.index = n := by
  have he : (nsmulAddMonoidHom (α := ℤ) n).range = AddSubgroup.zmultiples (n : ℤ) := by
    ext
    simp [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff, mul_comm]
  rw [he, Int.index_zmultiples, Int.natAbs_natCast]

lemma nsmul_index_prod (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).range.index =
      (nsmulAddMonoidHom (α := A) n).range.index * (nsmulAddMonoidHom (α := B) n).range.index := by
  rw [← AddSubgroup.index_prod]
  congr 1
  ext x
  simp [AddSubgroup.mem_prod, AddMonoidHom.mem_range, Prod.ext_iff, exists_and_right, exists_and_left]

lemma nsmul_index_pi_const (n : ℕ) (ι : Type*) [Fintype ι] :
    (nsmulAddMonoidHom (α := ι → A) n).range.index =
      (nsmulAddMonoidHom (α := A) n).range.index ^ Fintype.card ι := by
  have h : (nsmulAddMonoidHom (α := ι → A) n).range =
      AddSubgroup.pi Set.univ (fun _ => (nsmulAddMonoidHom n).range) := by
    ext
    simp [AddSubgroup.mem_pi, AddMonoidHom.mem_range, funext_iff, Classical.skolem]
  rw [h, AddSubgroup.index_pi, Finset.prod_const, Finset.card_univ]

variable (p)

lemma nsmul_index_padicInt {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := ℤ_[p]) n).range.index = p ^ padicValNat p n := by
  rw [Nat.padicValNat_def]
  let m := multiplicity p n
  let f := (PadicInt.toZModPow m (p := p)).toAddMonoidHom
  have he : (nsmulAddMonoidHom n).range = f.ker := by
    have hd : (n : ℤ_[p]).valuation = m := by
      rw [← Int.ofNat_inj, ← PadicInt.valuation_coe, PadicInt.coe_natCast,
        Padic.valuation_natCast]
    ext x
    change _ ↔ x ∈ RingHom.ker (PadicInt.toZModPow m)
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, nsmul_eq_mul, eq_comm (b := x), ← dvd_def]
    rw [PadicInt.unitCoeff_spec (Nat.cast_ne_zero.mpr hn), hd, Units.mul_left_dvd]
  have hsur : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr fun x =>
    ⟨(x.val : ℤ_[p]), by simp [f]⟩
  rw [he, AddSubgroup.index_ker, hsur, AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card]

end

/- ## Lattices -/

/- In a finite-dimensional normed space, every neighborhood contains the image
of an injective map from a free integral lattice, still a neighborhood. -/
lemma exists_small_padic_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] {d : ℕ} (hd : Module.finrank ℚ_[p] E = d)
    {s : Set E} (hs : s ∈ 𝓝 0) :
    ∃ i : (Fin d → ℤ_[p]) →+ E,
      Function.Injective i ∧ (∀ x, i x ∈ s) ∧ Set.range i ∈ 𝓝 0 := by
  let e : (Fin d → ℚ_[p]) ≃L[ℚ_[p]] E := .ofFinrankEq (by simp [hd])
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    ((e.continuous.tendsto 0) (show s ∈ _ from by simpa using hs))
  obtain ⟨c,c0,cε⟩ := NormedField.exists_norm_lt ℚ_[p] hε
  have cn := norm_pos_iff.mp c0
  let coe (x : Fin d → ℤ_[p]) := fun j => (x j : ℚ_[p])
  let i := AddMonoidHom.mk' (fun x => e (c • coe x)) fun x y => by
    have : coe (x + y) = coe x + coe y := by ext; simp [coe]
    rw [this, smul_add, map_add]
  refine ⟨i, fun x y he => ?_, fun x => ?_, ?_⟩
  · have : coe x = coe y := smul_right_injective _ cn (e.injective he)
    exact funext fun j => Subtype.ext (congrFun this j)
  · have hx : ‖coe x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (x j).property
    have hx' : ‖c‖ * ‖coe x‖ < ε := (mul_le_of_le_one_right c0.le hx).trans_lt cε
    exact h (show c • coe x ∈ _ by simpa [norm_smul] using hx')
  · have ht : Tendsto (fun x => c⁻¹ • e.symm x) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_const_smul c⁻¹ |>.comp e.symm.continuous).tendsto 0
    refine mem_of_superset (ht (Metric.closedBall_mem_nhds _ zero_lt_one)) ?_
    intro y hy
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg zero_le_one] at hy
    refine ⟨fun j => ⟨_,hy j⟩, ?_⟩
    change e (c • c⁻¹ • e.symm y) = y
    rw [smul_inv_smul₀ cn, ContinuousLinearEquiv.apply_symm_apply]

namespace PPlace
variable (v : PPlace K p)

/- Compact-by-cyclic implies these open subgroups have finite index. -/
lemma finiteIndex_of_isOpen_of_rationalPrime
    (H : AddSubgroup (Additive v.place.Completionˣ))
    (ho : IsOpen (H : Set (Additive v.place.Completionˣ)))
    (h : Additive.ofMul v.rationalPrime ∈ H) : H.FiniteIndex := by
  let q := QuotientAddGroup.mk' H
  obtain ⟨s,hs,hm⟩ := v.exists_compact_mod_rationalPrime
  have : DiscreteTopology (Additive v.place.Completionˣ ⧸ H) := QuotientAddGroup.discreteTopology_iff.mpr ho
  have e : (fun x => q (.ofMul x)) '' s = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H y
    obtain ⟨n,hn⟩ := hm x.toMul
    refine ⟨_, hn, ?_⟩
    change q (x + n • Additive.ofMul v.rationalPrime) = q x
    rw [map_add, show q (n • _) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (H.zsmul_mem h n)]
    exact add_zero (q x)
  have hc : Continuous q := QuotientAddGroup.continuous_mk
  have : CompactSpace (Additive v.place.Completionˣ ⧸ H) := ⟨e ▸ hs.image hc⟩
  have : Finite (Additive v.place.Completionˣ ⧸ H) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩

/- Up to finite index, the local multiplicative group is a copy of
`ℤ × ℤ_p^d`. -/
lemma exists_lattice :
    ∃ f : (ℤ × (Fin v.val.deg → ℤ_[p])) →+ Additive v.place.Completionˣ,
      Function.Injective f ∧ f.range.FiniteIndex := by
  obtain ⟨i,hi,hsmall,ho⟩ := exists_small_padic_lattice v.finrank
    (Metric.ball_mem_nhds 0 (expRadius_pos p))
  simp only [Metric.mem_ball, dist_zero_right] at hsmall
  let g := AddMonoidHom.mk' (fun x => Additive.ofMul (v.exp (i x))) fun x y => by
    rw [map_add, v.exp_add (hsmall x) (hsmall y)]
    rfl
  let P := Additive.ofMul v.rationalPrime
  let f : (ℤ × (Fin v.val.deg → ℤ_[p])) →+ Additive v.place.Completionˣ :=
    AddMonoidHom.mk' (fun x => x.1 • P + g x.2) fun x y => by
      rw [Prod.fst_add, Prod.snd_add, add_smul x.1 y.1 P, map_add, add_add_add_comm]
  refine ⟨f, (injective_iff_map_eq_zero f).mpr ?_,
    v.finiteIndex_of_isOpen_of_rationalPrime _ ?_ ⟨(1,0), by
      change (1 : ℤ) • P + g 0 = P; simp⟩⟩
  · rintro ⟨n,x⟩ he
    change n • P + g x = 0 at he
    have hxlog := congrArg v.logAdd he
    have hP : v.logAdd P = 0 := v.isLog.at_p
    rw [map_add, map_zsmul, hP, smul_zero, zero_add, show v.logAdd (g x) = i x from
      v.log_exp (hsmall x), map_zero, ← i.map_zero] at hxlog
    obtain rfl := hi hxlog
    rw [map_zero, add_zero] at he
    change v.rationalPrime ^ n = 1 at he
    have hn := congrArg (fun x => ‖Units.val x‖) he
    simp only [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_one, norm_one] at hn
    have hanti := zpow_right_strictAnti₀ (norm_pos_iff.mpr v.rationalPrime.ne_zero)
      (LogTheory.norm_p_lt_one p _)
    have : n = 0 := hanti.injective (hn.trans (zpow_zero _).symm)
    rw [this]
    rfl
  · apply f.range.isOpen_of_mem_nhds (g := 0)
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ho
    refine mem_of_superset (v.exp_image ε hε) ?_
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := he hy
    refine ⟨(0,x),?_⟩
    change (0 : ℤ) • P + g x = g x
    simp

lemma index_pow_range {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom (α := v.place.Completionˣ) n).range.index =
      n * (p ^ padicValNat p n)^v.val.deg * Nat.card (rootsOfUnity n v.place.Completion) := by
  obtain ⟨i,hi,hf⟩ := v.exists_lattice
  have ha : Function.Injective (fun x : ℤ × (Fin v.val.deg → ℤ_[p]) => n • x) :=
    nsmul_right_injective hn
  have h := nsmul_index_of_finite_coker n ha i hi hf
  rw [nsmul_index_prod, nsmul_index_int, nsmul_index_pi_const,
    nsmul_index_padicInt p hn, Fintype.card_fin] at h
  exact h

end PPlace

namespace FinPlace
variable (w : FinPlace K)

lemma index_pow_range {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom (α := w.place.Completionˣ) n).range.index =
      n * (w.resPrime.val ^ padicValNat w.resPrime.val n)^w.deg *
        Nat.card (rootsOfUnity n w.place.Completion) :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  (show PPlace K w.resPrime.val from ⟨w,rfl⟩).index_pow_range hn

lemma finiteIndex_pow_range {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom (α := w.place.Completionˣ) n).range.FiniteIndex := by
  have : NeZero n := ⟨hn⟩
  exact ⟨by
    rw [w.index_pow_range hn]
    exact mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ (pow_ne_zero _ w.resPrime.property.ne_zero)))
      Nat.card_pos.ne'⟩

end FinPlace
end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/QBot.lean -/
section

/- # Places over the bottom field

Identify its finite places with rational primes. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

namespace FinPlace

variable {K : Type*} [Field K] [NumberField K]

lemma resPrime_surjective : Function.Surjective (resPrime (K := K)) := by
  intro p
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨v, hv⟩ := pPlaces_nonempty K p.val
  exact ⟨v, Subtype.ext (mem_pPlaces.mp hv)⟩

lemma resPrime_injective (h : Module.finrank ℚ K = 1) :
    Function.Injective (resPrime (K := K)) := by
  intro v w e
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have h' : (pPlaces K v.resPrime.val).card ≤ 1 :=
    (card_pPlaces_le _ _).trans h.le
  exact Finset.card_le_one.mp h' v (mem_pPlaces.mpr rfl) w (mem_pPlaces.mpr (by rw [e]))

lemma deg_one (v : FinPlace K) (h : Module.finrank ℚ K = 1) : v.deg = 1 :=
  Nat.le_antisymm (v.place.deg_le_finrank.trans h.le) v.deg_pos

lemma absNorm_of_rank_one (v : FinPlace K) (h : Module.finrank ℚ K = 1) :
    v.asIdeal.absNorm = v.resPrime.val := by
  rw [v.absNorm_eq, (mul_eq_one.mp (v.deg_one h)).2, pow_one]

end FinPlace

lemma finrank_QBot : Module.finrank ℚ ((⊥ : IntermediateField ℚ ℂ)) = 1 := by simp

namespace FinPlace

def botEquiv : FinPlace ((⊥ : IntermediateField ℚ ℂ)) ≃ Nat.Primes :=
  Equiv.ofBijective resPrime ⟨resPrime_injective finrank_QBot, resPrime_surjective⟩

lemma botEquiv_apply (v : FinPlace ((⊥ : IntermediateField ℚ ℂ))) : botEquiv v = v.resPrime := rfl

lemma absNorm_bot (v : FinPlace ((⊥ : IntermediateField ℚ ℂ))) :
    v.asIdeal.absNorm = v.resPrime.val :=
  v.absNorm_of_rank_one finrank_QBot

end FinPlace

instance (p : ℕ) : Subsingleton (PPlace ((⊥ : IntermediateField ℚ ℂ)) p) :=
  ⟨fun v w => Subtype.ext (FinPlace.botEquiv.injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩

lemma pPlaces_bot (p : ℕ) [h : Fact p.Prime] :
    pPlaces ((⊥ : IntermediateField ℚ ℂ)) p = {FinPlace.botEquiv.symm ⟨p, h.out⟩} := by
  ext v
  rw [mem_pPlaces, Finset.mem_singleton]
  constructor
  · intro hv
    have he : FinPlace.botEquiv v = (⟨p, h.out⟩ : Nat.Primes) := Subtype.ext hv
    exact FinPlace.botEquiv.injective (he.trans
      (FinPlace.botEquiv.apply_symm_apply (⟨p, h.out⟩ : Nat.Primes)).symm)
  · intro hv
    have he := (congrArg FinPlace.botEquiv hv).trans (FinPlace.botEquiv.apply_symm_apply _)
    exact congrArg Subtype.val he

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/Budget.lean -/
section

/- # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple. -/

section
noncomputable section

open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

variable (v : Place K)

/- Local sup of a tuple (intended for finite range). -/
def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)

lemma abvMax_nonneg (x : ι → K) : 0 ≤ v.abvMax x :=
  Real.iSup_nonneg (fun _ => v.abv.nonneg _)

@[simp] lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]

variable {x : ι → K}

lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i

lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr

lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)

lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩

lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))

lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))

lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)

lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]

lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i

lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])

lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm

lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]

lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring

end Place

lemma dvd_finprod {M : Type*} [CommMonoid M] {f : ι → M}
    (hf : HasFiniteMulSupport f) (i : ι) : f i ∣ ∏ᶠ j, f j := by
  by_cases hi : f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)

namespace FinPlace

variable (w : FinPlace K)

lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩

lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'

lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one (map_zero_le w.abv 1) (map_one w.abv))

end FinPlace

namespace Place

lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (hR _)))

variable (v : Place K) {x : ι → K}

lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)

lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)

lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _

lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)

omit [Field K] [NumberField K] in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩

lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none

lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))

lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)

end Place

variable {x : ι → K}

namespace Emb

variable {E : Type*} [Field E]

lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

end Emb

lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm

end OAI.NumberTheory.Transcendence.Arith

end
end

end
