import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.WittVector.Compare
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior028
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior040
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior096
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior013
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior031
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior098
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior100

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.ABC.Witt.Specialization
section
namespace OAI.NumberTheory.ABC.Witt

open Filter

lemma frequently_embeds (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ᶠ p : Nat.Primes in cofinite, Nonempty (K →+* ℚ_[p]) := by
  have hw := OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assemblyStep K 0

  apply frequently_cofinite_iff_infinite.mpr
  intro hfin
  obtain ⟨b, hb⟩ := (hfin.image fun p : Nat.Primes ↦ Real.log p.val).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt b
  obtain ⟨s, ⟨S, hS, good⟩, hs⟩ := (hw.and_eventually (eventually_ge_atTop n)).exists
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by simpa using hS)
  exact hn.not_ge ((Nat.cast_le.mpr hs).trans
    ((good p hp).1.1.trans (hb ⟨p, (good p hp).2, rfl⟩)))

lemma frequently_witt (R : Type*) [CommRing R] [Algebra ℤ R]
    [Algebra.FiniteType ℤ R] [CharZero R] (s : ℕ) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, Nonempty (R →+* W p s (ZMod p)) := by
  obtain ⟨K, _, h⟩ := OAI.NumberTheory.Transcendence.exists_padic_specialization R
  apply OAI.NumberTheory.Transcendence.primes_tendsto.frequently
  refine ((frequently_embeds K).and_eventually h).mono ?_
  rintro p ⟨⟨ψ⟩, hp⟩
  obtain ⟨φ⟩ := hp ψ
  exact ⟨inferInstance, ⟨W.ofFull.comp ((WittVector.fromPadicInt _).comp φ)⟩⟩

end OAI.NumberTheory.ABC.Witt
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic
section
noncomputable section
open Filter
namespace OAI.NumberTheory.Vojta.Geometry
variable {ι : Type*} (u : Ultrafilter ι) (F : ι → Type*) [∀ i, CommRing (F i)]

private def ultraCon : RingCon (∀ i, F i) where
  r x y := ∀ᶠ i in u, x i = y i
  iseqv := {
    refl := fun _ => .of_forall fun _ => rfl
    symm := fun h => h.mono fun _ => Eq.symm
    trans := fun h k => (h.and k).mono fun _ e => e.1.trans e.2
  }
  mul' h k := (h.and k).mono fun _ e => congrArg₂ (· * ·) e.1 e.2
  add' h k := (h.and k).mono fun _ e => congrArg₂ (· + ·) e.1 e.2

private lemma ultraCon_isField (F : ι → Type*) [∀ i, Field (F i)] :
    IsField (ultraCon u F).Quotient := by
  refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, ?_⟩
  · have h : ∀ᶠ i in u, (0 : F i) = 1 :=
      ((ultraCon u F).eq (a := 0) (b := 1)).mp h
    obtain ⟨_, hi⟩ := h.exists
    exact zero_ne_one hi
  · intro a
    obtain ⟨x, rfl⟩ := (ultraCon u F).mk'_surjective a
    intro h
    have hx : ∀ᶠ i in u, x i ≠ 0 :=
      Ultrafilter.frequently_iff_eventually.mp <| not_eventually.mp
        (fun e => h (((ultraCon u F).eq (a := x) (b := 0)).mpr e))
    refine ⟨(ultraCon u F).mk' x⁻¹, ?_⟩
    rw [← map_mul]
    exact ((ultraCon u F).eq (a := _) (b := 1)).mpr
      (hx.mono fun _ e => mul_inv_cancel₀ e)

section

def Ultrafield : Type _ := (ultraCon u F).Quotient

namespace Ultrafield

instance instCommRing : CommRing (Ultrafield u F) :=
  inferInstanceAs (CommRing (ultraCon u F).Quotient)

variable {u F}

def mk : (∀ i, F i) →+* Ultrafield u F := (ultraCon u F).mk'

lemma mk_surjective : Function.Surjective (mk (u := u) (F := F)) :=
  (ultraCon u F).mk'_surjective

lemma mk_eq_mk {x y : ∀ i, F i} :
    mk (u := u) x = mk y ↔ ∀ᶠ i in u, x i = y i := (ultraCon u F).eq

def rep (x : Ultrafield u F) : ∀ i, F i :=
  (mk_surjective x).choose

@[simp] lemma mk_rep (x : Ultrafield u F) : mk (rep x) = x :=
  (mk_surjective x).choose_spec

lemma mk_ne_mk {x y : ∀ i, F i} :
    mk (u := u) x ≠ mk y ↔ ∀ᶠ i in u, x i ≠ y i := by
  rw [Ne, mk_eq_mk, not_eventually, Ultrafilter.frequently_iff_eventually]

lemma mk_eq_zero {x : ∀ i, F i} :
    mk (u := u) x = 0 ↔ ∀ᶠ i in u, x i = 0 := by
  rw [← map_zero mk, mk_eq_mk]
  rfl

lemma mk_ne_zero {x : ∀ i, F i} :
    mk (u := u) x ≠ 0 ↔ ∀ᶠ i in u, x i ≠ 0 := by
  rw [← map_zero mk, mk_ne_mk]
  rfl

lemma mk_eq_iff {x : ∀ i, F i} {y : Ultrafield u F} :
    mk x = y ↔ ∀ᶠ i in u, x i = rep y i := by
  rw [← mk_eq_mk, mk_rep]

lemma eventually_rep_mk (u : Ultrafilter ι) (x : ∀ i, F i) :
    ∀ᶠ i in u, rep (mk (u := u) x) i = x i :=
  mk_eq_mk.mp (mk_rep _)

instance [∀ i, CharZero (F i)] : CharZero (Ultrafield u F) where
  cast_injective m n h := by
    have H : mk (u := u) (m : ∀ i, F i) = mk n := by rw [map_natCast, map_natCast, h]
    simp only [mk_eq_mk, Pi.natCast_apply, Nat.cast_inj] at H
    exact H.exists.choose_spec

def lift {R : Type*} [NonAssocSemiring R] (f : (∀ i, F i) →+* R)
    (h : ∀ x y, (∀ᶠ i in u, x i = y i) → f x = f y) :
    Ultrafield u F →+* R :=
  (ultraCon u F).lift f (fun _ _ => h _ _)

@[simp] lemma lift_mk {R : Type*} [NonAssocSemiring R] (f : (∀ i, F i) →+* R)
    (h : ∀ x y, (∀ᶠ i in u, x i = y i) → f x = f y)
    (x : ∀ i, F i) :
    lift f h (mk x) = f x := by rfl

variable {G : ι → Type*} [∀ i, CommRing (G i)]

def map (f : ∀ i, F i →+* G i) : Ultrafield u F →+* Ultrafield u G :=
  lift (mk.comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom F i)))
    (fun _ _ h => mk_eq_mk.mpr (h.mono fun i e => congrArg (f i) e))

@[simp] lemma map_mk (f : ∀ i, F i →+* G i) (x : ∀ i, F i) :
    map f (mk (u := u) x) = mk (fun i => f i (x i)) := by rfl

variable {κ : Type*} {v : Ultrafilter κ}

def reindex (σ : κ → ι) (h : Tendsto σ v u) :
    Ultrafield u F →+* Ultrafield v (fun j => F (σ j)) :=
  lift (mk.comp (RingHom.pi fun j => Pi.evalRingHom F (σ j)))
    (fun _ _ e => mk_eq_mk.mpr (h.eventually e))

@[simp] lemma reindex_mk (σ : κ → ι) (h : Tendsto σ v u) (x : ∀ i, F i) :
    reindex σ h (mk x) = mk (fun j => x (σ j)) := by rfl

section Germ

variable (u) (K : Type*) [CommRing K]

def germEquiv : Ultrafield u (fun _ => K) ≃+* Germ (u : Filter ι) K := by
  refine RingEquiv.ofBijective
    (lift (Germ.coeRingHom _) (fun _ _ h => Germ.coe_eq.mpr h)) ⟨?_, ?_⟩
  · intro x y e
    obtain ⟨_, rfl⟩ := mk_surjective x
    obtain ⟨_, rfl⟩ := mk_surjective y
    exact mk_eq_mk.mpr (Germ.coe_eq.mp e)
  · intro x
    refine Germ.inductionOn x fun f => ⟨mk f, ?_⟩
    rfl

@[simp] lemma germEquiv_mk (x : ι → K) :
    germEquiv u K (mk x) = (x : Germ (u : Filter ι) K) := by rfl

@[simp] lemma germEquiv_symm_coe (x : ι → K) :
    (germEquiv u K).symm x = mk x :=
  (germEquiv u K).symm_apply_eq.mpr (germEquiv_mk u K x).symm

end Germ

section Field
variable {F : ι → Type*} [∀ i, Field (F i)]

lemma isField (u : Ultrafilter ι) (F : ι → Type*) [∀ i, Field (F i)] :
    IsField (Ultrafield u F) := ultraCon_isField u F

instance instField : Field (Ultrafield u F) := (isField u F).toField

@[simp] lemma mk_inv (x : ∀ i, F i) :
    mk (u := u) x⁻¹ = (mk x)⁻¹ := by
  by_cases h : mk (u := u) x = 0
  · rw [h, inv_zero]
    simpa only [mk_eq_zero, Pi.inv_apply, inv_eq_zero] using h
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← map_one mk]
    exact mk_eq_mk.mpr ((mk_ne_zero.mp h).mono fun _ => inv_mul_cancel₀)

@[simp] lemma mk_div (x y : ∀ i, F i) :
    mk (u := u) (x / y) = mk x / mk y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, mk_inv]

end Field

end Ultrafield

end

end OAI.NumberTheory.Vojta.Geometry
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ExceptionalPolynomial
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

open Filter MvPolynomial NumberField OAI.NumberTheory.ABC.Witt

namespace Descent

variable {ι α : Type}

section
open OAI.NumberTheory.Vojta.Geometry Ultrafield

private lemma projection {u : Ultrafilter ι} {p : ι → ℕ} [∀ i, Fact (p i).Prime] {ν : Type}
    {S : Finset ν} {c : (i : ι) → ν → ZMod (p i)}
    (hp : Tendsto p u atTop)
    (hc : ∀ i, ∃ m ∈ S, c i m ≠ 0) :
    ∃ a : ν → ℚ, (∃ m ∈ S, a m ≠ 0) ∧
      ∀ t : ν → ℤ, ∑ m ∈ S, t m • a m ≠ 0 →
        ∀ᶠ i in u, ∑ m ∈ S, t m • c i m ≠ 0 := by
  let R := Ultrafield u (fun i => ZMod (p i))
  let : CharZero R := charZero_of_inj_zero fun n hn => by
    have he : ∀ᶠ i in u, (n : ZMod (p i)) = 0 :=
      (mk_eq_zero (x := (n : ∀ i, ZMod (p i)))).mp (by rwa [map_natCast])
    obtain ⟨i, hi, hlt⟩ := (he.and (hp.eventually (eventually_gt_atTop n))).exists
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff ..).mp hi) hlt
  obtain ⟨m, hm, he⟩ := (Ultrafilter.eventually_exists_mem_iff S.finite_toSet
    (P := fun m i => c i m ≠ 0) (f := u)).mp (Eventually.of_forall hc)
  let C (m : ν) : ∀ i, ZMod (p i) := fun i => c i m
  have hC : (mk (C m) : R) ≠ 0 := mk_ne_zero.mpr he
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hC
  refine ⟨fun m => f (mk (C m)), ⟨m, hm, hf⟩, fun t ht => ?_⟩
  have hsum : f (mk (∑ m ∈ S, t m • C m)) ≠ 0 := by
    simpa only [map_sum, map_zsmul] using ht
  filter_upwards [(mk_ne_zero (x := ∑ m ∈ S, t m • C m) (u := u)).mp
    (fun e => hsum (e ▸ map_zero f))] with i hi
  simpa only [Finset.sum_apply, Pi.smul_apply] using hi

end

section

variable {ν K : Type} [Field K] [NumberField K]

private lemma trace_detect {x : K} (hx : x ≠ 0) :
    ∃ b : 𝓞 K, Algebra.trace ℚ K (x * b.val) ≠ 0 := by
  have ha : IsAlgebraic ℤ x⁻¹ :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨n, hn, hi⟩ := ha.exists_integral_multiple
  refine ⟨⟨_, hi⟩, ?_⟩
  change Algebra.trace ℚ K (x * (n • x⁻¹)) ≠ 0
  rw [mul_smul_comm, mul_inv_cancel₀ hx, zsmul_eq_mul, mul_one,
    ← map_intCast (algebraMap ℚ K), Algebra.trace_algebraMap, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (by exact_mod_cast hn)

private lemma trace_dot {S : Finset ν} {a : ν → ℚ} {y : ν → 𝓞 K}
    (hy : ∑ m ∈ S, a m • (y m).val ≠ 0) :
    ∃ b : 𝓞 K, ∑ m ∈ S, (Algebra.trace ℤ _ (y m * b)) • a m ≠ 0 := by
  obtain ⟨b, hb⟩ := trace_detect hy
  rw [Finset.sum_mul, map_sum] at hb
  refine ⟨b, ?_⟩
  simp_rw [zsmul_eq_mul, Algebra.coe_trace_int]
  convert hb using 1
  apply Finset.sum_congr rfl
  intro m _
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
  rfl

variable [IsGalois ℚ K]

private lemma trace_sum (x : 𝓞 K) :
    (Algebra.trace ℤ _ x : 𝓞 K) = ∑ σ : Gal(K/ℚ), RingOfIntegers.mapRingHom σ.toRingHom x := by
  have h := trace_eq_sum_automorphisms (K := ℚ) (x := x.val)
  rw [← Algebra.coe_trace_int, map_intCast] at h
  apply RingOfIntegers.ext
  simp only [map_intCast, map_sum]
  exact h

private lemma reduce_dot {R : Type} [CommRing R] (red : 𝓞 K →+* R)
    {S : Finset ν} {y : ν → 𝓞 K} {b : 𝓞 K} {c : ν → R}
    (h : ∑ m ∈ S, (Algebra.trace ℤ _ (y m * b)) • c m ≠ 0) :
    ∃ σ : Gal(K/ℚ), ∑ m ∈ S, c m * red (RingOfIntegers.mapRingHom σ.toRingHom (y m)) ≠ 0 := by
  contrapose! h
  simp_rw [zsmul_eq_mul, ← map_intCast red, trace_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  simp_rw [map_mul]
  rw [show (0 : R) = (∑ m ∈ S, c m * red (RingOfIntegers.mapRingHom σ.toRingHom (y m))) *
      red (RingOfIntegers.mapRingHom σ.toRingHom b) by rw [h, zero_mul], Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm, mul_assoc]

end

section

variable [Finite α]

private lemma equation {u : Ultrafilter ι} {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    (hp : Tendsto p u atTop)
    {P : (i : ι) → MvPolynomial α (ZMod (p i))} {d : ℕ}
    (hne : ∀ i, P i ≠ 0) (hd : ∀ i, (P i).IsHomogeneous d) :
    ∃ Q : MvPolynomial α ℚ, Q ≠ 0 ∧ Q.IsHomogeneous d ∧
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (x : α → 𝓞 K),
      aeval (fun j => (x j).val) Q ≠ 0 →
        ∀ᶠ i in u, ∀ red : 𝓞 K →+* ZMod (p i),
          ∃ σ : Gal(K/ℚ), eval (red ∘ RingOfIntegers.mapRingHom σ.toRingHom ∘ x) (P i) ≠ 0 := by
  classical
  let S : Finset (α →₀ ℕ) := (Finsupp.finite_of_degree_eq d).toFinset
  have hS (m) : m ∈ S ↔ m.degree = d := Set.Finite.mem_toFinset _
  have hs (i) : (P i).support ⊆ S := by
    intro m hm
    rw [hS, Finsupp.degree_eq_weight_one]
    exact hd i (mem_support_iff.mp hm)
  have hc (i) : ∃ m ∈ S, (P i).coeff m ≠ 0 := by
    obtain ⟨m, hm⟩ := support_nonempty.mpr (hne i)
    exact ⟨m, hs i hm, mem_support_iff.mp hm⟩
  obtain ⟨a, ⟨m, hm, ha⟩, proj⟩ := projection (c := fun i m => (P i).coeff m) hp hc
  refine ⟨∑ m ∈ S, monomial m (a m), ?_, ?_, ?_⟩
  · intro h
    exact ha (by
      simpa [coeff_sum, coeff_monomial, hm] using congrArg (fun x : MvPolynomial α ℚ => x.coeff m) h)
  · exact IsHomogeneous.sum _ _ _ fun e he => isHomogeneous_monomial _ ((hS e).mp he)
  intro K _ _ _ x hx
  let y (e : α →₀ ℕ) := ∏ j ∈ e.support, x j ^ e j
  have hy : ∑ e ∈ S, a e • (y e).val ≠ 0 := by
    simpa only [map_sum, aeval_monomial, Finsupp.prod, y, RingOfIntegers.coe_eq_algebraMap,
      map_prod, map_pow, Algebra.smul_def] using hx
  obtain ⟨b, hb⟩ := trace_dot hy
  filter_upwards [proj _ hb] with i hi red
  obtain ⟨σ, hσ⟩ := reduce_dot red hi
  refine ⟨σ, ?_⟩
  rw [eval_eq, Finset.sum_subset (hs i)]
  · simpa only [Function.comp_apply, y, map_prod, map_pow] using hσ
  · intro e _ he
    rw [notMem_support_iff.mp he, zero_mul]

end

section
open OAI.NumberTheory.Transcendence (qbar)

private abbrev Stage := FiniteGaloisIntermediateField ℚ qbar

local instance (K : Stage) : NumberField K := NumberField.of_module_finite ℚ K

private lemma eventually_embed (L : Type) [Field L] [NumberField L] :
    ∀ᶠ K : Stage in atTop, Nonempty (L →ₐ[ℚ] K) := by
  let K₀ : Stage :=
    { toIntermediateField := IntermediateField.normalClosure ℚ L qbar
      finiteDimensional := normalClosure.is_finiteDimensional _ _ _
      isGalois := IsGalois.normalClosure _ _ _ }
  let f : L →ₐ[ℚ] K₀ :=
    (normalClosure.algHomEquiv ℚ L qbar).symm IsAlgClosed.lift
  exact (eventually_ge_atTop K₀).mono fun K h =>
    ⟨(IntermediateField.inclusion
      (show K₀.toIntermediateField ≤ K.toIntermediateField from h)).comp f⟩

private lemma common [Finite ι] (L : ι → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      ∀ i, Nonempty (L i →ₐ[ℚ] K) := by
  obtain ⟨K, h⟩ := (eventually_all.mpr (fun i => eventually_embed (L i))).exists
  exact ⟨K, inferInstance, inferInstance, K.isGalois, h⟩

private lemma supply (s p₀ : ℕ) :
    ∃ (ι : Type) (u : Ultrafilter ι) (p : ι → ℕ) (_ : ∀ i, Fact (p i).Prime),
      Tendsto p u atTop ∧ (∀ i, p₀ ≤ p i) ∧
      ∀ (K : Type) [Field K] [NumberField K],
        ∀ᶠ i in u, Nonempty (𝓞 K →+* W (p i) s (ZMod (p i))) := by
  let u := Ultrafilter.of (atTop : Filter (Stage × ℕ))
  have hu : (u : Filter (Stage × ℕ)) ≤ atTop := Ultrafilter.of_le _
  have h (i : Stage × ℕ) : ∃ p : ℕ, ∃ _ : Fact p.Prime,
      max p₀ i.2 ≤ p ∧ Nonempty (𝓞 i.1 →+* W p s (ZMod p)) := by
    obtain ⟨p, ⟨hp, h⟩, hle⟩ :=
      ((OAI.NumberTheory.ABC.Witt.frequently_witt (𝓞 i.1) s).and_eventually
        (eventually_ge_atTop (max p₀ i.2))).exists
    exact ⟨p, hp, hle, h⟩
  choose p hp hle hred using h
  refine ⟨_, u, p, hp, tendsto_atTop.mpr fun b => ?_,
    fun i => (le_max_left ..).trans (hle i), ?_⟩
  · exact ((eventually_ge_atTop ((⊥ : Stage), b)).filter_mono hu).mono
      fun i hi => hi.2.trans ((le_max_right ..).trans (hle i))
  intro K _ _
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (eventually_embed K)
  filter_upwards [(eventually_ge_atTop (K₀, 0)).filter_mono hu] with i hi
  obtain ⟨f⟩ := hK₀ i.1 hi.1
  obtain ⟨red⟩ := hred i
  exact ⟨red.comp (RingOfIntegers.mapRingHom f.toRingHom)⟩

end

variable (good : (p : ℕ) → [Fact p.Prime] → MvPolynomial α (ZMod p) → Prop)

def Works (s : ℕ) [NeZero s] (Q : MvPolynomial α ℚ) : Prop :=
  ∀ (J : Type) [Finite J] (L : J → Type) [∀ j, Field (L j)] [∀ j, NumberField (L j)]
    (x : (j : J) → α → 𝓞 (L j)),
    (∀ j, aeval (fun a => (x j a).val) Q ≠ 0) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : (j : J) → L j →+* K),
      ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
        ∃ P, good p P ∧
          ∀ j, eval (W.base ∘ red ∘ RingOfIntegers.mapRingHom (f j) ∘ x j) P ≠ 0

theorem descend [Finite α] (d s : ℕ) [NeZero s]
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
       ∃ P : MvPolynomial α (ZMod p), P ≠ 0 ∧ P.IsHomogeneous d ∧ good p P) :
    ∃ Q : MvPolynomial α ℚ, Q ≠ 0 ∧ Q.IsHomogeneous d ∧ Works good s Q := by
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp h
  obtain ⟨I, u, p, hp, ht, hle, hred⟩ := supply s p₀
  choose P hne hd hg using fun i => @hp₀ _ (hle i) (hp i)
  obtain ⟨Q, hQ, hQd, hspec⟩ := equation ht hne hd
  refine ⟨Q, hQ, hQd, ?_⟩
  intro J _ L _ _ x hx
  obtain ⟨K, _, _, _, hem⟩ := common L
  let f (j : J) := (hem j).some
  let y (j : J) := RingOfIntegers.mapRingHom (f j).toRingHom ∘ x j
  have hy (j : J) : aeval (fun a => (y j a).val) Q ≠ 0 := by
    change aeval (fun a => f j (x j a).val) Q ≠ 0
    rw [← comp_aeval_apply]
    exact (map_ne_zero (f j)).mpr (hx j)
  have main : ∃ᶠ n : ℕ in atTop, ∃ σ : J → Gal(K/ℚ),
      ∃ (_ : Fact n.Prime) (red : 𝓞 K →+* W n s (ZMod n)), ∃ P,
        good n P ∧ ∀ j, eval
          (W.base ∘ red ∘ RingOfIntegers.mapRingHom (σ j).toRingHom ∘ y j) P ≠ 0 := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [hred K, eventually_all.mpr fun j => hspec K (y j) (hy j)] with i hr hi
    obtain ⟨red⟩ := hr
    choose σ hσ using fun j => hi j (W.base.comp red)
    exact ⟨σ, hp i, red, P i, hg i, hσ⟩
  obtain ⟨σ, hσ⟩ := frequently_exists.mp main
  exact ⟨K, inferInstance, inferInstance,
    fun j => (σ j).toRingHom.comp (f j).toRingHom, hσ⟩

end Descent
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module Filter OAI.NumberTheory.Transcendence.Arith

structure IsEval {ι K : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
    (u : Ultrafilter ι) (eval : K → ∀ i, F i) : Prop where
  zero : ∀ᶠ i in u, eval 0 i = 0
  one : ∀ᶠ i in u, eval 1 i = 1
  add (x y : K) : ∀ᶠ i in u, eval (x + y) i = eval x i + eval y i
  mul (x y : K) : ∀ᶠ i in u, eval (x * y) i = eval x i * eval y i

def step {K : Type} [Field K] [NumberField K] : Place K → ℝ
  | .fin v => Real.log (v.resPrime.val : ℝ) / v.e
  | .inf _ => 0

open scoped Classical in
def penalty {K : Type} [Field K] [NumberField K] {I : Type}
    (v : Place K) (f : I → K) : ℝ :=
  if ∀ i, v.abv (f i) = 1 then 0 else step v

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Filter Function Module

variable {K : Type} [Field K] [NumberField K]

section

lemma step_fin (v : FinPlace K) :
    step v.place = Real.log (v.resPrime.val : ℝ) / v.e := rfl

lemma step_eq_log (v : FinPlace K) :
    step v.place = Real.log v.step := by
  rw [step_fin, ← v.step_pow_e, Real.log_pow]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast v.e_pos.ne')

lemma weight_mul_step (v : FinPlace K) :
    v.place.weight * step v.place =
      Real.log (v.asIdeal.absNorm : ℝ) / finrank ℚ K := by
  rw [Place.weight, step_eq_log, ← v.step_pow_deg, Real.log_pow]
  exact div_mul_eq_mul_div _ _ _

lemma step_fin_pos (v : FinPlace K) : 0 < step v.place := by
  rw [step_eq_log]
  exact Real.log_pos v.one_lt_step

lemma step_nonneg : ∀ v : Place K, 0 ≤ step v
  | .fin v => (step_fin_pos v).le
  | .inf _ => le_rfl

section Penalty

variable {I A : Type}

lemma penalty_nonneg (v : Place K) (f : I → K) : 0 ≤ penalty v f := by
  unfold penalty
  split
  · exact le_rfl
  · exact step_nonneg v

lemma penalty_le (v : Place K) (f : I → K) : penalty v f ≤ step v := by
  unfold penalty
  split
  · exact step_nonneg v
  · exact le_rfl

lemma penalty_of_unit {v : Place K} {f : I → K} (h : ∀ i, v.abv (f i) = 1) :
    penalty v f = 0 := ite_eq_left h

lemma penalty_of_nonunit {v : Place K} {f : I → K} (h : ¬ ∀ i, v.abv (f i) = 1) :
    penalty v f = step v := ite_eq_right h

lemma finiteSupport_penalty [Finite I] [Finite A] {f : A → I → K}
    (hf : ∀ a i, f a i ≠ 0) (sel : Place K → A) :
    HasFiniteSupport (fun v => penalty v (f (sel v))) := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ a i, v.abv (f a i) = 1 :=
    eventually_all.2 fun a => eventually_all.2 fun i => Place.eventually_one (hf a i)
  exact eventually_cofinite.mp (h.mono fun v hv => penalty_of_unit (hv (sel v)))

lemma finiteSupport_log [Finite A] (f : A → K) (sel : Place K → A) :
    HasFiniteSupport (fun v : Place K => Real.log (v.abv (f (sel v)))) := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ a, Real.log (v.abv (f a)) = 0 :=
    eventually_all.2 fun a => Place.eventually_log (f a)
  exact eventually_cofinite.mp (h.mono fun v hv => hv (sel v))

end Penalty

def ram : Place K → ℝ
  | .inf _ => 0
  | .fin v => (v.e - 1 : ℕ) * step v.place

lemma ram_nonneg : ∀ v : Place K, 0 ≤ ram v
  | .inf _ => le_rfl
  | .fin v => mul_nonneg (Nat.cast_nonneg _) (step_nonneg v.place)

lemma ram_add_step (v : FinPlace K) :
    ram v.place + step v.place = Real.log (v.resPrime.val : ℝ) := by
  change (v.e - 1 : ℕ) * step v.place + _ = _
  rw [← add_one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel v.e_pos, step_eq_log,
    ← Real.log_pow, v.step_pow_e]

end 

section Different

open NumberField FractionalIdeal

private lemma diff_ne : ((differentIdeal ℤ (𝓞 K)) : FracIdeal K) ≠ 0 :=
  coeIdeal_ne_zero.2 differentIdeal_ne_bot

private lemma diff_le (v : FinPlace K) : (differentIdeal ℤ (𝓞 K)) ≤ v.asIdeal ^ (v.e - 1) := by
  have hp := Ideal.under_ne_bot ℤ v.ne_bot
  apply Ideal.dvd_iff_le.1
  apply pow_sub_one_dvd_differentIdeal ℤ _ _ hp
  rw [Ideal.dvd_iff_le, FinPlace.e, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hp]
  exact Ideal.le_pow_ramificationIdx'

private lemma ram_le (v : FinPlace K) : ram v.place ≤ -Real.log (v.radius (differentIdeal ℤ (𝓞 K))) := by
  have hd := Real.log_le_log (v.radius_pos diff_ne)
    (v.radius_mono ((coeIdeal_le_coeIdeal K).mpr (diff_le v)))
  have hn : (v.asIdeal : FracIdeal K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  rw [coeIdeal_pow, map_pow, Real.log_pow, v.radius_eq hn, count_self, zpow_neg, zpow_one,
    Real.log_inv, mul_neg, ← step_eq_log] at hd
  exact (neg_neg _).symm.le.trans (neg_le_neg hd)

private lemma ram_zero_cofinite :
    ∀ᶠ v : FinPlace K in cofinite, ram v.place = 0 := by
  filter_upwards [FinPlace.eventually_radius (diff_ne (K := K))] with v hv
  exact le_antisymm (by simpa only [hv, Real.log_one, neg_zero] using ram_le v)
    (ram_nonneg _)

lemma finiteSupport_ram : HasFiniteSupport (ram (K := K)) :=
  eventually_cofinite.mp (Place.eventually_iff_fin.mpr ram_zero_cofinite)

lemma ram_sum_le :
    ∑ᶠ v : Place K, v.weight * ram v ≤ Real.log |discr K| / finrank ℚ K := by
  have hf : HasFiniteSupport (fun v : Place K => v.weight * ram v) :=
    finiteSupport_ram.mul_right _
  rw [Place.finsum_split hf, Finset.sum_eq_zero (fun _ _ => mul_zero _), zero_add]
  have hd := FinPlace.log_absNorm (diff_ne (K := K))
  rw [coeIdeal_absNorm, absNorm_differentIdeal K, Rat.cast_natCast, Nat.cast_natAbs,
    Int.cast_abs] at hd
  rw [hd, div_eq_mul_inv, finsum_mul]
  apply finsum_le_finsum
  · exact eventually_cofinite.mp <| ram_zero_cofinite.mono fun v hv => mul_eq_zero_of_right _ hv
  · apply eventually_cofinite.mp
    filter_upwards [FinPlace.eventually_radius (diff_ne (K := K))] with v hv
    simp only [hv, Real.log_one, mul_zero, neg_zero, zero_mul]
  · intro v
    refine (mul_le_mul_of_nonneg_left (ram_le v) v.place.weight_pos.le).trans_eq ?_
    rw [Place.weight, div_mul_eq_mul_div, mul_neg, div_eq_mul_inv]
    rfl

end Different

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OpenAI math · OAI.NumberTheory.ABC.PlaceExtension
section
section

namespace OAI.NumberTheory.ABC

open Real
open OAI.NumberTheory.Transcendence.Arith Gauge

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

lemma step_le_abv (v : FinPlace K) {x : K} (h : 1 < v.abv x) : v.step ≤ v.abv x :=
  le_of_not_gt fun h' => h.not_ge ((v.abv_lt_step_iff x).mp h')

lemma step_le_step_comap (g : K →+* L) (w : FinPlace L) :
    w.step ≤ (w.comap g).step := by
  obtain ⟨x, hx⟩ := (w.comap g).exists_abv_eq_step_zpow 1
  rw [zpow_one, FinPlace.abv_comap] at hx
  exact (step_le_abv w (hx.symm ▸ FinPlace.one_lt_step (w.comap g))).trans_eq hx

lemma hasMean_comap (g : K →+* L) {f : Place K → ℝ} {m} (hf : HasMean f m) :
    HasMean (fun w => f (Place.comap g w)) m :=
  ⟨Place.hasFiniteSupport_comap g hf.light,
    (Place.weighted_comap g hf.light).trans hf.eq⟩

end OAI.NumberTheory.ABC
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.RamificationMean
section
section
noncomputable section

open OAI.NumberTheory.Transcendence.Arith NumberField OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace OAI.NumberTheory.Vojta.Unbounded

section
variable (F : Type) [Field F] [NumberField F]

lemma logRD_nonneg : 0 ≤ normalizedLogDiscriminant F :=
  div_nonneg (Real.log_nonneg
    (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))) (by positivity)

lemma one_le_cost {u : ℝ} (hu : 0 ≤ u) : 1 ≤ cost u F :=
  one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).succ_le) hu)
    (le_add_of_nonneg_right (logRD_nonneg F))

lemma cost_pos (u : ℝ) : 0 < cost u F := by
  have h : 0 < Module.finrank ℚ F := Module.finrank_pos
  have := logRD_nonneg F
  unfold cost
  positivity

variable {E : Type} [Field E] [NumberField E]

lemma step_comap_fin (i : F →+* E) (w : FinPlace E) :
    step (w.place.comap i) = (w.relE i : ℝ) * step w.place := by
  rw [Place.comap_fin, step_eq_log, step_eq_log, ← Real.log_pow, FinPlace.step_pow_relE rfl]

lemma step_comap_ge (i : F →+* E) (w : Place E) : step w ≤ step (w.comap i) := by
  cases w with
  | inf _ => exact le_rfl
  | fin w =>
    rw [Place.comap_fin, step_eq_log, step_eq_log]
    exact Real.log_le_log w.step_pos (OAI.NumberTheory.ABC.step_le_step_comap i w)

variable [Algebra F E]

omit [NumberField F] [NumberField E] in
lemma relE_eq_ramificationIdx (w : FinPlace E) :
    w.relE (algebraMap F E) = w.asIdeal.ramificationIdx (𝓞 F) := rfl

def localCharge (w : Place E) : ℝ := step (w.comap (algebraMap F E)) - step w

lemma localCharge_fin (w : FinPlace E) :
    localCharge F w.place = ((w.relE (algebraMap F E) : ℝ) - 1) * step w.place := by
  rw [localCharge, step_comap_fin, sub_mul, one_mul]

lemma localCharge_nonneg (w : Place E) : 0 ≤ localCharge F w :=
  sub_nonneg.mpr (step_comap_ge F _ w)

lemma localCharge_inf (v : InfinitePlace E) :
    localCharge F (Place.inf v) = 0 := sub_self 0

variable (E)

lemma finiteSupport_localCharge : Function.HasFiniteSupport (localCharge F (E := E)) := by
  apply Filter.eventually_cofinite.mp
  rw [Place.eventually_iff_fin]
  filter_upwards [FinPlace.eventually_relE (algebraMap F E)] with w hw
  rw [localCharge_fin, hw, Nat.cast_one, sub_self, zero_mul]

lemma finiteSupport_charge :
    Function.HasFiniteSupport fun w : FinPlace E =>
      ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm := by
  apply Filter.eventually_cofinite.mp
  filter_upwards [FinPlace.eventually_relE (algebraMap F E)] with w hw
  rw [← relE_eq_ramificationIdx, hw, Nat.cast_one, sub_self, zero_mul]

lemma charge_eq_mean : charge F E = Gauge.mean (localCharge F (E := E)) := by
  have h : Function.HasFiniteSupport fun v : Place E => v.weight * localCharge F v :=
    (finiteSupport_localCharge F E).mul_right _
  rw [Gauge.mean_place, Place.finsum_split h, Finset.sum_eq_zero (by simp [localCharge_inf]),
    zero_add, charge, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun w => ?_
  rw [localCharge_fin, mul_left_comm (Place.weight _), weight_mul_step,
    relE_eq_ramificationIdx, div_eq_mul_inv, ← mul_assoc]

lemma hasMean_localCharge : Gauge.HasMean (localCharge F (E := E)) (charge F E) :=
  ⟨finiteSupport_localCharge F E, (charge_eq_mean F E).symm⟩

lemma charge_nonneg : 0 ≤ charge F E := by
  rw [charge_eq_mean]
  exact Gauge.mean_nonneg (finiteSupport_localCharge F E) (localCharge_nonneg F)

lemma charge_self : charge F F = 0 := by
  have h : localCharge F = fun _ : Place F => 0 := by
    funext v
    rw [localCharge, Algebra.algebraMap_self, Place.comap_id, sub_self]
  rw [charge_eq_mean, h, Gauge.mean_zero]

end

section

variable (F : Type) [Field F] [NumberField F]
variable (M : Type) [Field M] [NumberField M]
variable (E : Type) [Field E] [NumberField E]
variable [Algebra F M] [Algebra F E] [Algebra M E]
variable [IsScalarTower F M E]

lemma localCharge_tower (w : Place E) :
    localCharge F w = localCharge F (w.comap (algebraMap M E)) + localCharge M w := by
  rw [localCharge, localCharge, localCharge, IsScalarTower.algebraMap_eq F M E,
    Place.comap_comp, sub_add_sub_cancel]

lemma charge_tower :
    charge F E = charge F M + charge M E := by
  rw [charge_eq_mean,
    ← ((OAI.NumberTheory.ABC.hasMean_comap (algebraMap M E) (hasMean_localCharge F M)).add
      (hasMean_localCharge M E)).eq]
  exact congrArg Gauge.mean (funext (localCharge_tower F M E))

lemma add_charge_le {f : Place M → ℝ} {g : Place E → ℝ} {x y : ℝ}
    (hf : Gauge.HasMean f x) (hg : Gauge.HasMean g y)
    (h : ∀ w, f (w.comap (algebraMap M E)) ≤ g w + localCharge M w) :
    x + charge F M ≤ y + charge F E := by
  rw [charge_tower F M E, add_comm (charge F M), ← add_assoc]
  exact add_le_add_left
    ((OAI.NumberTheory.ABC.hasMean_comap (algebraMap M E) hf).le (hg.add (hasMean_localCharge M E)) h) _

end

end OAI.NumberTheory.Vojta.Unbounded
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
section
section
noncomputable section
open OAI.NumberTheory.Vojta.Geometry Filter Module OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Unbounded

def NegligibleFieldCost {ι : Type} (u : Ultrafilter ι) (H : ι → ℝ) (F : ι → Type)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] : Prop :=
  ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
    ∀ C : ℝ → ℝ, ∀ᶠ i in u, C (r i) * cost (r i) (F i) ≤ H i

end OAI.NumberTheory.Vojta.Unbounded
end
end
end
