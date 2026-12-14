import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMod

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Torsion.ZHat
section

/-!
# Profinite integers

We use the product of the p-adic integers, with its product topology.
Here we develop its reduction maps and their inverse-limit property.
Also records our name `QZ` for rational numbers mod 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

instance zhatFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- Profinite integers -/
abbrev ZHat := ∀ p : Nat.Primes, ℤ_[p.val]

/-- Rational numbers modulo one (subspace topology) -/
abbrev QZ := AddCircle (1 : ℚ)

namespace ZHat
open Function Topology Filter

/-- Coordinate projection. -/
def proj (p : Nat.Primes) : ZHat →+* ℤ_[p.val] :=
  Pi.evalRingHom _ _

@[simp] lemma proj_apply (p : Nat.Primes) (x : ZHat) : proj p x = x p := rfl

lemma continuous_proj (p : Nat.Primes) : Continuous (proj p) :=
  continuous_apply p

lemma surjective_proj (p : Nat.Primes) : Surjective (proj p) := by
  classical
  exact fun x => ⟨Pi.single p x, by simp⟩

lemma dvd_iff {x y : ZHat} : x ∣ y ↔ ∀ p, x p ∣ y p := by
  refine ⟨fun h p => map_dvd (proj p) h, fun h => ?_⟩
  choose z hz using h
  exact ⟨z, funext hz⟩

lemma prime_pow_dvd (p : Nat.Primes) (k : ℕ) {x : ZHat} :
    (p.val : ZHat) ^ k ∣ x ↔ (p.val : ℤ_[p.val]) ^ k ∣ x p := by
  simp only [dvd_iff, Pi.pow_apply, Pi.natCast_apply]
  refine ⟨fun h => h p, fun h q => ?_⟩
  rcases eq_or_ne q p with (rfl | hp)
  · exact h
  · have hunit : IsUnit (p.val : ℤ_[q.val]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.coprime_primes q.2 p.2]
      exact fun e => hp (Subtype.ext e)
    exact (hunit.pow k).dvd

instance : CharZero ZHat := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  constructor
  intro m n h
  simpa using congrArg (proj p) h

lemma exists_mod (m : ℕ) (h : m ≠ 0) :
    ∃ f : ZHat →+* ZMod m, ∀ x, f x = 0 → (m : ZHat) ∣ x := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    let q : Nat.Primes := ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    change ∃ f : ZHat →+* ZMod (q.val ^ k), _
    refine ⟨(PadicInt.toZModPow k).comp (proj q), fun x hx => ?_⟩
    rw [Nat.cast_pow, prime_pow_dvd q]
    rwa [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  | coprime a b ha hb hc ia ib =>
    obtain ⟨f, hf⟩ := ia (by omega)
    obtain ⟨g, hg⟩ := ib (by omega)
    let e := (ZMod.chineseRemainder hc).symm
    refine ⟨e.toRingHom.comp (f.prod g), fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (e.map_eq_zero_iff.mp hx)
    have hab : IsCoprime (a : ZHat) (b : ZHat) := by
      simpa using hc.isCoprime.map (Int.castRingHom ZHat)
    rw [Nat.cast_mul]
    exact hab.mul_dvd (hf x h₁) (hg x h₂)

/-- Reduction modulo `m` -/
def mod (m : ℕ) [NeZero m] : ZHat →+* ZMod m :=
  (exists_mod m (NeZero.ne _)).choose

section Mod
variable (m : ℕ) [NeZero m]

lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp

lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]

lemma dvd_sub_mod_val (x : ZHat) : (m : ZHat) ∣ x - (mod m x).val := by
  rw [← mod_eq]
  simp

lemma ker_mod : RingHom.ker (mod m) = Ideal.span {(m : ZHat)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, mod_eq_zero]

lemma surjective_mod : Surjective (mod m) :=
  ZMod.ringHom_surjective _

lemma eq_mod (f : ZHat →+* ZMod m) : f = mod m := by
  ext x
  simpa [sub_eq_zero] using map_dvd f (dvd_sub_mod_val m x)

lemma continuous_mod : Continuous (mod m) := by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s, {x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y, rfl⟩ := surjective_mod m i
  let f (z : ZHat) := (m : ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq, mod_eq, dvd_def, sub_eq_iff_eq_add, Set.mem_range, f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod

lemma cast_mod {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : ZHat) :
    (mod n x).cast = mod m x := by
  exact DFunLike.congr_fun (eq_mod _ ((ZMod.castHom h (ZMod m)).comp (mod n))) _

lemma mod_eq_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) {x y : ZHat}
    (e : mod n x = mod n y) : mod m x = mod m y := by
  rw [← cast_mod h x, ← cast_mod h y, e]

lemma mod_prime_pow (p : Nat.Primes) (k : ℕ) (x : ZHat) :
    mod (p.val ^ k) x = PadicInt.toZModPow k (x p) :=
  DFunLike.congr_fun (eq_mod _ ((PadicInt.toZModPow k).comp (proj p))).symm _

lemma mod_prime (p : Nat.Primes) (x : ZHat) :
    mod p.val x = PadicInt.toZMod (x p) :=
  DFunLike.congr_fun (eq_mod _ (PadicInt.toZMod.comp (proj p))).symm _

lemma eq_of_mod {x y : ZHat} (h : ∀ m : ℕ, [NeZero m] → mod m x = mod m y) :
    x = y := by
  funext p
  refine PadicInt.ext_of_toZModPow.mp (fun k => ?_)
  rw [← mod_prime_pow, ← mod_prime_pow, h]

/-- Directed compactness helper indexed by positive integers. -/
lemma exists_all_pnat {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : ℕ+ → Set X) (hc : ∀ m, IsClosed (s m)) (hne : ∀ m, (s m).Nonempty)
    (hd : ∀ (m n : ℕ+), m.val ∣ n.val → s n ⊆ s m) :
    ∃ x, ∀ m, x ∈ s m := by
  simp only [← Set.mem_iInter]
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s ?_ hne
    (fun m => (hc m).isCompact) hc
  intro m n
  exact ⟨m*n, hd _ _ (dvd_mul_right m.val n.val), hd _ _ (dvd_mul_left n.val m.val)⟩

lemma exists_of_compatible (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) :
    ∃ x, ∀ m : ℕ+, mod m x = f m := by
  apply exists_all_pnat (fun m => {x | mod m x = f m}) (fun m =>
    isClosed_eq (continuous_mod _) continuous_const) (fun m => surjective_mod _ _)
  intro m n d x hx
  change mod m x = f m
  rw [← cast_mod d, show mod n x = f n from hx, h _ _ d]

/-- Inverse limit constructor. -/
def lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) : ZHat :=
  (exists_of_compatible f h).choose

@[simp] 
lemma mod_lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m)
    (m : ℕ+) : mod m (lift f h) = f m :=
  (exists_of_compatible f h).choose_spec m

lemma hasBasis_mod (x : ZHat) :
    (𝓝 x).HasBasis (fun _ : ℕ+ => True) (fun m => {y | mod m y = mod m x}) := by
  constructor
  intro s
  simp only [true_and]
  constructor
  · intro hs
    obtain ⟨u, hus, hu, hx⟩ := mem_nhds_iff.mp hs
    by_contra! h
    let t (m : ℕ+) := {y | mod m y = mod m x} ∩ uᶜ
    have hc m : IsClosed (t m) :=
      (isClosed_eq (continuous_mod _) continuous_const).inter hu.isClosed_compl
    have hn m : (t m).Nonempty := by
      obtain ⟨y, h₁, h₂⟩ := Set.not_subset.mp (h m)
      exact ⟨y, h₁, fun hy => h₂ (hus hy)⟩
    obtain ⟨y, hy⟩ := exists_all_pnat t hc hn
      (fun _ _ d _ hz => ⟨mod_eq_of_dvd d hz.1, hz.2⟩)
    have he : y = x := eq_of_mod (fun m _ => (hy ⟨m, NeZero.pos _⟩).1)
    subst y
    exact (hy 1).2 hx
  · rintro ⟨m, hm⟩
    exact mem_of_superset ((continuous_mod (m:ℕ)).continuousAt
      (show {mod m x} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)) hm

lemma tendsto_iff {X : Type*} {l : Filter X} {f : X → ZHat} {x : ZHat} :
    Tendsto f l (𝓝 x) ↔ ∀ m : ℕ+, ∀ᶠ i in l, mod m (f i) = mod m x := by
  simp only [(hasBasis_mod x).tendsto_right_iff, true_implies, Set.mem_ofPred_eq]

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ZHat} :
    Continuous f ↔ ∀ m : ℕ+, Continuous (mod m ∘ f) := by
  refine ⟨fun h m => (continuous_mod _).comp h, fun h => ?_⟩
  exact continuous_iff_continuousAt.mpr (fun x => tendsto_iff.mpr (fun m =>
    (h m).continuousAt (show {mod m (f x)} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)))

lemma denseRange_natCast : DenseRange (Nat.cast : ℕ → ZHat) := by
  intro x
  refine mem_closure_iff_nhds.mpr (fun t ht => ?_)
  obtain ⟨m, _, hm⟩ := (hasBasis_mod x).mem_iff.mp ht
  exact ⟨(mod m x).val, hm (by simp), (mod m x).val, rfl⟩

lemma denseRange_intCast : DenseRange (Int.cast : ℤ → ZHat) := by
  intro x
  refine closure_mono ?_ (denseRange_natCast x)
  rintro _ ⟨n, rfl⟩
  exact ⟨(n:ℤ), by simp⟩

end ZHat
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.PadicSpread
section

/-!
# Spreading out to the p-adic integers

Some facts about integrality outside a finite set of primes, and specialization:
a finitely generated ring of characteristic zero admits maps into the p-adic integers
for sufficiently large primes admitting a given number field in ℚ_[p].

Used e.g. to get asymptotic Zariski density criteria from uniform index hypotheses.
-/

section

namespace OAI.NumberTheory.Transcendence

open Filter

universe u v

theorem primes_tendsto : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Subtype.val_injective.tendsto_cofinite

theorem primes_eventually_coprime {n : ℕ} (h : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, Nat.Coprime p.val n := by
  filter_upwards [primes_tendsto.eventually (eventually_gt_atTop n)] with p hp
  exact p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) hp)

theorem primes_eventually_isCoprime {z : ℤ} (h : z ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, IsCoprime z (p.val : ℤ) := by
  filter_upwards [primes_eventually_coprime (Int.natAbs_ne_zero.mpr h)] with p hp
  simpa [Int.isCoprime_iff_nat_coprime] using hp.symm

theorem norm_le_one_of_integral {F : Type*} [NormedField F] [IsUltrametricDist F]
    [a : Algebra ℤ F] {x : F} (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 := by
  cases Subsingleton.elim a (Ring.toIntAlgebra F)
  exact (Valuation.integer.integers NormedField.valuation).isIntegral_iff_v_le_one.mp hx.tower_top

section
variable {K : Type v} [Field K] [Algebra ℚ K] {x : K}

theorem primes_eventually_norm_le_one (hx : IsAlgebraic ℚ x) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (F : Type u) [NormedField F] [NormedAlgebra ℚ_[p.val] F] [IsUltrametricDist F],
      ∀ σ : K →+* F, ‖σ x‖ ≤ 1 := by
  obtain ⟨z, hz, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr hx).exists_integral_multiple
  filter_upwards [primes_eventually_isCoprime hz] with p hp F _ _ _ σ
  have h : ‖σ (z • x)‖ ≤ 1 := norm_le_one_of_integral (hi.map σ.toIntAlgHom)
  rwa [map_zsmul, zsmul_eq_mul, norm_mul, ← map_intCast (algebraMap ℚ_[p.val] F),
    norm_algebraMap, Padic.norm_intCast_eq_one_iff.mpr hp, norm_one, mul_one, one_mul] at h

theorem primes_eventually_norm_eq_one (hx : IsAlgebraic ℚ x) (hne : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (F : Type u) [NormedField F] [NormedAlgebra ℚ_[p.val] F] [IsUltrametricDist F],
      ∀ σ : K →+* F, ‖σ x‖ = 1 := by
  filter_upwards [primes_eventually_norm_le_one.{u} hx,
    primes_eventually_norm_le_one.{u} hx.inv] with p hp hp' F _ _ _ σ
  specialize hp' F σ
  rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero σ).mpr hne))] at hp'
  exact le_antisymm (hp F σ) hp'

theorem primes_eventually_padic_le_one (hx : IsAlgebraic ℚ x) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ σ : K →+* ℚ_[p.val], ‖σ x‖ ≤ 1 :=
  (primes_eventually_norm_le_one hx).mono fun _ hp => hp _

end

section

variable (R : Type*) [CommRing R] [a : Algebra ℤ R] [Algebra.FiniteType ℤ R]

theorem exists_numberField_specialization [CharZero R] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Nonempty (R →+* K) := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  let A := TensorProduct ℤ ℚ R
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have hi : Function.Injective (Algebra.TensorProduct.includeLeft : ℚ →ₐ[ℤ] A) :=
    Algebra.TensorProduct.includeLeft_injective Int.cast_injective
  have : Nontrivial A := hi.nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have : Module.Finite ℚ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ m)
  have : NumberField (A ⧸ m) := NumberField.of_module_finite ℚ (A ⧸ m)
  let f : A ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨f.fieldRange, NumberField.of_ringEquiv _ _ f.equivFieldRange.toRingEquiv, ⟨?_⟩⟩
  exact f.equivFieldRange.toAlgHom.toRingHom.comp
    ((Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom)

variable {R} {K : Type*} [Field K] [NumberField K]

theorem primes_eventually_maps_integral (f : R →+* K) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ σ : K →+* ℚ_[p.val], ∀ x, ‖σ (f x)‖ ≤ 1 := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  have : ∀ᶠ p : Nat.Primes in cofinite, ∀ x ∈ s, ∀ σ : K →+* ℚ_[p.val], ‖σ (f x)‖ ≤ 1 :=
    (eventually_all_finset s).mpr fun x _ =>
      primes_eventually_padic_le_one (Algebra.IsAlgebraic.isAlgebraic (f x))
  filter_upwards [this] with p hp σ x
  let S : Subring R := (PadicInt.subring p.val).comap (σ.comp f)
  let S' : Subalgebra ℤ R := { S with algebraMap_mem' := intCast_mem S }
  have : Algebra.adjoin ℤ (s : Set R) ≤ S' := Algebra.adjoin_le (fun x hx => hp x hx σ)
  rw [hs] at this
  exact this (Algebra.mem_top (x := x))

variable (R) in
theorem exists_padic_specialization [CharZero R] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : Nat.Primes in cofinite, (K →+* ℚ_[p.val]) → Nonempty (R →+* ℤ_[p.val]) := by
  obtain ⟨K, hK, ⟨f⟩⟩ := exists_numberField_specialization R
  refine ⟨K, hK, ?_⟩
  filter_upwards [primes_eventually_maps_integral f] with p hp σ
  exact ⟨(σ.comp f).codRestrict (PadicInt.subring p.val) (hp σ)⟩

end

end OAI.NumberTheory.Transcendence

end
end
