import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1,
OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean
and dependencies identified below. See LICENSE and
https://www.apache.org/licenses/LICENSE-2.0.
Adapted the specialization and regulator arguments to version 4.36.0,
using the B14 independence proof ported by roadtoagi (495b54af).
-/

/- S-unit portion adapted from the B05 port by arcadiastra. -/
/- OAI/NumberTheory/Transcendence/Arith/SUnit.lean -/
section

/- # S-integers and S-units (inverting rational primes)

Given a set S of rational primes:

* `SIntegers K S` is the subalgebra of elements integral at all finite places not over S.
  It is also obtained by adjoining the inverses of primes in S to the ring of integers.
* `SUnits K S` is the subgroup of Kˣ of units in the S-integers.
  `PUnits K p` is the singleton-prime case. These form Mackey data:
  we give maps and norms.
* For any finite prime, some positive power is principal; a generator
  has absolute value 1 at other finite places and <1 there. -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField

section

variable (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)

def SIntegers : Subalgebra (𝓞 K) K := {
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1}, add_mem' hx hy v h := (v.isNonarchimedean _ _).trans (max_le (hx v h) (hy v h))
  mul_mem' hx hy v h := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (hx v h)).trans (hy v h)
  algebraMap_mem' x v _ := v.abv_le_one x }

variable {K S}

lemma mem_SIntegers {x : K} :
    x ∈ SIntegers K S ↔ ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1 :=
  Iff.rfl

lemma SIntegers_mono {T : Set Nat.Primes} (h : S ⊆ T) :
    SIntegers K S ≤ SIntegers K T :=
  fun _ hx v hv => hx v (fun he => hv (h he))

lemma mem_SIntegers_empty {x : K} :
    x ∈ SIntegers K ∅ ↔ IsIntegral ℤ x := by
  simp [mem_SIntegers, FinPlace.isIntegral_iff]

lemma mem_SIntegers_of_integral {x : K} (h : IsIntegral ℤ x) : x ∈ SIntegers K S :=
  SIntegers_mono (Set.empty_subset _) (mem_SIntegers_empty.mpr h)

/- The possible denominators. -/
def SDenoms (S : Set Nat.Primes) : Submonoid ℕ :=
  Submonoid.closure (Subtype.val '' S)

lemma prime_mem_SDenoms {p : Nat.Primes} (hp : p ∈ S) : p.val ∈ SDenoms S :=
  Submonoid.subset_closure ⟨_, hp, rfl⟩

lemma SDenoms_ne_zero {d : ℕ} (h : d ∈ SDenoms S) : d ≠ 0 := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨p, _, rfl⟩ := h; exact p.property.ne_zero
  | one => exact one_ne_zero
  | mul _ _ _ _ h₁ h₂ => exact mul_ne_zero h₁ h₂

lemma FinPlace.abv_nat_le_one' (v : FinPlace K) (d : ℕ) :
    v.abv d ≤ 1 := by
  simpa using v.abv_le_one d

lemma abv_SDenoms {v : FinPlace K} (hv : v.resPrime ∉ S) {d : ℕ} (h : d ∈ SDenoms S) :
    v.abv d = 1 := by
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨p, hp, rfl⟩ := h
    have ne : v.resPrime.val ≠ p.val := fun e => hv ((Subtype.ext e).symm ▸ hp)
    simpa using (v.abv_eq_one_iff p.val).mpr ((v.prime_mem_iff _ p.property).not.mpr ne)
  | one => simp
  | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, map_mul, h₁, h₂, one_mul]

private lemma exists_SDenominator (x : K) (hx : x ∈ SIntegers K S)
    (t : Finset (FinPlace K)) :
    ∃ d ∈ SDenoms S, ∀ v ∈ t, v.abv (d * x) ≤ 1 := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert v t _ ih =>
    obtain ⟨d, hd, hi⟩ := ih
    by_cases hle : v.abv (d * x) ≤ 1
    · exact ⟨d, hd, by simpa using And.intro hle hi⟩
    have hv : v.resPrime ∈ S := by
      by_contra h
      apply hle
      rw [map_mul, abv_SDenoms h hd, one_mul]
      exact hx v h
    have hpos := zero_lt_one.trans (not_le.mp hle)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hpos) v.abv_resPrime_lt_one
    refine ⟨_, mul_mem (pow_mem (prime_mem_SDenoms hv) n) hd, fun w hw => ?_⟩
    rw [Nat.cast_mul, mul_assoc, map_mul]
    rcases Finset.mem_insert.mp hw with he | he
    · rw [he, Nat.cast_pow, map_pow]
      exact ((lt_div_iff₀ hpos).mp hn).le
    · exact (mul_le_of_le_one_left (w.abv.nonneg _) (w.abv_nat_le_one' _)).trans (hi w he)

lemma mem_SIntegers_iff_exists {x : K} :
    x ∈ SIntegers K S ↔ ∃ d ∈ SDenoms S, IsIntegral ℤ (d * x) := by
  constructor
  · intro hx
    have hf : {v : FinPlace K | ¬v.abv x ≤ 1}.Finite :=
      Place.eventually_iff_fin.mp (Place.eventually_le_one x)
    obtain ⟨d, hd, hi⟩ := exists_SDenominator x hx hf.toFinset
    refine ⟨d, hd, (FinPlace.isIntegral_iff _).mpr fun v => ?_⟩
    by_cases h : v.abv x ≤ 1
    · rw [map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_nat_le_one' _)).trans h
    · exact hi _ (hf.mem_toFinset.mpr h)
  · rintro ⟨d, hd, hi⟩ v hv
    simpa only [map_mul, abv_SDenoms hv hd, one_mul] using (FinPlace.isIntegral_iff _).mp hi v

lemma SIntegers_eq_adjoin (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) :
    SIntegers K S = Algebra.adjoin (𝓞 K) ((fun p => (p.val : K)⁻¹) '' S) := by
  let A := Algebra.adjoin (𝓞 K) ((fun p => (p.val : K)⁻¹) '' S)
  apply le_antisymm
  · have hinv (d : ℕ) (hd : d ∈ SDenoms S) : (d : K)⁻¹ ∈ A := by
      induction hd using Submonoid.closure_induction with
      | mem _ h =>
        obtain ⟨p, hp, rfl⟩ := h
        exact Algebra.subset_adjoin ⟨p, hp, rfl⟩
      | one => simp
      | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, mul_inv]; exact mul_mem h₁ h₂
    intro x hx
    obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp hx
    rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (SDenoms_ne_zero hd)) x]
    exact mul_mem (hinv d hd) (A.algebraMap_mem ⟨_, hi⟩)
  · apply Algebra.adjoin_le
    rintro _ ⟨p, hp, rfl⟩ v hv
    rw [map_inv₀, abv_SDenoms hv (prime_mem_SDenoms hp), inv_one]

variable {L : Type*} [Field L] [NumberField L]

lemma map_mem_SIntegers (i : K →+* L) (x : K) :
    i x ∈ SIntegers L S ↔ x ∈ SIntegers K S := by
  rw [mem_SIntegers_iff_exists, mem_SIntegers_iff_exists]
  refine exists_congr (fun d => and_congr Iff.rfl ?_)
  rw [← map_natCast i, ← map_mul]
  exact isIntegral_algHom_iff i.toIntAlgHom i.injective

lemma norm_mem_SIntegers (K : Type*) [Field K] [NumberField K]
    [Algebra K L] {x : L} (h : x ∈ SIntegers L S) :
    Algebra.norm K x ∈ SIntegers K S := by
  obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp h
  refine mem_SIntegers_iff_exists.mpr ⟨_, pow_mem hd (Module.finrank K L), ?_⟩
  simpa only [map_mul, Algebra.norm_natCast, Nat.cast_pow] using Algebra.isIntegral_norm K hi

def SUnits (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) : Subgroup Kˣ where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1}
  one_mem' _ _ := map_one _
  mul_mem' hx hy v h := by rw [Units.val_mul, map_mul, hx v h, hy v h, one_mul]
  inv_mem' hx v h := by rw [Units.val_inv_eq_inv_val, map_inv₀, hx v h, inv_one]

lemma mem_SUnits {x : Kˣ} :
    x ∈ SUnits K S ↔ ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1 :=
  Iff.rfl

lemma SUnits_mono {T : Set Nat.Primes} (h : S ⊆ T) : SUnits K S ≤ SUnits K T :=
  fun _ hx v hv => hx v (fun he => hv (h he))

lemma mem_SUnits_iff {x : Kˣ} :
    x ∈ SUnits K S ↔ (x : K) ∈ SIntegers K S ∧ ((x⁻¹ : Kˣ) : K) ∈ SIntegers K S := by
  constructor
  · intro h
    have hi := (SUnits K S).inv_mem h
    exact ⟨fun v hv => (h v hv).le, fun v hv => (hi v hv).le⟩
  · rintro ⟨h,hi⟩ v hv
    refine le_antisymm (h v hv) ((inv_le_one₀ (v.abv.pos x.ne_zero)).mp ?_)
    simpa using hi v hv

lemma map_mem_SUnits (i : K →+* L) (x : Kˣ) :
    Units.map i.toMonoidHom x ∈ SUnits L S ↔ x ∈ SUnits K S := by
  rw [mem_SUnits_iff, mem_SUnits_iff]
  exact and_congr (map_mem_SIntegers i _) (map_mem_SIntegers i _)

lemma norm_mem_SUnits (K : Type*) [Field K] [NumberField K]
    [Algebra K L] {x : Lˣ} (h : x ∈ SUnits L S) :
    Units.map (Algebra.norm K) x ∈ SUnits K S :=
  mem_SUnits_iff.mpr ⟨norm_mem_SIntegers K (mem_SUnits_iff.mp h).1,
    norm_mem_SIntegers K (mem_SUnits_iff.mp h).2⟩

namespace SUnits

lemma subgroup_eq_units (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S = A.units :=
  Subgroup.ext fun _ => mem_SUnits_iff.trans (and_congr (h _) (h _))

def equivUnitsOf (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S ≃* Aˣ :=
  (MulEquiv.subgroupCongr (subgroup_eq_units A h)).trans A.unitsEquivUnitsType

def equivUnits : SUnits K S ≃* (SIntegers K S)ˣ :=
  equivUnitsOf (SIntegers K S).toSubmonoid (fun _ => Iff.rfl)

def emptyEquiv : SUnits K ∅ ≃* (𝓞 K)ˣ :=
  equivUnitsOf (integralClosure ℤ K).toSubmonoid (fun _ => mem_SIntegers_empty)

def map (i : K →+* L) : SUnits K S →* SUnits L S :=
  ((Units.map i.toMonoidHom).comp (SUnits K S).subtype).codRestrict _
    (fun x => (map_mem_SUnits i _).mpr x.property)

def norm (K : Type*) [Field K] [NumberField K] [Algebra K L] :
    SUnits L S →* SUnits K S :=
  ((Units.map (Algebra.norm K)).comp (SUnits L S).subtype).codRestrict _
    (fun x => norm_mem_SUnits K x.property)

end SUnits

section P

abbrev PUnits (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :=
  SUnits K {⟨p,hp.out⟩}

abbrev puncturedIntegers (K : Type*) [Field K] (p : ℕ) : Subalgebra (𝓞 K) K :=
  Algebra.adjoin (𝓞 K) {(p : K)⁻¹}

variable {p : ℕ} [hp : Fact p.Prime]

lemma mem_PUnits {x : Kˣ} :
    x ∈ PUnits K p ↔ ∀ v : FinPlace K, v.resPrime.val ≠ p → v.abv x = 1 := by
  exact mem_SUnits.trans (forall_congr' fun _ => imp_congr (not_congr Subtype.ext_iff) Iff.rfl)

lemma puncturedIntegers_eq (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :
    puncturedIntegers K p = SIntegers K {⟨p,hp.out⟩} := by
  rw [SIntegers_eq_adjoin]
  exact congrArg (Algebra.adjoin (𝓞 K))
    (show (fun q : Nat.Primes => (q.val : K)⁻¹) '' {⟨p, hp.out⟩} =
      {(p : K)⁻¹} from Set.image_singleton).symm

def PUnits.equivUnits : PUnits K p ≃* (puncturedIntegers K p)ˣ :=
  SUnits.equivUnitsOf (puncturedIntegers K p).toSubmonoid (by rw [puncturedIntegers_eq]; exact fun _ => Iff.rfl)

lemma mem_puncturedIntegers {x : K} :
    x ∈ puncturedIntegers K p ↔ ∃ n : ℕ, IsIntegral ℤ ((p : K)^n * x) := by
  rw [puncturedIntegers_eq, mem_SIntegers_iff_exists]
  erw [SDenoms, Set.image_singleton]
  simp [Submonoid.mem_closure_singleton]

lemma PUnits.rat {x : ℚˣ} (hx : x ∈ PUnits ℚ p) :
    ∃ z : ℤ, (x : ℚ) = (p : ℚ)^z ∨ (x : ℚ) = -(p : ℚ)^z := by
  have num (y : ℚ) (hy : y ∈ SIntegers ℚ {⟨p,hp.out⟩}) :
      ∃ (n : ℕ) (r : ℤ), (r : ℚ) = (p : ℚ)^n * y := by
    rw [← puncturedIntegers_eq, mem_puncturedIntegers] at hy
    obtain ⟨n, hi⟩ := hy
    exact ⟨n, (isIntegrallyClosed_iff ℚ).mp (by infer_instance) hi⟩
  obtain ⟨n,r,hr⟩ := num x (mem_SUnits_iff.mp hx).1
  obtain ⟨m,s,hs⟩ := num _ (mem_SUnits_iff.mp hx).2
  have he : r.natAbs ∣ p ^ (n+m) := by
    rw [← Int.natCast_dvd_natCast, Int.natAbs_dvd]
    use s
    apply_fun (fun t : ℤ => (t : ℚ))
    · push_cast
      rw [hr, hs, mul_mul_mul_comm, Units.mul_inv, mul_one, pow_add]
    · exact Int.cast_injective
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp he
  have pne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  use (k:ℤ) - n
  rw [zpow_sub₀ pne, zpow_natCast, zpow_natCast, ← neg_div, eq_div_iff (pow_ne_zero n pne),
    eq_div_iff (pow_ne_zero n pne), mul_comm, ← hr]
  exact_mod_cast Int.natAbs_eq_iff.mp hk

lemma PUnits.norm_rat {x : Kˣ} (hx : x ∈ PUnits K p) :
    ∃ z : ℤ, Algebra.norm ℚ (x : K) = (p : ℚ)^z ∨ Algebra.norm ℚ (x : K) = -(p : ℚ)^z :=
  rat (norm_mem_SUnits ℚ hx)

end P

/- Generator of a (positive) prime power ideal. -/
def IsUniformizerPower (v : FinPlace K) (a : 𝓞 K) (n : ℕ) : Prop :=
  0 < n ∧ Ideal.span {a} = v.asIdeal ^ n

lemma FinPlace.exists_power_principal (v : FinPlace K) :
    ∃ a n, IsUniformizerPower v a n := by
  obtain ⟨n,hn,h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨a,ha⟩ := h v
  exact ⟨a,n,hn,ha⟩

namespace IsUniformizerPower
variable {v : FinPlace K} {a : 𝓞 K} {n : ℕ} (ha : IsUniformizerPower v a n)
include ha

omit [NumberField K] in
lemma ne_zero : a ≠ 0 := by
  intro he
  have := pow_ne_zero n (show v.asIdeal ≠ 0 from v.ne_bot)
  rw [← ha.2, he, Ideal.span_singleton_eq_bot.mpr rfl] at this
  exact this rfl

omit [NumberField K] in
lemma coe_ne_zero : (a : K) ≠ 0 := by exact_mod_cast ha.ne_zero

lemma abv : v.abv a = (v.step ^ n)⁻¹ :=
  v.abv_of_span_eq_pow ha.2

lemma abv_lt : v.abv a < 1 := by
  rw [ha.abv]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.one_lt_step ha.1.ne')

lemma abv_ne {w : FinPlace K} (hw : w ≠ v) : w.abv a = 1 :=
  FinPlace.abv_of_span_eq_pow_ne ha.2 hw

lemma mem_SUnits (h : v.resPrime ∈ S) : Units.mk0 _ ha.coe_ne_zero ∈ SUnits K S :=
  fun _ hw => ha.abv_ne (fun e => hw (e.symm ▸ h))

lemma mem_PUnits {p : ℕ} [Fact p.Prime] (h : v.resPrime.val = p) :
    Units.mk0 _ ha.coe_ne_zero ∈ PUnits K p :=
  ha.mem_SUnits (Set.mem_singleton_iff.mpr (Subtype.ext h))

end IsUniformizerPower

end
end OAI.NumberTheory.Transcendence.Arith

end

end

/- OAI/NumberTheory/Transcendence/PadicLogarithms/Spec/Specialization.lean -/
section
section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer

variable {p : ℕ} [Fact p.Prime]

def logs (p : ℕ) [Fact p.Prime] : Set ℂ_[p] :=
  {x | ∃ a : ℂ_[p], a ≠ 0 ∧ IsAlgebraic ℚ a ∧ PadicComplex.log a = x}

abbrev logRing (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [Algebra k ℂ_[p]] :
    Subalgebra k ℂ_[p] :=
  Algebra.adjoin k (logs p)

def Specialization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra k ℂ_[p]],
    (∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x)) →
    ∀ {G : Type} [AddCommGroup G] {A : Type} [CommRing A] [Algebra k A]
      (g : G →+ ℂ_[p]) (h : G →+ A), (∀ x, g x = 0 → h x = 0) →
      ∃ φ : logRing p k →ₐ[k] A, ∀ x (hx : g x ∈ logs p),
        φ ⟨g x, Algebra.subset_adjoin hx⟩ = h x

end OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer
end
end
end
/- OAI/NumberTheory/Transcendence/PadicLogarithms/Consequences/Specialization.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer
open PadicComplex

variable {p : ℕ} [Fact p.Prime]

local instance (priority := 2000) : SMul ℚ ℂ_[p] := Algebra.toSMul

lemma Independence.base (hi : Independence) (k : Type) [Field k] [Algebra k ℂ_[p]]
    (hk : ∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x))
    {ι : Type} {x : ι → ℂ_[p]} (hx : ∀ i, x i ∈ logs p)
    (hli : LinearIndependent ℚ x) :
    AlgebraicIndependent k x := by
  choose a hne halg ha using hx
  have : log ∘ a = x := funext ha
  subst x
  let i : k →+* cpAlg p :=
    (algebraMap k ℂ_[p]).codRestrict (cpAlg p) (fun y => mem_algebraicClosure_iff.mpr (hk y))
  let := i.toAlgebra
  have : IsScalarTower k (cpAlg p) ℂ_[p] :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (hi p _ a hne halg hli).restrictScalars i.injective

private lemma extend_additive {G E A : Type*} [AddCommGroup G] [AddCommGroup E]
    [AddCommGroup A] [DivisibleBy A ℤ] (g : G →+ E) (h : G →+ A)
    (hk : ∀ x, g x = 0 → h x = 0) :
    ∃ f : E →+ A, ∀ x, f (g x) = h x := by
  have hk' : g.rangeRestrict.ker ≤ h.ker := fun x hx =>
    hk x (congrArg Subtype.val (show g.rangeRestrict x = 0 from hx))
  let k := g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective ⟨h, hk'⟩
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom
    g.range.subtype Subtype.val_injective k
  refine ⟨f, fun x => (DFunLike.congr_fun hf (g.rangeRestrict x)).trans ?_⟩
  simp [k]

private abbrev divByInt (A : Type*) [AddCommGroup A] [Module ℚ A] : DivisibleBy A ℤ where
  div a n := (n : ℚ)⁻¹ • a
  div_zero := by simp
  div_cancel {n} a hn := by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul]

theorem Specialization.assemblyStep : Independence → Specialization := by
  intro hi p hp k _ _ hk G _ A _ _ g h hker
  have := (algebraMap k ℂ_[p]).charZero
  let : Algebra ℚ A := RestrictScalars.algebra ℚ k A
  let := divByInt A
  obtain ⟨f, hf⟩ := extend_additive g h hker
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℚ (logs p)
  let x : b → ℂ_[p] := Subtype.val
  have hind : AlgebraicIndependent k x :=
    Independence.base hi k hk (fun i => hb i.property) hli
  let R := Algebra.adjoin k (Set.range x)
  let φ : R →ₐ[k] A := (MvPolynomial.aeval (f ∘ x)).comp hind.aevalEquiv.symm.toAlgHom
  have hw (y : ℂ_[p]) (hy : y ∈ logs p) : ∃ z : R, R.val z = y ∧ φ z = f y := by
    have hy' : y ∈ Submodule.span ℚ b := hspan.symm ▸ Submodule.subset_span hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hmem =>
      refine ⟨hind.aevalEquiv (MvPolynomial.X ⟨y, hmem⟩), ?_, ?_⟩
      · exact (hind.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X ..)
      · simp [φ, x]
    | zero => exact ⟨0, map_zero _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨za, ea, fa⟩ := ha
      obtain ⟨zb, eb, fb⟩ := hb
      exact ⟨za+zb, by rw [map_add, ea, eb], by rw [map_add, map_add, fa, fb]⟩
    | smul c y _ hy =>
      obtain ⟨z, ez, fz⟩ := hy
      exact ⟨c • z, by rw [map_rat_smul, ez], by rw [map_rat_smul, map_rat_smul, fz]⟩
  have hle : logRing p k ≤ R := by
    refine Algebra.adjoin_le fun y hy => ?_
    obtain ⟨z, rfl, _⟩ := hw y hy
    exact z.property
  refine ⟨φ.comp (Subalgebra.inclusion hle), fun y hy => ?_⟩
  obtain ⟨z, ez, fz⟩ := hw _ hy
  rw [AlgHom.comp_apply, ← hf, ← fz]
  exact congrArg φ (Subtype.ext ez.symm)

end OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer
end
end
/- OAI/NumberTheory/Transcendence/PadicLogarithms/Consequences/Centered.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer

section Center
variable {E : Type} [NormedField E] [CharZero E]

def logMean (x : E) : ℝ :=
  Real.log ‖((minpoly ℚ x).aroots E).prod‖ / (minpoly ℚ x).natDegree

def logCentered (x : E) : ℝ :=
  Real.log ‖x‖ - logMean x

variable [IsAlgClosed E]

open IntermediateField

lemma logMean_apply {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (i : F →ₐ[ℚ] E) (x : F) :
    logMean (i x) =
      Real.log ‖algebraMap ℚ E (Algebra.norm ℚ x)‖ / Module.finrank ℚ F := by
  have hne : (Module.finrank ℚ⟮x⟯ F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [logMean, minpoly.algHom_eq i i.injective, Algebra.norm_eq_prod_roots E (IsAlgClosed.splits _),
    ← Module.finrank_mul_finrank ℚ ℚ⟮x⟯, Nat.cast_mul,
    adjoin.finrank (Algebra.IsIntegral.isIntegral x), norm_pow, Real.log_pow,
    mul_comm _ (Real.log _), mul_div_mul_right _ _ hne]

private lemma logMean_mul_aux {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (i : F →ₐ[ℚ] E) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logMean (i x * i y) = logMean (i x) + logMean (i y) := by
  rw [← map_mul, logMean_apply, logMean_apply, logMean_apply, map_mul, map_mul,
    norm_mul, Real.log_mul, add_div]
  all_goals simp [Algebra.norm_eq_zero_iff, hx, hy]

lemma logMean_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (ax : IsAlgebraic ℚ x) (ay : IsAlgebraic ℚ y) :
    logMean (x*y) = logMean x + logMean y := by
  let F := ℚ⟮x,y⟯
  have := finiteDimensional_adjoin_pair ax.isIntegral ay.isIntegral
  let x' : F := ⟨x, subset_adjoin ℚ _ (by simp)⟩
  let y' : F := ⟨y, subset_adjoin ℚ _ (by simp)⟩
  exact logMean_mul_aux F.val (x := x') (y := y')
    (fun h => hx (congrArg Subtype.val h)) (fun h => hy (congrArg Subtype.val h))

lemma logCentered_rat (q : ℚ) : logCentered (algebraMap ℚ E q) = 0 := by
  have h := logMean_apply (Algebra.ofId ℚ E) q
  rw [logCentered, show logMean (algebraMap ℚ E q) = _ from h]
  simp

lemma logCentered_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (ax : IsAlgebraic ℚ x) (ay : IsAlgebraic ℚ y) :
    logCentered (x*y) = logCentered x + logCentered y := by
  rw [logCentered, norm_mul, Real.log_mul (by simpa) (by simpa), logMean_mul hx hy ax ay,
    logCentered, logCentered]
  ring

end Center

variable {p : ℕ} [hp : Fact p.Prime]

open PadicComplex

def logElt (x : ℂ_[p]) (hx : IsAlgebraic ℚ x) : logRing p ℚ :=
  ⟨log x, by
    by_cases h : x = 0
    · rw [h, log_zero]
      exact zero_mem _
    · exact Algebra.subset_adjoin ⟨x, h, hx, rfl⟩⟩

lemma specialize_field (hs : Specialization) {L : Type} [Field L] (j : L →+* ℂ_[p])
    {A : Type} [Field A] [CharZero A] (f : L → A)
    (hf : ∀ x y, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y) (hfp : f p = 0) :
    ∃ φ : logRing p ℚ →ₐ[ℚ] A, ∀ x : L, x ≠ 0 → ∀ h, φ (logElt (j x) h) = f x := by
  have := j.charZero
  have ne (x : Lˣ) : j x ≠ 0 := (map_ne_zero _).mpr x.ne_zero
  let g : Additive Lˣ →+ ℂ_[p] := AddMonoidHom.mk' (fun x => log (j x.toMul)) (by
    intro x y
    change log (j (_ * _)) = _
    rw [map_mul, log_mul (ne _) (ne _)])
  let h : Additive Lˣ →+ A := AddMonoidHom.mk' (fun x => f x.toMul)
    (fun x y => hf _ _ x.toMul.ne_zero y.toMul.ne_zero)
  have hk (x) (hx : g x = 0) : h x = 0 := by
    obtain ⟨n, hn, z, hz⟩ := (log_eq_zero (ne x.toMul)).mp hx
    let t : Additive Lˣ := .ofMul (Units.mk0 (p : L) (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    have he : n • x = z • t := by
      change x.toMul ^ n = t.toMul ^ z
      apply Units.ext
      apply j.injective
      simpa [t] using hz
    have hh := congrArg h he
    rw [map_nsmul, map_zsmul, show h t = 0 from hfp, smul_zero, nsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  obtain ⟨φ, hφ⟩ := hs p ℚ isAlgebraic_algebraMap g h hk
  exact ⟨φ, fun x hx ha => hφ (.ofMul (Units.mk0 x hx))
    ⟨j x, (map_ne_zero _).mpr hx, ha, rfl⟩⟩

lemma specialize_centered (hs : Specialization) {E : Type} [NormedField E]
    [CharZero E] [IsAlgClosed E] (j : algebraicClosure ℚ E →+* ℂ_[p]) :
    ∃ φ : logRing p ℚ →ₐ[ℚ] ℝ, ∀ x : algebraicClosure ℚ E, x ≠ 0 →
      ∀ h, φ (logElt (j x) h) = logCentered (x : E) := by
  refine specialize_field hs j (fun x => logCentered (x : E)) (fun x y hx hy =>
    logCentered_mul (by exact_mod_cast hx) (by exact_mod_cast hy)
      (mem_algebraicClosure_iff.mp x.property) (mem_algebraicClosure_iff.mp y.property)) ?_
  simpa using logCentered_rat (E := E) p

end OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer
end
end

/- OAI/NumberTheory/Transcendence/PadicLogarithms/Spec/GrossKuzmin.lean -/
section
section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer

open NumberField Arith

def normLog {F : Type*} [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (u : F) (v : PPlace F p) : ℚ_[p] :=
  Padic.log (Algebra.norm ℚ_[p] (algebraMap F v.place.Completion u))

def GrossKuzmin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (x : PPlace F p → ℚ_[p]),
    x ∈ Submodule.span ℚ_[p] (Set.range
      (fun u : (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ => normLog p (u.val : F))) ↔
    ∑ v, x v = 0

end OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer
end
end
end

/- OAI/NumberTheory/Transcendence/PadicLogarithms/Consequences/GrossKuzmin.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer
open NumberField Arith PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]

namespace NormLog

abbrev Fiber (v : PPlace F p) :=
  {σ : F →+* ℂ_[p] // PPlace.ofHom p σ = v}

lemma sum_fiber (x : F) (v : PPlace F p) :
    algebraMap ℚ_[p] ℂ_[p] (normLog p x v) = ∑ σ : Fiber v, log (σ.val x) := by
  by_cases hx : x = 0
  · simp [hx, normLog, Padic.log_zero, log_zero]
  rw [normLog, ← log_algebraMap, Algebra.norm_eq_prod_embeddings,
    ← Equiv.prod_comp (v.extensionEquiv _),
    ← log_prod (fun (σ : Fiber v) _ => (map_ne_zero σ.val).mpr hx)]
  exact congrArg log (Finset.prod_congr rfl (fun σ _ => v.extension_apply _ σ.property _))

private lemma log_negation (x : ℂ_[p]) : log (-x) = log x := by
  have h : (-x)^2 = x^2 := by ring
  replace h := congrArg log h
  rw [log_pow, log_pow] at h
  exact mul_left_cancel₀ (by norm_num) h

lemma sum_eq_zero {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v, normLog p (x : F) v = 0 := by
  apply (algebraMap ℚ_[p] ℂ_[p]).injective
  rw [map_zero, map_sum]
  simp_rw [sum_fiber]
  rw [Fintype.sum_fiberwise (PPlace.ofHom p) (fun σ : F →+* ℂ_[p] => log (σ x)),
    ← log_prod (fun (σ : F →+* ℂ_[p]) _ => (map_ne_zero σ).mpr x.ne_zero)]
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ_[p] (x : F)
  rw [← Equiv.prod_comp (RingHom.equivRatAlgHom F ℂ_[p])] at h
  change _ = ∏ σ : F →+* ℂ_[p], σ x at h
  rw [← h]
  obtain ⟨z, hz|hz⟩ := PUnits.norm_rat hx <;>
    simp only [hz, map_neg, map_zpow₀, map_natCast, log_negation, log_zpow, log_p, mul_zero]

lemma alg (σ : F →+* ℂ_[p]) (x : F) : IsAlgebraic ℚ (σ x) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map σ.toRatAlgHom).isAlgebraic

def elt (x : F) (v : PPlace F p) : logRing p ℚ :=
  ∑ σ : Fiber v, logElt (σ.val x) (alg σ.val x)

lemma val_elt (x : F) (v : PPlace F p) :
    (elt x v).val = algebraMap ℚ_[p] ℂ_[p] (normLog p x v) := by
  rw [elt, sum_fiber]
  exact map_sum (logRing p ℚ).val _ _

lemma sum_elt {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v : PPlace F p, elt (x : F) v = 0 := by
  apply show Function.Injective (logRing p ℚ).val from Subtype.val_injective
  rw [map_zero, map_sum]
  simp_rw [Subalgebra.val_apply, val_elt]
  rw [← map_sum, sum_eq_zero hx, map_zero]

def column (x : F) (v : PPlace F p) : ℝ :=
  v.val.deg * (Real.log (v.val.abv x) -
    Real.log ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ x)‖ / Module.finrank ℚ F)

lemma sum_centered (x : F) (v : PPlace F p) :
    ∑ σ : Fiber v, logCentered (σ.val x) = column x v := by
  unfold column
  rw [← v.card_fiber ℂ_[p], Nat.card_eq_fintype_card, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [logCentered, (PPlace.ofHom_eq_iff _ _).mp σ.property x]
  exact congrArg (_ - ·) (logMean_apply σ.val.toRatAlgHom x)

lemma specialize (hs : Specialization) (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    ∃ φ : logRing p ℚ →ₐ[ℚ] ℝ, ∀ x : F, x ≠ 0 → ∀ v : PPlace F p,
      φ (elt x v) = column x v := by
  obtain ⟨φ,hφ⟩ := specialize_centered hs (algebraicClosure ℚ ℂ_[p]).val.toRingHom
  refine ⟨φ, fun x hx v => ?_⟩
  rw [elt, map_sum, ← sum_centered]
  exact Finset.sum_congr rfl (fun σ _ =>
    hφ ⟨_, mem_algebraicClosure_iff.mpr (alg σ.val x)⟩
      (fun h => (map_ne_zero σ.val).mpr hx (congrArg Subtype.val h)) _)

lemma sum_column (hs : Specialization) {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v : PPlace F p, column (x : F) v = 0 := by
  obtain ⟨φ,hφ⟩ := specialize hs F p
  simp_rw [← hφ _ x.ne_zero]
  rw [← map_sum, sum_elt hx, map_zero]

def Principal (x : F) (w : PPlace F p) : Prop :=
  ∃ (a : 𝓞 F) (n : ℕ), IsUniformizerPower w.val a n ∧ (a : F) = x

variable {x : F} {w : PPlace F p}

omit hp in
lemma Principal.ne_zero (h : Principal x w) : x ≠ 0 := by
  obtain ⟨_,_,ha,rfl⟩ := h
  exact ha.coe_ne_zero

lemma Principal.unit (h : Principal x w) :
    Units.mk0 _ h.ne_zero ∈ PUnits F p := by
  obtain ⟨_,_,ha,rfl⟩ := h
  exact ha.mem_PUnits w.property

omit hp in
lemma Principal.abv (h : Principal x w) :
    Real.log (w.val.abv x) ≠ 0 := by
  obtain ⟨_,_,ha,rfl⟩ := h
  exact (Real.log_neg (w.val.abv.pos ha.coe_ne_zero) ha.abv_lt).ne

omit hp in
lemma Principal.abv_ne (h : Principal x w) (v : PPlace F p) (hv : v ≠ w) :
    Real.log (v.val.abv x) = 0 := by
  obtain ⟨_,_,ha,rfl⟩ := h
  rw [ha.abv_ne (fun h => hv (Subtype.ext h)), Real.log_one]

omit hp in
lemma exists_principal (w : PPlace F p) : ∃ x, Principal x w := by
  obtain ⟨a,n,ha⟩ := w.val.exists_power_principal
  exact ⟨_,a,n,ha,rfl⟩

private lemma eq_of_sum {I G : Type} [Fintype I] [AddCommGroup G]
    {a b : I → G} (h : ∑ i, a i = ∑ i, b i)
    (i₀ : I) (he : ∀ i, i ≠ i₀ → a i = b i) : a = b := by
  funext i
  by_cases hi : i = i₀
  · rw [← Finset.add_sum_erase _ a (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ b (Finset.mem_univ i₀),
        Finset.sum_congr rfl (fun j hj => he j (Finset.mem_erase.mp hj).1)] at h
    exact hi.symm ▸ add_right_cancel h
  · exact he i hi

variable {I : Type} [Fintype I] [DecidableEq I]

lemma det_column_ne (hs : Specialization)
    (a : I → F) (r₀ c₀ : PPlace F p)
    (r : I ≃ {v // v ≠ r₀}) (c : I ≃ {v // v ≠ c₀})
    (ha : ∀ j, Principal (a j) (c j).val) :
    (Matrix.of fun i j => column (a j) (r i).val).det ≠ 0 := by
  intro h
  obtain ⟨y,hy,hry⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hfull : (fun v : PPlace F p => ∑ j, column (a j) v * y j) = 0 := by
    refine eq_of_sum ?_ r₀ (fun v hv => ?_)
    · simp only [Pi.zero_apply, Finset.sum_const_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hz : ∑ v : PPlace F p, column (a j) v = 0 :=
        sum_column (x := Units.mk0 _ (ha j).ne_zero) hs (ha j).unit
      rw [← Finset.sum_mul, hz, zero_mul]
    · have hi : ∑ j, column (a j) (r (r.symm ⟨v,hv⟩)).val * y j = 0 :=
        congrFun hry (r.symm ⟨v,hv⟩)
      rwa [Equiv.apply_symm_apply] at hi

  let z := ∑ j, Real.log ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ (a j))‖ /
    Module.finrank ℚ F * y j
  have he (v : PPlace F p) : ∑ j, Real.log (v.val.abv (a j)) * y j = z := by
    have hv : ∑ j, column (a j) v * y j = 0 := congrFun hfull v
    simp only [column, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
      (Nat.cast_ne_zero.mpr v.val.deg_pos.ne'))
  have hz : z = 0 := by
    rw [← he c₀]
    exact Finset.sum_eq_zero fun j _ => by rw [(ha j).abv_ne _ (c j).property.symm, zero_mul]
  apply hy
  funext j
  have hj := (he (c j).val).trans hz
  rw [Finset.sum_eq_single j] at hj
  · exact (mul_eq_zero.mp hj).resolve_left (ha j).abv
  · intro k _ hkj
    rw [(ha k).abv_ne _ (fun h => hkj (c.injective (Subtype.ext h.symm))), zero_mul]
  · simp

lemma det_ne (hs : Specialization)
    (a : I → F) (r₀ c₀ : PPlace F p)
    (r : I ≃ {v // v ≠ r₀}) (c : I ≃ {v // v ≠ c₀})
    (ha : ∀ j, Principal (a j) (c j).val) :
    (Matrix.of fun i j => normLog p (a j) (r i).val).det ≠ 0 := by
  obtain ⟨φ,hφ⟩ := specialize hs F p
  let M := Matrix.of fun i j => elt (a j) (r i).val
  have hne : M.det ≠ 0 := by
    have he : φ.mapMatrix M = Matrix.of fun i j => column (a j) (r i).val :=
      Matrix.ext fun _ j => hφ _ (ha j).ne_zero _
    intro h
    apply det_column_ne hs a r₀ c₀ r c ha
    rw [← he, ← φ.map_det, h, map_zero]
  intro h
  apply hne
  apply show Function.Injective (logRing p ℚ).val from Subtype.val_injective
  have he : (logRing p ℚ).val.mapMatrix M = (algebraMap ℚ_[p] ℂ_[p]).mapMatrix
      (Matrix.of fun i j => normLog p (a j) (r i).val) :=
    Matrix.ext fun _ _ => val_elt _ _
  rw [AlgHom.map_det, he, ← RingHom.map_det, h, map_zero, map_zero]

private def image (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :=
  Submodule.span ℚ_[p] (Set.range (fun u : (puncturedIntegers F p)ˣ => normLog p (u.val : F)))

private lemma sum_zero {y : PPlace F p → ℚ_[p]} (hy : y ∈ image F p) :
    ∑ v, y v = 0 := by
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u,rfl⟩ := h
    exact sum_eq_zero (x := (PUnits.equivUnits.symm u).val) (PUnits.equivUnits.symm u).property
  | zero => simp
  | add _ _ _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | smul _ _ _ hx => simp only [Pi.smul_apply, ← Finset.smul_sum, hx, smul_zero]

private lemma mem_image (hs : Specialization) (y : PPlace F p → ℚ_[p])
    (hy : ∑ v, y v = 0) : y ∈ image F p := by
  let v₀ : PPlace F p := Classical.arbitrary _
  let J := {v // v ≠ v₀}
  choose a ha using fun j : J => exists_principal j.val
  let M := Matrix.of fun (i j : J) => normLog p (a j) i.val
  have hne : M.det ≠ 0 :=
    det_ne hs a v₀ v₀ (Equiv.refl _) (Equiv.refl _) ha
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne)) (fun i : J => y i.val)
  have hm : ∑ j, z j • normLog p (a j) ∈ image F p :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨PUnits.equivUnits ⟨_, (ha j).unit⟩, rfl⟩)
  suffices y = ∑ j, z j • normLog p (a j) by rwa [this]
  refine eq_of_sum (hy.trans (sum_zero hm).symm) v₀ (fun v hv => ?_)
  have hi : ∑ j, normLog p (a j) v * z j = y v := congrFun hz ⟨v,hv⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hi]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end NormLog

theorem GrossKuzmin.assemblyStep : Specialization → GrossKuzmin :=
  fun hs _ _ _ _ _ x => ⟨NormLog.sum_zero, NormLog.mem_image hs x⟩

end OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer
end
end

/- OAI/NumberTheory/Transcendence/PadicLogarithms/Regulators.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer

open NumberField Arith

abbrev PrimeAbove (F : Type) [Field F] [NumberField F] (p : ℕ) :=
  {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}

noncomputable def embeddingLogSum {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (v : PrimeAbove F p) (u : F) : ℂ_[p] := by
  classical
  exact ∑ᶠ σ : F →+* ℂ_[p],
    if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
      PadicComplex.log (σ u)
    else 0

noncomputable def localNormLog {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (u : F) (v : PrimeAbove F p) : ℚ_[p] :=
  Classical.epsilon fun x => algebraMap ℚ_[p] ℂ_[p] x = embeddingLogSum v u

private def primeAboveEquiv (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] : PPlace F p ≃ PrimeAbove F p :=
  Equiv.subtypeEquivRight fun v => (v.prime_mem_iff p (Fact.out : p.Prime)).symm

private theorem inducesPlace_iff {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (v : PPlace F p) (σ : F →+* ℂ_[p]) :
    (∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal) ↔ PPlace.ofHom p σ = v := by
  have hs (a : 𝓞 F) : ‖σ (a : F)‖ < 1 ↔ a ∈ (PPlace.ofHom p σ).val.asIdeal := by
    rw [← PPlace.abv_ofHom p σ, FinPlace.abv_lt_one_iff]
  constructor
  · intro h
    apply Subtype.ext
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext a
    exact (hs a).symm.trans (h a)
  · rintro rfl
    exact hs

private theorem localNormLog_eq {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (u : F) (v : PPlace F p) :
    localNormLog u (primeAboveEquiv F p v) = normLog p u v := by
  classical
  have h : algebraMap ℚ_[p] ℂ_[p] (normLog p u v) =
      embeddingLogSum (primeAboveEquiv F p v) u := by
    rw [NormLog.sum_fiber, embeddingLogSum, finsum_eq_sum_of_fintype]
    have hcondition (σ : F →+* ℂ_[p]) :
        (∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ (primeAboveEquiv F p v).val.asIdeal) ↔
          PPlace.ofHom p σ = v := inducesPlace_iff v σ
    simp_rw [hcondition]
    rw [← Finset.sum_filter]
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
        (p := fun σ : F →+* ℂ_[p] => PPlace.ofHom p σ = v)
        (fun σ => PadicComplex.log (σ u)))
  have he : algebraMap ℚ_[p] ℂ_[p] (localNormLog u (primeAboveEquiv F p v)) =
      embeddingLogSum (primeAboveEquiv F p v) u :=
    Classical.epsilon_spec
      (p := fun x : ℚ_[p] => algebraMap ℚ_[p] ℂ_[p] x =
        embeddingLogSum (primeAboveEquiv F p v) u)
      ⟨normLog p u v, h⟩
  exact (algebraMap ℚ_[p] ℂ_[p]).injective (he.trans h.symm)

theorem grossKuzmin_localNormLog_of_completion (hG : GrossKuzmin)
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (x : PrimeAbove F p → ℚ_[p]) :
    x ∈ Submodule.span ℚ_[p] (Set.range
      (fun u : (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ => localNormLog (u.val : F))) ↔
    ∑ᶠ v, x v = 0 := by
  classical
  let e := primeAboveEquiv F p
  let L := LinearEquiv.funCongrLeft ℚ_[p] ℚ_[p] e
  let U := (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ
  let s := Set.range (fun u : U => localNormLog (u.val : F) (p := p))
  let t := Set.range (fun u : U => normLog p (u.val : F))
  have hmap : L.toLinearMap '' s = t := by
    have hfun (u : U) : L (localNormLog (u.val : F) (p := p)) = normLog p (u.val : F) :=
      funext fun v => localNormLog_eq (u.val : F) v
    ext y
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, (hfun u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨u, rfl⟩, hfun u⟩
  have hm : x ∈ Submodule.span ℚ_[p] s ↔ L x ∈ Submodule.span ℚ_[p] t := by
    rw [← hmap, ← Submodule.map_span, Submodule.mem_map]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, he⟩ => L.injective he ▸ hy⟩
  let : Fintype (PrimeAbove F p) := Fintype.ofEquiv _ e
  have hsum : ∑ v, L x v = ∑ᶠ v, x v := by
    rw [finsum_eq_sum_of_fintype]
    exact Equiv.sum_comp e x
  exact hm.trans ((hG F p (L x)).trans (by rw [hsum]))

end OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer
end
end

open OAI.NumberTheory.Transcendence.PadicLogarithms OAI.NumberTheory.Transcendence.PadicLogarithms.LocalNormTransfer

theorem Conjectures.Goldbach.OaiDec12E04GrosskuzminLocalnormlog : (by
  classical
  exact
    let log := fun {p : ℕ} [Fact p.Prime] => Classical.epsilon (fun f : ℂ_[p] → ℂ_[p] =>
      f 0 = 0 ∧ (∀ {x y : ℂ_[p]}, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y) ∧ f p = 0 ∧
      ∀ {x : ℂ_[p]}, ‖x‖ < 1 → HasSum (fun n : ℕ => (-1)^n * x^(n+1) / ((n : ℂ_[p])+1)) (f (1+x)))
    ∀ (F : Type) [Field F] [NumberField F]
        (p : ℕ) [Fact p.Prime] (x : {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) // (p : NumberField.RingOfIntegers F) ∈ v.asIdeal} → ℚ_[p]),
        let logNorm (u : F) (v : {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) // (p : NumberField.RingOfIntegers F) ∈ v.asIdeal}) : ℚ_[p] :=
          Classical.epsilon fun y =>
            algebraMap ℚ_[p] ℂ_[p] y =
              ∑ᶠ σ : F →+* ℂ_[p],
                if ∀ a : NumberField.RingOfIntegers F, Iff (‖σ (a : F)‖ < 1) (a ∈ v.val.asIdeal) then
                  log (σ u)
                else 0
        Iff (x ∈ Submodule.span ℚ_[p] (Set.range
          (fun u : (Algebra.adjoin (NumberField.RingOfIntegers F) {(p : F)⁻¹})ˣ => logNorm (u.val : F)))) (∑ᶠ v, x v = 0)) := by
  intro log F hf nf p hp x
  have h := grossKuzmin_localNormLog_of_completion
    (GrossKuzmin.assemblyStep (Specialization.assemblyStep Independence.assembled)) F p x
  unfold localNormLog embeddingLogSum at h
  rw [PadicComplex.log_eq_b14] at h
  exact h
